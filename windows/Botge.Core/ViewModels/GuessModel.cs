using System.Text;
using Ffi = uniffi.botge_client_uniffi;

namespace Botge.ViewModels;

/// <summary>A Guess room for one server.</summary>
/// <param name="api">The app API.</param>
/// <param name="sockets">Opens the room socket.</param>
/// <param name="guildId">The Discord server ID.</param>
public sealed class GuessModel(BotgeApi api, ISocketConnector sockets, string guildId) : ObservableModel, IAsyncDisposable
{
    private readonly SemaphoreSlim _lifecycleGate = new(1, 1);
    private readonly Ffi.GuessStateHandle _state = new(maxAutoReconnect: 0);
    private IMessageSocket? _socket;
    private CancellationTokenSource? _readCts;

    /// <summary>Leaves the room and releases socket and read resources.</summary>
    /// <returns>A task that completes when cleanup finishes.</returns>
    public async ValueTask DisposeAsync()
    {
        await LeaveAsync().ConfigureAwait(false);
        _lifecycleGate.Dispose();
        _state.Dispose();
    }

    /// <summary>The Discord server this room belongs to.</summary>
    public string GuildId => guildId;

    /// <summary>The joined room.</summary>
    public GameRoomCode? Room { get; private set; }

    /// <summary>The latest room state.</summary>
    public GameState? State { get; private set; }

    /// <summary>The signed-in player's Discord account ID.</summary>
    public string PlayerId => _state.UserId() ?? "";

    /// <summary>The guess being typed.</summary>
    public string Draft
    {
        get => _state.Draft();
        set
        {
            var before = _state.Draft();
            _state.SetDraft(value);
            if (_state.Draft() != before)
            {
                Notify();
            }
        }
    }

    /// <summary>Whether the last guess was wrong.</summary>
    public bool WasWrong { get; private set; }

    /// <summary>Why the room closed the connection, when it did.</summary>
    public string? Notice => _state.Notice();

    /// <summary>Whether leaving would abandon a running match.</summary>
    public bool NeedsLeaveConfirmation => _state.NeedsLeaveConfirmation();

    /// <summary>Creates a room and joins it.</summary>
    /// <param name="cancellationToken">Cancels the join.</param>
    /// <returns>A task that completes when the socket is open.</returns>
    public Task CreateAsync(CancellationToken cancellationToken = default) =>
        JoinAsync(GameRoomCode.Random(), cancellationToken);

    /// <summary>Joins a room.</summary>
    /// <param name="room">The room code.</param>
    /// <param name="cancellationToken">Cancels the join.</param>
    /// <returns>A task that completes when the socket is open.</returns>
    public async Task JoinAsync(GameRoomCode room, CancellationToken cancellationToken = default)
    {
        await _lifecycleGate.WaitAsync(cancellationToken).ConfigureAwait(false);
        try
        {
            await LeaveCoreAsync().ConfigureAwait(false);
            _ = _state.BeginJoin(room.InstanceId);
            GameTicket ticket;
            try
            {
                ticket = await api.GameTicketAsync(guildId, room.InstanceId, cancellationToken)
                    .ConfigureAwait(false);
            }
            catch (Exception exception)
            {
                _ = _state.JoinFailed(exception.Message);
                throw;
            }

            var socket = sockets.Connect(api.SocketUrl("game/ws"));
            try
            {
                var joinJson = Ffi.BotgeClientUniffiMethods.EncodeGameCommand(
                    new Ffi.GameCommand.Join(ticket.Ticket));
                await socket.SendAsync(joinJson, cancellationToken).ConfigureAwait(false);
            }
            catch (Exception exception)
            {
                _ = _state.JoinFailed(exception.Message);
                await socket.DisposeAsync().ConfigureAwait(false);
                throw;
            }

            _state.Joined(room.InstanceId, ticket.UserId);
            var generation = _state.Generation();
            _readCts = new CancellationTokenSource();
            _socket = socket;
            Room = room;
            State = null;
            WasWrong = false;
            Notify(nameof(Room));
            Notify(nameof(PlayerId));
            Notify(nameof(Notice));
            Notify(nameof(WasWrong));
            _ = ReadAsync(socket, generation, _readCts.Token);
        }
        finally
        {
            _ = _lifecycleGate.Release();
        }
    }

    /// <summary>Asks the room to start a match.</summary>
    /// <param name="cancellationToken">Cancels the send.</param>
    /// <returns>A task that completes when the command is sent.</returns>
    public async Task StartAsync(CancellationToken cancellationToken = default)
    {
        if (_socket is not { } socket)
        {
            return;
        }

        await socket.SendAsync(GameCommand.Start(), cancellationToken).ConfigureAwait(false);
    }

    /// <summary>Sends the current draft.</summary>
    /// <param name="cancellationToken">Cancels the send.</param>
    /// <returns>A task that completes when the guess is sent.</returns>
    public async Task SubmitAsync(CancellationToken cancellationToken = default)
    {
        var current = Draft;
        if (_socket is not { } socket || current.Length == 0)
        {
            return;
        }

        var bytes = Encoding.UTF8.GetByteCount(current);
        if (bytes > GameCommand.MaxGuessBytes)
        {
            return;
        }

        await socket.SendAsync(GameCommand.Guess(current), cancellationToken).ConfigureAwait(false);
        _ = _state.PrepareSubmit();
        WasWrong = _state.WasWrong();
        Notify(nameof(Draft));
    }

    /// <summary>Closes the room socket.</summary>
    /// <returns>A task that completes when the socket is disposed.</returns>
    public async Task LeaveAsync()
    {
        await _lifecycleGate.WaitAsync(CancellationToken.None).ConfigureAwait(false);
        try
        {
            await LeaveCoreAsync().ConfigureAwait(false);
        }
        finally
        {
            _ = _lifecycleGate.Release();
        }
    }

    private async Task LeaveCoreAsync()
    {
        _ = _state.Leave();
        await CloseTransportAsync().ConfigureAwait(false);
        Room = null;
        State = null;
        WasWrong = false;
        Notify(nameof(Room));
        Notify(nameof(State));
        Notify(nameof(PlayerId));
        Notify(nameof(WasWrong));
        Notify(nameof(Notice));
        Notify(nameof(Draft));
        Notify(nameof(NeedsLeaveConfirmation));
    }

    private async Task CloseTransportAsync()
    {
        if (_readCts is not null)
        {
            var cts = _readCts;
            _readCts = null;
            await cts.CancelAsync().ConfigureAwait(false);
            cts.Dispose();
        }

        if (_socket is not null)
        {
            var socket = _socket;
            _socket = null;
            await socket.DisposeAsync().ConfigureAwait(false);
        }
    }

    private async Task ReadAsync(IMessageSocket socket, ulong generation, CancellationToken cancellationToken)
    {
        try
        {
            await foreach (var text in socket.ReceiveAsync(cancellationToken).ConfigureAwait(false))
            {
                if (_state.Generation() != generation || !ReferenceEquals(_socket, socket))
                {
                    return;
                }

                GameMessage? message;
                try
                {
                    message = GameMessage.Parse(text);
                }
                catch (ApiException exception)
                {
                    await FailReadAsync(
                        socket,
                        generation,
                        string.IsNullOrEmpty(exception.Detail) ? exception.Message : exception.Detail)
                        .ConfigureAwait(false);
                    return;
                }

                if (message is null)
                {
                    continue;
                }

                _ = _state.OnMessage(generation, CoreBridge.ToFfi(message));
                switch (message)
                {
                    case GameMessage.RoomState:
                        State = _state.Snapshot() is { } snapshot ? CoreBridge.FromFfi(snapshot) : null;
                        WasWrong = _state.WasWrong();
                        Notify(nameof(State));
                        Notify(nameof(WasWrong));
                        Notify(nameof(NeedsLeaveConfirmation));
                        break;
                    case GameMessage.WrongGuess:
                        WasWrong = true;
                        Notify(nameof(WasWrong));
                        break;
                    case GameMessage.RoomError:
                        await FinishErrorAsync(socket).ConfigureAwait(false);
                        return;
                    default:
                        break;
                }
            }

            if (_state.Generation() == generation
                && ReferenceEquals(_socket, socket)
                && !cancellationToken.IsCancellationRequested)
            {
                await FailReadAsync(socket, generation, "The room connection closed.").ConfigureAwait(false);
            }
        }
        catch (OperationCanceledException) when (cancellationToken.IsCancellationRequested)
        {
            // LeaveAsync cancelled the read loop.
        }
        catch (System.Net.WebSockets.WebSocketException)
        {
            await FailReadAsync(socket, generation, "The room connection closed.").ConfigureAwait(false);
        }
        catch (IOException)
        {
            await FailReadAsync(socket, generation, "The room connection closed.").ConfigureAwait(false);
        }
        catch (ObjectDisposedException)
        {
            await FailReadAsync(socket, generation, "The room connection closed.").ConfigureAwait(false);
        }
    }

    private async Task FinishErrorAsync(IMessageSocket socket)
    {
        try
        {
            await _lifecycleGate.WaitAsync(CancellationToken.None).ConfigureAwait(false);
        }
        catch (ObjectDisposedException)
        {
            return;
        }

        try
        {
            if (!ReferenceEquals(_socket, socket))
            {
                return;
            }

            await CloseTransportAsync().ConfigureAwait(false);
            Room = null;
            State = null;
            Notify(nameof(Room));
            Notify(nameof(State));
            Notify(nameof(Notice));
            Notify(nameof(NeedsLeaveConfirmation));
        }
        finally
        {
            _ = _lifecycleGate.Release();
        }
    }

    private async Task FailReadAsync(IMessageSocket socket, ulong generation, string notice)
    {
        try
        {
            await _lifecycleGate.WaitAsync(CancellationToken.None).ConfigureAwait(false);
        }
        catch (ObjectDisposedException)
        {
            return;
        }

        try
        {
            if (_state.Generation() != generation || !ReferenceEquals(_socket, socket))
            {
                return;
            }

            _ = _state.OnDisconnect(generation, notice);
            await CloseTransportAsync().ConfigureAwait(false);
            Room = null;
            State = null;
            Notify(nameof(Room));
            Notify(nameof(State));
            Notify(nameof(Notice));
            Notify(nameof(NeedsLeaveConfirmation));
        }
        finally
        {
            _ = _lifecycleGate.Release();
        }
    }
}
