namespace Botge.ViewModels;

/// <summary>A Guess room for one server.</summary>
public sealed class GuessModel : ObservableModel, IAsyncDisposable
{
    private readonly BotgeApi _api;
    private readonly ISocketConnector _sockets;
    private readonly string _guildId;
    private readonly SemaphoreSlim _lifecycleGate = new(1, 1);
    private GameRoomCode? _room;
    private GameState? _state;
    private string _playerId = "";
    private bool _wrong;
    private string? _notice;
    private IMessageSocket? _socket;
    private CancellationTokenSource? _readCts;
    private long _generation;

    /// <summary>Creates a Guess model.</summary>
    /// <param name="api">The app API.</param>
    /// <param name="sockets">Opens the room socket.</param>
    /// <param name="guildId">The Discord server ID.</param>
    public GuessModel(BotgeApi api, ISocketConnector sockets, string guildId)
    {
        _api = api;
        _sockets = sockets;
        _guildId = guildId;
    }

    /// <summary>Leaves the room and releases socket and read resources.</summary>
    /// <returns>A task that completes when cleanup finishes.</returns>
    public async ValueTask DisposeAsync()
    {
        await LeaveAsync().ConfigureAwait(false);
        _lifecycleGate.Dispose();
    }

    /// <summary>The Discord server this room belongs to.</summary>
    public string GuildId => _guildId;

    /// <summary>The joined room.</summary>
    public GameRoomCode? Room => _room;

    /// <summary>The latest room state.</summary>
    public GameState? State => _state;

    /// <summary>The signed-in player's Discord account ID.</summary>
    public string PlayerId => _playerId;

    /// <summary>The guess being typed.</summary>
    public string Draft
    {
        get;
        set
        {
            var next = _state?.LimitedGuess(value) ?? value;
            if (field == next)
            {
                return;
            }

            field = next;
            Notify();
        }
    } = "";

    /// <summary>Whether the last guess was wrong.</summary>
    public bool WasWrong => _wrong;

    /// <summary>Why the room closed the connection, when it did.</summary>
    public string? Notice => _notice;

    /// <summary>Whether leaving would abandon a running match.</summary>
    public bool NeedsLeaveConfirmation => _state?.IsPlaying == true;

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
            var ticket = await _api.GameTicketAsync(_guildId, room.InstanceId, cancellationToken).ConfigureAwait(false);
            var socket = _sockets.Connect(_api.SocketUrl("game/ws"));
            try
            {
                await socket.SendAsync(
                    System.Text.Json.JsonSerializer.Serialize(new { type = "join", ticket = ticket.Ticket }),
                    cancellationToken).ConfigureAwait(false);
            }
            catch
            {
                await socket.DisposeAsync().ConfigureAwait(false);
                throw;
            }

            var generation = ++_generation;
            _readCts = new CancellationTokenSource();
            _socket = socket;
            _room = room;
            _playerId = ticket.UserId;
            _notice = null;
            _wrong = false;
            Draft = "";
            Notify(nameof(Room));
            Notify(nameof(PlayerId));
            Notify(nameof(Notice));
            Notify(nameof(WasWrong));
            _ = ReadAsync(socket, generation, _readCts.Token);
        }
        finally
        {
            _lifecycleGate.Release();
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

        var bytes = System.Text.Encoding.UTF8.GetByteCount(current);
        if (bytes > GameCommand.MaxGuessBytes)
        {
            return;
        }

        await socket.SendAsync(GameCommand.Guess(current), cancellationToken).ConfigureAwait(false);
        Draft = "";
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
            _lifecycleGate.Release();
        }
    }

    private async Task LeaveCoreAsync()
    {
        _generation++;
        await CloseTransportAsync().ConfigureAwait(false);
        _room = null;
        _state = null;
        _playerId = "";
        _wrong = false;
        _notice = null;
        Draft = "";
        Notify(nameof(Room));
        Notify(nameof(State));
        Notify(nameof(PlayerId));
        Notify(nameof(WasWrong));
        Notify(nameof(Notice));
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

    private async Task ReadAsync(IMessageSocket socket, long generation, CancellationToken cancellationToken)
    {
        try
        {
            await foreach (var text in socket.ReceiveAsync(cancellationToken).ConfigureAwait(false))
            {
                if (_generation != generation || !ReferenceEquals(_socket, socket))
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
                        string.IsNullOrEmpty(exception.Detail) ? exception.Message : exception.Detail).ConfigureAwait(false);
                    return;
                }

                if (message is null)
                {
                    continue;
                }

                switch (message)
                {
                    case GameMessage.RoomState state:
                        _state = state.Value;
                        _wrong = false;
                        Notify(nameof(State));
                        Notify(nameof(WasWrong));
                        Notify(nameof(NeedsLeaveConfirmation));
                        break;
                    case GameMessage.WrongGuess:
                        _wrong = true;
                        Notify(nameof(WasWrong));
                        break;
                    case GameMessage.RoomError error:
                        await FailReadAsync(socket, generation, error.Reason).ConfigureAwait(false);
                        return;
                }
            }

            if (_generation == generation && ReferenceEquals(_socket, socket) && !cancellationToken.IsCancellationRequested)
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

    private async Task FailReadAsync(IMessageSocket socket, long generation, string notice)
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
            if (_generation != generation || !ReferenceEquals(_socket, socket))
            {
                return;
            }

            await CloseTransportAsync().ConfigureAwait(false);
            _room = null;
            _state = null;
            _notice = notice;
            Notify(nameof(Room));
            Notify(nameof(State));
            Notify(nameof(Notice));
            Notify(nameof(NeedsLeaveConfirmation));
        }
        finally
        {
            _lifecycleGate.Release();
        }
    }
}
