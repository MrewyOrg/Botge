using System.Net.WebSockets;
using Ffi = uniffi.botge_client_uniffi;

namespace Botge.Sockets;

/// <summary>A text WebSocket.</summary>
public interface IMessageSocket : IAsyncDisposable
{
    /// <summary>Sends one text message.</summary>
    /// <param name="text">The message.</param>
    /// <param name="cancellationToken">Cancels the send.</param>
    /// <returns>A task that completes when the message is queued.</returns>
    public ValueTask SendAsync(string text, CancellationToken cancellationToken);

    /// <summary>Reads text messages until the socket closes.</summary>
    /// <param name="cancellationToken">Cancels the read.</param>
    /// <returns>The messages.</returns>
    public IAsyncEnumerable<string> ReceiveAsync(CancellationToken cancellationToken);
}

/// <summary>Opens WebSocket connections.</summary>
public interface ISocketConnector
{
    /// <summary>Opens a connection.</summary>
    /// <param name="url">The ws or wss URL.</param>
    /// <returns>The socket.</returns>
    public IMessageSocket Connect(Uri url);
}

/// <summary>Keeps a catalog watch open and reports when the catalog may have changed.</summary>
/// <param name="api">Issues watch tickets.</param>
/// <param name="connector">Opens connections.</param>
/// <param name="pause">Waits between attempts. Tests skip the wait.</param>
public sealed class CatalogWatch(
    BotgeApi api,
    ISocketConnector connector,
    Func<TimeSpan, CancellationToken, Task>? pause = null)
{
    /// <summary>The first reconnect delay.</summary>
    public static readonly TimeSpan InitialDelay = TimeSpan.FromMilliseconds(
        Ffi.BotgeClientUniffiMethods.WatchDelayMs(0));

    /// <summary>The longest reconnect delay.</summary>
    public static readonly TimeSpan MaximumDelay = TimeSpan.FromMilliseconds(
        Ffi.BotgeClientUniffiMethods.WatchDelayMs(5));

    private readonly Func<TimeSpan, CancellationToken, Task> _pause = pause ?? ((delay, token) => Task.Delay(delay, token));

    /// <summary>Watches until cancellation or the login is rejected.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="onChange">Called after each change notice.</param>
    /// <param name="cancellationToken">Stops the watch.</param>
    /// <returns>A task that completes when the watch stops.</returns>
    public async Task RunAsync(
        string guildId,
        Func<Task> onChange,
        CancellationToken cancellationToken)
    {
        using var reducer = new Ffi.WatchReducerHandle();
        var transition = reducer.Step(new Ffi.WatchEventInput.Start());
        while (!cancellationToken.IsCancellationRequested && transition.Status is not Ffi.WatchStatus.Stopped)
        {
            if (Array.Exists(transition.Effects, static effect => effect is Ffi.WatchEffect.FetchTicket))
            {
                transition = await FetchTicketStepAsync(reducer, guildId, cancellationToken).ConfigureAwait(false);
                continue;
            }

            if (Array.Exists(transition.Effects, static effect => effect is Ffi.WatchEffect.OpenSocket))
            {
                transition = await RunSocketStepAsync(reducer, onChange, cancellationToken).ConfigureAwait(false);
                continue;
            }

            if (Array.Find(transition.Effects, static effect => effect is Ffi.WatchEffect.ScheduleRetry)
                is Ffi.WatchEffect.ScheduleRetry retry)
            {
                try
                {
                    await _pause(TimeSpan.FromMilliseconds(retry.DelayMs), cancellationToken).ConfigureAwait(false);
                }
                catch (OperationCanceledException)
                {
                    _ = reducer.Step(new Ffi.WatchEventInput.Stop());
                    return;
                }

                transition = reducer.Step(new Ffi.WatchEventInput.RetryTimerFired());
            }
        }
    }

    private async Task<Ffi.WatchTransition> FetchTicketStepAsync(
        Ffi.WatchReducerHandle reducer,
        string guildId,
        CancellationToken cancellationToken)
    {
        try
        {
            var ticket = await api.WatchTicketAsync(guildId, cancellationToken).ConfigureAwait(false);
            return reducer.Step(new Ffi.WatchEventInput.TicketIssued(ticket));
        }
        catch (ApiException exception) when (exception.Failure == ApiFailure.SignedOut)
        {
            _ = reducer.Step(new Ffi.WatchEventInput.TicketRejectedAuth());
            throw;
        }
        catch (ApiException)
        {
            return reducer.Step(new Ffi.WatchEventInput.TicketTransientError());
        }
        catch (OperationCanceledException) when (!cancellationToken.IsCancellationRequested)
        {
            return reducer.Step(new Ffi.WatchEventInput.TicketTransientError());
        }
    }

    private async Task<Ffi.WatchTransition> RunSocketStepAsync(
        Ffi.WatchReducerHandle reducer,
        Func<Task> onChange,
        CancellationToken cancellationToken)
    {
        var socket = connector.Connect(api.SocketUrl("catalog/ws"));
        await using (socket.ConfigureAwait(false))
        {
            try
            {
                var opened = reducer.Step(new Ffi.WatchEventInput.SocketOpen());
                if (Array.Find(opened.Effects, static effect => effect is Ffi.WatchEffect.SendWatch)
                    is Ffi.WatchEffect.SendWatch sendWatch)
                {
                    var commandJson = Ffi.BotgeClientUniffiMethods.EncodeWatchCommand(
                        new Ffi.WatchCommand.Watch(sendWatch.Ticket));
                    await socket.SendAsync(commandJson, cancellationToken).ConfigureAwait(false);
                }

                await foreach (var text in socket.ReceiveAsync(cancellationToken).ConfigureAwait(false))
                {
                    Ffi.WatchTransition frameTransition;
                    try
                    {
                        var watchEvent = Ffi.BotgeClientUniffiMethods.ParseWatchEvent(text);
                        frameTransition = reducer.Step(new Ffi.WatchEventInput.Frame(watchEvent));
                    }
                    catch (Ffi.BotgeCoreException)
                    {
                        frameTransition = reducer.Step(new Ffi.WatchEventInput.MalformedFrame());
                    }

                    if (Array.Exists(frameTransition.Effects, static effect => effect is Ffi.WatchEffect.RefreshCatalog))
                    {
                        await onChange().ConfigureAwait(false);
                    }

                    if (Array.Exists(frameTransition.Effects, static effect => effect is Ffi.WatchEffect.CloseSocket))
                    {
                        return frameTransition;
                    }
                }

                return reducer.Step(new Ffi.WatchEventInput.SocketClosed());
            }
            catch (OperationCanceledException) when (cancellationToken.IsCancellationRequested)
            {
                return reducer.Step(new Ffi.WatchEventInput.Stop());
            }
            catch (InvalidOperationException)
            {
                return reducer.Step(new Ffi.WatchEventInput.SocketClosed());
            }
            catch (WebSocketException)
            {
                return reducer.Step(new Ffi.WatchEventInput.SocketClosed());
            }
            catch (IOException)
            {
                return reducer.Step(new Ffi.WatchEventInput.SocketClosed());
            }
        }
    }
}
