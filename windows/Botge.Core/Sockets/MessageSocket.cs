using System.Net.WebSockets;
using System.Runtime.CompilerServices;

namespace Botge.Sockets;

/// <summary>A text WebSocket.</summary>
public interface IMessageSocket : IAsyncDisposable
{
    /// <summary>Sends one text message.</summary>
    /// <param name="text">The message.</param>
    /// <param name="cancellationToken">Cancels the send.</param>
    /// <returns>A task that completes when the message is queued.</returns>
    ValueTask SendAsync(string text, CancellationToken cancellationToken);

    /// <summary>Reads text messages until the socket closes.</summary>
    /// <param name="cancellationToken">Cancels the read.</param>
    /// <returns>The messages.</returns>
    IAsyncEnumerable<string> ReceiveAsync(CancellationToken cancellationToken);
}

/// <summary>Opens WebSocket connections.</summary>
public interface ISocketConnector
{
    /// <summary>Opens a connection.</summary>
    /// <param name="url">The ws or wss URL.</param>
    /// <returns>The socket.</returns>
    IMessageSocket Connect(Uri url);
}

/// <summary>Keeps a catalog watch open and reports when the catalog may have changed.</summary>
public sealed class CatalogWatch
{
    /// <summary>The first reconnect delay.</summary>
    public static readonly TimeSpan InitialDelay = TimeSpan.FromSeconds(1);

    /// <summary>The longest reconnect delay.</summary>
    public static readonly TimeSpan MaximumDelay = TimeSpan.FromSeconds(30);

    private readonly BotgeApi _api;
    private readonly ISocketConnector _connector;
    private readonly Func<TimeSpan, CancellationToken, Task> _pause;

    /// <summary>Creates a watch.</summary>
    /// <param name="api">Issues watch tickets.</param>
    /// <param name="connector">Opens connections.</param>
    /// <param name="pause">Waits between attempts. Tests skip the wait.</param>
    public CatalogWatch(
        BotgeApi api,
        ISocketConnector connector,
        Func<TimeSpan, CancellationToken, Task>? pause = null)
    {
        _api = api;
        _connector = connector;
        _pause = pause ?? ((delay, token) => Task.Delay(delay, token));
    }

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
        var delay = InitialDelay;
        var reconnecting = false;
        while (!cancellationToken.IsCancellationRequested)
        {
            try
            {
                var accepted = await SessionAsync(guildId, reconnecting, onChange, cancellationToken)
                    .ConfigureAwait(false);
                if (accepted)
                {
                    delay = InitialDelay;
                }
            }
            catch (ApiException exception) when (exception.Failure == ApiFailure.SignedOut)
            {
                throw;
            }
            catch (ApiException)
            {
                // Failed tickets and connections are retried.
            }
            catch (OperationCanceledException) when (cancellationToken.IsCancellationRequested)
            {
                return;
            }
            catch (OperationCanceledException)
            {
                // HTTP timeout; reconnect after backoff.
            }

            reconnecting = true;
            try
            {
                await _pause(delay, cancellationToken).ConfigureAwait(false);
            }
            catch (OperationCanceledException)
            {
                return;
            }

            var next = delay + delay;
            delay = next > MaximumDelay ? MaximumDelay : next;
        }
    }

    private async Task<bool> SessionAsync(
        string guildId,
        bool catchesUp,
        Func<Task> onChange,
        CancellationToken cancellationToken)
    {
        var ticket = await _api.WatchTicketAsync(guildId, cancellationToken).ConfigureAwait(false);
        var socket = _connector.Connect(_api.SocketUrl("catalog/ws"));
        await using (socket.ConfigureAwait(false))
        {
            var accepted = false;
            try
            {
                await socket.SendAsync(
                    JsonTicket("watch", ticket),
                    cancellationToken).ConfigureAwait(false);
                await foreach (var text in socket.ReceiveAsync(cancellationToken).ConfigureAwait(false))
                {
                    using var document = System.Text.Json.JsonDocument.Parse(text);
                    if (!document.RootElement.TryGetProperty("type", out var typeElement)
                        || typeElement.ValueKind != System.Text.Json.JsonValueKind.String)
                    {
                        break;
                    }

                    var type = typeElement.GetString();
                    if (type == "watching")
                    {
                        accepted = true;
                        if (catchesUp)
                        {
                            await onChange().ConfigureAwait(false);
                        }
                    }
                    else if (type == "changed")
                    {
                        await onChange().ConfigureAwait(false);
                    }
                    else
                    {
                        break;
                    }
                }
            }
            catch (OperationCanceledException) when (cancellationToken.IsCancellationRequested)
            {
                throw;
            }
            catch (System.Text.Json.JsonException)
            {
                // A malformed frame ends this connection.
            }
            catch (InvalidOperationException)
            {
                // The socket closed.
            }
            catch (WebSocketException)
            {
                // The WebSocket connection failed; the caller reconnects.
            }
            catch (IOException)
            {
                // The connection ended; the caller reconnects.
            }

            return accepted;
        }
    }

    private static string JsonTicket(string type, string ticket) =>
        System.Text.Json.JsonSerializer.Serialize(new Ticket(type, ticket));

    private sealed record Ticket(
        [property: System.Text.Json.Serialization.JsonPropertyName("type")] string Type,
        [property: System.Text.Json.Serialization.JsonPropertyName("ticket")] string TicketValue);
}
