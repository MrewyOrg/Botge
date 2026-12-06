using System.Net.WebSockets;

namespace Botge.Services;

/// <summary>Opens a Botge WebSocket.</summary>
public sealed class ClientWebSocketConnector : ISocketConnector
{
    /// <summary>Largest text message this client will accept.</summary>
    public const int MaxMessageBytes = 1024 * 1024;

    /// <inheritdoc />
    public IMessageSocket Connect(Uri url) => new Socket(url);

    private sealed class Socket(Uri url) : IMessageSocket
    {
        private readonly ClientWebSocket _socket = new();
        private readonly SemaphoreSlim _connectGate = new(1, 1);

        public async ValueTask SendAsync(string text, CancellationToken cancellationToken)
        {
            await EnsureConnectedAsync(cancellationToken).ConfigureAwait(false);
            var bytes = System.Text.Encoding.UTF8.GetBytes(text);
            await _socket.SendAsync(bytes, WebSocketMessageType.Text, endOfMessage: true, cancellationToken)
                .ConfigureAwait(false);
        }

        public async IAsyncEnumerable<string> ReceiveAsync(
            [System.Runtime.CompilerServices.EnumeratorCancellation] CancellationToken cancellationToken)
        {
            await EnsureConnectedAsync(cancellationToken).ConfigureAwait(false);

            var buffer = new byte[4096];
            while (_socket.State == WebSocketState.Open)
            {
                using var message = new MemoryStream();
                WebSocketReceiveResult result;
                do
                {
                    result = await _socket.ReceiveAsync(buffer, cancellationToken).ConfigureAwait(false);
                    if (result.MessageType == WebSocketMessageType.Close)
                    {
                        yield break;
                    }

                    if (message.Length + result.Count > MaxMessageBytes)
                    {
                        await _socket.CloseAsync(
                            WebSocketCloseStatus.MessageTooBig,
                            "message too big",
                            CancellationToken.None).ConfigureAwait(false);
                        yield break;
                    }

                    if (result.MessageType == WebSocketMessageType.Text)
                    {
                        message.Write(buffer, 0, result.Count);
                    }
                }
                while (!result.EndOfMessage);

                if (result.MessageType == WebSocketMessageType.Text)
                {
                    yield return System.Text.Encoding.UTF8.GetString(message.GetBuffer(), 0, (int)message.Length);
                }
            }
        }

        public async ValueTask DisposeAsync()
        {
            try
            {
                if (_socket.State == WebSocketState.Open)
                {
                    using var closeTimeout = new CancellationTokenSource(TimeSpan.FromSeconds(2));
                    await _socket.CloseAsync(WebSocketCloseStatus.NormalClosure, "bye", closeTimeout.Token)
                        .ConfigureAwait(false);
                }
            }
            catch (WebSocketException)
            {
                // Best-effort close on disposal.
            }
            catch (IOException)
            {
                // Best-effort close on disposal.
            }
            catch (OperationCanceledException)
            {
                // Best-effort close timed out.
            }
            catch (ObjectDisposedException)
            {
                // Already disposed.
            }
            finally
            {
                _socket.Dispose();
                _connectGate.Dispose();
            }
        }

        private async Task EnsureConnectedAsync(CancellationToken cancellationToken)
        {
            if (_socket.State != WebSocketState.None)
            {
                return;
            }

            await _connectGate.WaitAsync(cancellationToken).ConfigureAwait(false);
            try
            {
                if (_socket.State == WebSocketState.None)
                {
                    await _socket.ConnectAsync(url, cancellationToken).ConfigureAwait(false);
                }
            }
            finally
            {
                _connectGate.Release();
            }
        }
    }
}
