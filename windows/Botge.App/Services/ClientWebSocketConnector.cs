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

        public async ValueTask SendAsync(string text, CancellationToken cancellationToken)
        {
            if (_socket.State == WebSocketState.None)
            {
                await _socket.ConnectAsync(url, cancellationToken).ConfigureAwait(false);
            }

            var bytes = System.Text.Encoding.UTF8.GetBytes(text);
            await _socket.SendAsync(bytes, WebSocketMessageType.Text, endOfMessage: true, cancellationToken)
                .ConfigureAwait(false);
        }

        public async IAsyncEnumerable<string> ReceiveAsync(
            [System.Runtime.CompilerServices.EnumeratorCancellation] CancellationToken cancellationToken)
        {
            if (_socket.State == WebSocketState.None)
            {
                await _socket.ConnectAsync(url, cancellationToken).ConfigureAwait(false);
            }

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

                    message.Write(buffer, 0, result.Count);
                }
                while (!result.EndOfMessage);

                yield return System.Text.Encoding.UTF8.GetString(message.GetBuffer(), 0, (int)message.Length);
            }
        }

        public async ValueTask DisposeAsync()
        {
            if (_socket.State == WebSocketState.Open)
            {
                await _socket.CloseAsync(WebSocketCloseStatus.NormalClosure, "bye", CancellationToken.None)
                    .ConfigureAwait(false);
            }

            _socket.Dispose();
        }
    }
}
