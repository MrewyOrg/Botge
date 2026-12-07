using System.Buffers;
using System.Text;

namespace Botge.Api;

internal static class BoundedHttp
{
    public const int DefaultMaxBytes = 8 * 1024 * 1024;
    public const int AuthMaxBytes = 1024 * 1024;
    public const int ImageMaxBytes = 16 * 1024 * 1024;

    public static async Task<byte[]> ReadBytesAsync(
        HttpContent content,
        int maxBytes,
        CancellationToken cancellationToken)
    {
        if (content.Headers.ContentLength is { } contentLength && contentLength > maxBytes)
        {
            throw new InvalidDataException($"Response body exceeded {maxBytes} bytes.");
        }

        var stream = await content.ReadAsStreamAsync(cancellationToken).ConfigureAwait(false);
        await using (stream.ConfigureAwait(false))
        {
            using var buffer = new MemoryStream(
                content.Headers.ContentLength is > 0 and <= 65536
                    ? (int)content.Headers.ContentLength.Value
                    : 0);
            var chunk = ArrayPool<byte>.Shared.Rent(16 * 1024);
            try
            {
                long total = 0;
                while (true)
                {
                    var read = await stream.ReadAsync(chunk.AsMemory(), cancellationToken).ConfigureAwait(false);
                    if (read == 0)
                    {
                        return buffer.ToArray();
                    }

                    total += read;
                    if (total > maxBytes)
                    {
                        throw new InvalidDataException($"Response body exceeded {maxBytes} bytes.");
                    }

                    await buffer.WriteAsync(chunk.AsMemory(0, read), cancellationToken).ConfigureAwait(false);
                }
            }
            finally
            {
                ArrayPool<byte>.Shared.Return(chunk);
            }
        }
    }

    public static async Task<string> ReadStringAsync(
        HttpContent content,
        int maxBytes,
        CancellationToken cancellationToken)
    {
        var bytes = await ReadBytesAsync(content, maxBytes, cancellationToken).ConfigureAwait(false);
        return Encoding.UTF8.GetString(bytes);
    }
}
