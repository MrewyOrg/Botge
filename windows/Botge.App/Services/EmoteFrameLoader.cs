using System.Globalization;
using System.Net.WebSockets;

namespace Botge.Services;

/// <summary>Downloads, decodes, and caches emote frames with optional tile concurrency throttling.</summary>
public sealed class EmoteFrameLoader : IDisposable
{
    private readonly HttpClient _http;
    private readonly EmoteImageCache _cache;
    private readonly SemaphoreSlim _throttle;
    private volatile bool _disposed;

    /// <summary>Creates a frame loader backed by <paramref name="http"/> and <paramref name="cache"/>.</summary>
    /// <param name="http">HTTP client for downloading emote assets.</param>
    /// <param name="cache">Decoded frame LRU cache.</param>
    /// <param name="maxConcurrency">Maximum concurrent throttled downloads.</param>
    public EmoteFrameLoader(HttpClient http, EmoteImageCache cache, int maxConcurrency = 6)
    {
        ArgumentOutOfRangeException.ThrowIfLessThan(maxConcurrency, 1);
        _http = http;
        _cache = cache;
        _throttle = new SemaphoreSlim(maxConcurrency, maxConcurrency);
    }

    /// <summary>Builds the cache key for <paramref name="url"/> and animation mode.</summary>
    /// <param name="url">Emote image URL.</param>
    /// <param name="animationsEnabled">Whether animated frames are kept.</param>
    /// <returns>Stable cache key.</returns>
    public static string CacheKey(Uri url, bool animationsEnabled) =>
        string.Create(CultureInfo.InvariantCulture, $"{url}|{(animationsEnabled ? 1 : 0)}");

    /// <summary>Returns cached frames for <paramref name="url"/> when already decoded.</summary>
    /// <param name="url">Emote image URL.</param>
    /// <param name="animationsEnabled">Whether animated frames are kept.</param>
    /// <returns>Cached frames, or <see langword="null"/> on a cache miss.</returns>
    public IReadOnlyList<EmoteFrame>? TryGetCached(Uri url, bool animationsEnabled) =>
        _cache.TryGet(CacheKey(url, animationsEnabled), out var cached) ? cached : null;

    /// <summary>Loads, decodes, and caches frames for <paramref name="url"/>.</summary>
    /// <param name="url">Emote image URL.</param>
    /// <param name="animationsEnabled">Whether animated frames are kept.</param>
    /// <param name="throttled">Whether to queue behind the tile concurrency semaphore.</param>
    /// <param name="cancellationToken">Cancels the load.</param>
    /// <returns>Decoded frames, or <see langword="null"/> when loading or decoding failed.</returns>
    public async Task<IReadOnlyList<EmoteFrame>?> LoadAsync(
        Uri url,
        bool animationsEnabled,
        bool throttled = false,
        CancellationToken cancellationToken = default)
    {
        var cacheKey = CacheKey(url, animationsEnabled);
        if (_cache.TryGet(cacheKey, out var cached))
        {
            return cached;
        }

        if (!throttled)
        {
            return await DownloadAndDecodeAsync(url, cacheKey, animationsEnabled, cancellationToken)
                .ConfigureAwait(false);
        }

        if (_disposed)
        {
            return null;
        }

        try
        {
            await _throttle.WaitAsync(cancellationToken).ConfigureAwait(false);
        }
        catch (ObjectDisposedException)
        {
            return null;
        }

        try
        {
            return _cache.TryGet(cacheKey, out var cachedAfterWait)
                ? cachedAfterWait
                : await DownloadAndDecodeAsync(url, cacheKey, animationsEnabled, cancellationToken)
                    .ConfigureAwait(false);
        }
        finally
        {
            try
            {
                _ = _throttle.Release();
            }
            catch (ObjectDisposedException)
            {
                // Disposed while a throttled load was completing.
            }
        }
    }

    /// <summary>Releases the download semaphore.</summary>
    public void Dispose()
    {
        _disposed = true;
        _throttle.Dispose();
    }

    private async Task<IReadOnlyList<EmoteFrame>?> DownloadAndDecodeAsync(
        Uri url,
        string cacheKey,
        bool animationsEnabled,
        CancellationToken cancellationToken)
    {
        try
        {
            using var response = await _http.GetAsync(url, HttpCompletionOption.ResponseHeadersRead, cancellationToken)
                .ConfigureAwait(false);
            if (!response.IsSuccessStatusCode)
            {
                return null;
            }

            var bytes = await BoundedHttp.ReadBytesAsync(response.Content, BoundedHttp.ImageMaxBytes, cancellationToken)
                .ConfigureAwait(false);
            var frames = await Task.Run(() => EmoteFrames.Decode(bytes, animationsEnabled), cancellationToken)
                .ConfigureAwait(false);
            _cache.Set(cacheKey, frames);
            return frames;
        }
        catch (OperationCanceledException) when (!cancellationToken.IsCancellationRequested)
        {
            return null;
        }
        catch (Exception exception) when (exception is HttpRequestException
            or IOException
            or InvalidDataException
            or ApiException
            or ObjectDisposedException
            or WebSocketException)
        {
            return null;
        }
    }
}
