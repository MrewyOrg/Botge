using System.Net;
using Botge.Services;
using SkiaSharp;
using Xunit;

namespace Botge.App.Tests;

public sealed class EmoteFrameLoaderTests
{
    private static readonly byte[] InvalidImageBytes = [1, 2, 3];

    [Fact]
    public void CacheKeyAndConstructorValidationBehaveAsExpected()
    {
        var url = new Uri("https://cdn.example.com/emote.webp");
        Assert.NotEqual(
            EmoteFrameLoader.CacheKey(url, animationsEnabled: false),
            EmoteFrameLoader.CacheKey(url, animationsEnabled: true));
        using var handler = new ScriptedHandler();
        using var http = new HttpClient(handler);
        _ = Assert.Throws<ArgumentOutOfRangeException>(() =>
            new EmoteFrameLoader(http, new EmoteImageCache(), maxConcurrency: 0));
    }

    [Fact]
    public async Task LoadsCachesAndThrottlesConcurrentRequests()
    {
        var png = CreatePngBytes();
        using var handler = new ScriptedHandler();
        var url1 = new Uri("https://cdn.example.com/1.png");
        var url2 = new Uri("https://cdn.example.com/2.png");
        var url3 = new Uri("https://cdn.example.com/3.png");
        var gate = new TaskCompletionSource(TaskCreationOptions.RunContinuationsAsynchronously);
        var entered = new TaskCompletionSource(TaskCreationOptions.RunContinuationsAsynchronously);

        handler.Add(url1, _ => new HttpResponseMessage(HttpStatusCode.OK) { Content = new ByteArrayContent(png) });
        handler.AddAsync(url2, async ct =>
        {
            _ = entered.TrySetResult();
            await gate.Task.WaitAsync(ct);
            return new HttpResponseMessage(HttpStatusCode.OK) { Content = new ByteArrayContent(png) };
        });
        handler.Add(url3, _ => new HttpResponseMessage(HttpStatusCode.OK) { Content = new ByteArrayContent(png) });

        using var http = new HttpClient(handler);
        using var loader = new EmoteFrameLoader(http, new EmoteImageCache(), maxConcurrency: 1);

        Assert.Null(loader.TryGetCached(url1, animationsEnabled: false));
        var unthrottled = await loader.LoadAsync(url1, animationsEnabled: false);
        Assert.NotNull(unthrottled);
        _ = Assert.Single(unthrottled);
        Assert.Same(unthrottled, loader.TryGetCached(url1, animationsEnabled: false));
        Assert.Same(unthrottled, await loader.LoadAsync(url1, animationsEnabled: false));
        Assert.Equal(1, handler.Count(url1));

        // Hold the single semaphore slot on url2, then queue two throttled loads for url3.
        var holding = loader.LoadAsync(url2, animationsEnabled: false, throttled: true);
        await entered.Task;
        var throttledFirst = loader.LoadAsync(url3, animationsEnabled: false, throttled: true);
        var throttledSecond = loader.LoadAsync(url3, animationsEnabled: false, throttled: true);
        _ = gate.TrySetResult();

        var holdFrames = await holding;
        var frames3A = await throttledFirst;
        var frames3B = await throttledSecond;
        Assert.NotNull(holdFrames);
        Assert.NotNull(frames3A);
        Assert.Same(frames3A, frames3B);
        Assert.Equal(1, handler.Count(url3));
    }

    [Fact]
    public async Task ReturnsNullOnErrorsTimeoutsAndDisposalAndPropagatesCancellation()
    {
        using var handler = new ScriptedHandler();
        var notFoundUrl = new Uri("https://cdn.example.com/404.png");
        var badImageUrl = new Uri("https://cdn.example.com/bad.png");
        var oversizeUrl = new Uri("https://cdn.example.com/huge.png");
        var faultUrl = new Uri("https://cdn.example.com/io.png");
        var timeoutUrl = new Uri("https://cdn.example.com/timeout.png");
        var cancelUrl = new Uri("https://cdn.example.com/cancel.png");

        handler.Add(notFoundUrl, _ => new HttpResponseMessage(HttpStatusCode.NotFound));
        handler.Add(badImageUrl, _ => new HttpResponseMessage(HttpStatusCode.OK)
        {
            Content = new ByteArrayContent(InvalidImageBytes),
        });
        handler.Add(oversizeUrl, _ =>
        {
            var content = new ByteArrayContent([]);
            content.Headers.ContentLength = (16 * 1024 * 1024) + 1;
            return new HttpResponseMessage(HttpStatusCode.OK) { Content = content };
        });
        handler.Add(faultUrl, _ => throw new HttpRequestException("offline"));
        handler.Add(timeoutUrl, _ => throw new TaskCanceledException("timeout"));
        handler.AddAsync(cancelUrl, async ct =>
        {
            await Task.Delay(TimeSpan.FromSeconds(10), ct);
            return new HttpResponseMessage(HttpStatusCode.OK);
        });

        using var http = new HttpClient(handler);
        using var loader = new EmoteFrameLoader(http, new EmoteImageCache());

        Assert.Null(await loader.LoadAsync(notFoundUrl, animationsEnabled: false));
        Assert.Null(await loader.LoadAsync(badImageUrl, animationsEnabled: false));
        Assert.Null(await loader.LoadAsync(oversizeUrl, animationsEnabled: false));
        Assert.Null(await loader.LoadAsync(faultUrl, animationsEnabled: false));
        Assert.Null(await loader.LoadAsync(timeoutUrl, animationsEnabled: false));

        using var cts = new CancellationTokenSource();
        var pendingCancel = loader.LoadAsync(cancelUrl, animationsEnabled: false, cancellationToken: cts.Token);
        await cts.CancelAsync();
        _ = await Assert.ThrowsAnyAsync<OperationCanceledException>(() => pendingCancel);

        loader.Dispose();
        Assert.Null(await loader.LoadAsync(notFoundUrl, animationsEnabled: false, throttled: true));
    }

    private static byte[] CreatePngBytes()
    {
        using var bitmap = new SKBitmap(2, 2);
        bitmap.Erase(SKColors.Green);
        using var image = SKImage.FromBitmap(bitmap);
        using var data = image.Encode(SKEncodedImageFormat.Png, 100);
        return data.ToArray();
    }

    private sealed class ScriptedHandler : HttpMessageHandler
    {
        private readonly Dictionary<Uri, Func<CancellationToken, Task<HttpResponseMessage>>> _routes = [];
        private readonly Dictionary<Uri, int> _counts = [];

        public void Add(Uri url, Func<CancellationToken, HttpResponseMessage> syncFactory) =>
            _routes[url] = ct => Task.FromResult(syncFactory(ct));

        public void AddAsync(Uri url, Func<CancellationToken, Task<HttpResponseMessage>> asyncFactory) =>
            _routes[url] = asyncFactory;

        public int Count(Uri url) => _counts.GetValueOrDefault(url);

        protected override Task<HttpResponseMessage> SendAsync(HttpRequestMessage request, CancellationToken cancellationToken)
        {
            var url = request.RequestUri!;
            lock (_counts)
            {
                _counts[url] = _counts.GetValueOrDefault(url) + 1;
            }

            return _routes[url](cancellationToken);
        }
    }
}
