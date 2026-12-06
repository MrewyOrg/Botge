using Xunit;

namespace Botge.App.Tests;

public sealed class EmoteImageCacheTests
{
    [Fact]
    public void RejectsNonPositiveCapacityAndTracksLruEvictionAndUpdates()
    {
        Assert.Throws<ArgumentOutOfRangeException>(() => new EmoteImageCache(0));
        Assert.Throws<ArgumentOutOfRangeException>(() => new EmoteImageCache(-8));

        var cache = new EmoteImageCache(10);
        IReadOnlyList<EmoteFrame> f4 = [new EmoteFrame(new byte[4], 1, 1, 0)];
        IReadOnlyList<EmoteFrame> f5 = [new EmoteFrame(new byte[5], 1, 1, 0), new EmoteFrame(new byte[2], 1, 1, 100)];
        IReadOnlyList<EmoteFrame> f6 = [new EmoteFrame(new byte[6], 1, 1, 0)];
        IReadOnlyList<EmoteFrame> oversized = [new EmoteFrame(new byte[11], 1, 1, 0)];

        Assert.Equal(7, EmoteImageCache.CostOf(f5));
        Assert.False(cache.TryGet("missing", out _));

        // Oversized entry is ignored.
        cache.Set("too-big", oversized);
        Assert.Equal(0, cache.Count);
        Assert.Equal(0, cache.TotalBytes);

        // Insert a (4B) and b (4B) -> 8B.
        cache.Set("a", f4);
        cache.Set("b", f4);
        Assert.Equal(2, cache.Count);
        Assert.Equal(8, cache.TotalBytes);

        // Access a so b becomes least recently used, then add c (6B) -> b evicted, a + c remain (10B).
        Assert.True(cache.TryGet("a", out var hitA));
        Assert.Same(f4, hitA);
        cache.Set("c", f6);
        Assert.False(cache.TryGet("b", out _));
        Assert.True(cache.TryGet("a", out _));
        Assert.True(cache.TryGet("c", out _));
        Assert.Equal(10, cache.TotalBytes);

        // Replacing existing key "c" (6B -> 7B) evicts "a" (4B) and drops TotalBytes to 7B.
        cache.Set("c", f5);
        Assert.False(cache.TryGet("a", out _));
        Assert.True(cache.TryGet("c", out var hitC));
        Assert.Same(f5, hitC);
        Assert.Equal(7, cache.TotalBytes);

        cache.Clear();
        Assert.Equal(0, cache.Count);
        Assert.Equal(0, cache.TotalBytes);
    }
}
