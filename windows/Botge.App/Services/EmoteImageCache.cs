namespace Botge.Services;

/// <summary>Thread-safe LRU cache of decoded emote frames bounded by decoded pixel bytes.</summary>
public sealed class EmoteImageCache
{
    /// <summary>Default decoded pixel budget (64 MiB).</summary>
    public const long DefaultMaxBytes = 64L * 1024L * 1024L;

    private readonly Lock _gate = new();
    private readonly Dictionary<string, LinkedListNode<CacheEntry>> _entries = [with(StringComparer.Ordinal)];
    private readonly LinkedList<CacheEntry> _order = new();
    private long _totalBytes;

    /// <summary>Creates a cache bounded to <paramref name="maxBytes"/> decoded bytes.</summary>
    /// <param name="maxBytes">Maximum decoded pixel bytes to retain. Defaults to 64 MiB.</param>
    public EmoteImageCache(long maxBytes = DefaultMaxBytes)
    {
        ArgumentOutOfRangeException.ThrowIfLessThanOrEqual(maxBytes, 0L);
        MaxBytes = maxBytes;
    }

    /// <summary>Maximum decoded bytes retained by this cache.</summary>
    public long MaxBytes { get; }

    /// <summary>Current decoded bytes held across cached entries.</summary>
    public long TotalBytes
    {
        get
        {
            lock (_gate)
            {
                return _totalBytes;
            }
        }
    }

    /// <summary>Number of cached emotes currently stored.</summary>
    public int Count
    {
        get
        {
            lock (_gate)
            {
                return _entries.Count;
            }
        }
    }

    /// <summary>Computes the decoded BGRA byte cost across every frame in <paramref name="frames"/>.</summary>
    /// <param name="frames">Decoded frames.</param>
    /// <returns>Total byte count.</returns>
    public static long CostOf(IReadOnlyList<EmoteFrame> frames)
    {
        long total = 0;
        for (var i = 0; i < frames.Count; i++)
        {
            total += frames[i].Bgra.Length;
        }

        return total;
    }

    /// <summary>Returns cached frames for <paramref name="key"/> and promotes the entry to most recently used.</summary>
    /// <param name="key">Cache key.</param>
    /// <param name="frames">Cached frames when present.</param>
    /// <returns><see langword="true"/> when found.</returns>
    public bool TryGet(string key, out IReadOnlyList<EmoteFrame> frames)
    {
        lock (_gate)
        {
            if (_entries.TryGetValue(key, out var node))
            {
                _order.Remove(node);
                _order.AddFirst(node);
                frames = node.Value.Frames;
                return true;
            }
        }

        frames = [];
        return false;
    }

    /// <summary>Inserts or updates <paramref name="key"/> with <paramref name="frames"/>, evicting older entries if needed.</summary>
    /// <param name="key">Cache key.</param>
    /// <param name="frames">Decoded frames.</param>
    public void Set(string key, IReadOnlyList<EmoteFrame> frames)
    {
        var cost = CostOf(frames);
        if (cost > MaxBytes)
        {
            return;
        }

        lock (_gate)
        {
            if (_entries.TryGetValue(key, out var existing))
            {
                _totalBytes -= existing.Value.Cost;
                _order.Remove(existing);
                existing.Value = new CacheEntry(key, frames, cost);
                _order.AddFirst(existing);
                _totalBytes += cost;
            }
            else
            {
                var node = new LinkedListNode<CacheEntry>(new CacheEntry(key, frames, cost));
                _order.AddFirst(node);
                _entries[key] = node;
                _totalBytes += cost;
            }

            while (_totalBytes > MaxBytes && _order.Last is { } victim)
            {
                _order.RemoveLast();
                _ = _entries.Remove(victim.Value.Key);
                _totalBytes -= victim.Value.Cost;
            }
        }
    }

    /// <summary>Removes every cached entry.</summary>
    public void Clear()
    {
        lock (_gate)
        {
            _entries.Clear();
            _order.Clear();
            _totalBytes = 0;
        }
    }

    private sealed record CacheEntry(string Key, IReadOnlyList<EmoteFrame> Frames, long Cost);
}
