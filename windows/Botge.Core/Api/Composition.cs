namespace Botge.Api;

/// <summary>The layers of an <c>/emote-compose</c> command, in order.</summary>
public sealed class Composition
{
    /// <summary>Most layers one composition holds, matching the bot's command limit.</summary>
    public const int MaxLayers = 32;

    private readonly List<CatalogEmote> _layers = [];

    /// <summary>The layers in composition order.</summary>
    public IReadOnlyList<CatalogEmote> Layers => _layers;

    /// <summary>Whether no more layers fit.</summary>
    public bool IsFull => _layers.Count >= MaxLayers;

    /// <summary>The space-separated tokens to paste into <c>/emote-compose</c>.</summary>
    public string CommandText => string.Join(
        ' ',
        _layers.Select(static layer => layer.ComposeToken).OfType<string>());

    /// <summary>Layers grouped into columns: each regular emote followed by its overlays.</summary>
    public IReadOnlyList<IReadOnlyList<CatalogEmote>> Columns
    {
        get
        {
            List<List<CatalogEmote>> grouped = [];
            foreach (var layer in _layers)
            {
                if (layer.IsOverlay && grouped.Count > 0)
                {
                    grouped[^1].Add(layer);
                }
                else
                {
                    grouped.Add([layer]);
                }
            }

            return grouped;
        }
    }

    /// <summary>Whether <paramref name="token"/> is a valid compose token (at least two non-whitespace characters).</summary>
    /// <param name="token">The candidate compose token.</param>
    /// <returns><see langword="true"/> when valid.</returns>
    public static bool IsComposeToken(string token) =>
        uniffi.botge_client_uniffi.BotgeClientUniffiMethods.IsComposeToken(token);

    /// <summary>Appends <paramref name="emote"/> when it has a valid compose token and room remains.</summary>
    /// <param name="emote">The emote to append.</param>
    /// <returns><see langword="true"/> when the layer was added.</returns>
    public bool Add(CatalogEmote emote)
    {
        if (IsFull || emote.ComposeToken is not { } token || !IsComposeToken(token))
        {
            return false;
        }

        _layers.Add(emote);
        return true;
    }

    /// <summary>Removes the layer at <paramref name="index"/> when in range.</summary>
    /// <param name="index">Zero-based layer index.</param>
    /// <returns><see langword="true"/> when a layer was removed.</returns>
    public bool RemoveAt(int index)
    {
        if (index < 0 || index >= _layers.Count)
        {
            return false;
        }

        _layers.RemoveAt(index);
        return true;
    }

    /// <summary>Moves one layer to another position within the composition.</summary>
    /// <param name="fromIndex">Current zero-based layer index.</param>
    /// <param name="toIndex">Destination zero-based layer index.</param>
    /// <returns><see langword="true"/> when the layer moved.</returns>
    public bool Move(int fromIndex, int toIndex)
    {
        if (fromIndex < 0
            || fromIndex >= _layers.Count
            || toIndex < 0
            || toIndex >= _layers.Count
            || fromIndex == toIndex)
        {
            return false;
        }

        var item = _layers[fromIndex];
        _layers.RemoveAt(fromIndex);
        _layers.Insert(toIndex, item);
        return true;
    }

    /// <summary>Removes every layer.</summary>
    public void Clear() => _layers.Clear();
}
