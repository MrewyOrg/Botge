using Ffi = uniffi.botge_client_uniffi;

namespace Botge.Images;

/// <summary>Turns catalog image paths into 7TV CDN URLs the app can download.</summary>
public static class EmoteImages
{
    private const string Prefix = "/7tv-cdn/";
    private const string Host = "https://cdn.7tv.app/";

    /// <summary>The catalog path to download. Animated 7TV emotes use GIF. Still ones use PNG.</summary>
    /// <param name="path">A catalog image path such as <c>/7tv-cdn/emote/id/2x.webp</c>.</param>
    /// <param name="isAnimated">Whether the provider advertises an animation.</param>
    /// <returns>The path, with the 7TV extension replaced when the path is a 7TV catalog path.</returns>
    public static string LoadPath(string path, bool isAnimated)
    {
        if (!path.StartsWith(Prefix, StringComparison.Ordinal))
        {
            return path;
        }

        if (Ffi.BotgeClientUniffiMethods.ResolveCdnImageUrl(path, Ffi.CdnUrlPolicy.ForceGifOrPng, isAnimated) is { } resolved
            && resolved.StartsWith(Host, StringComparison.Ordinal))
        {
            return Prefix + resolved[Host.Length..];
        }

        var queryIndex = path.IndexOf('?', StringComparison.Ordinal);
        var file = queryIndex < 0 ? path : path[..queryIndex];
        var query = queryIndex < 0 ? "" : path[queryIndex..];
        var dot = file.LastIndexOf('.', StringComparison.Ordinal);
        var slash = file.LastIndexOf('/', StringComparison.Ordinal);
        var stem = dot > slash ? file[..dot] : file;
        return stem + (isAnimated ? ".gif" : ".png") + query;
    }

    /// <summary>The URL for a load path, or <see langword="null"/> when the path is not a 7TV catalog path.</summary>
    /// <param name="path">A path from <see cref="LoadPath"/>.</param>
    /// <returns>The CDN URL.</returns>
    public static Uri? RequestUrl(string path)
    {
        var queryIndex = path.IndexOf('?', StringComparison.Ordinal);
        var file = queryIndex < 0 ? path : path[..queryIndex];
        return file.EndsWith(".avif", StringComparison.OrdinalIgnoreCase)
            ? null
            : Ffi.BotgeClientUniffiMethods.ResolveCdnImageUrl(path, Ffi.CdnUrlPolicy.PreserveExtension, false) is { } resolved
                && Uri.TryCreate(resolved, UriKind.Absolute, out var uri)
                ? uri
                : null;
    }
}

/// <summary>Resolves the public share URL for an emote.</summary>
public static class EmoteLink
{
    /// <summary>Returns the 7TV emote page when the ID is valid, falling back to the CDN image URL.</summary>
    /// <param name="emote">A catalog or discovered emote.</param>
    /// <returns>The shareable URL, or <see langword="null"/> when unavailable.</returns>
    public static Uri? Url(CatalogEmote emote) =>
        emote.SevenTvId is { } id && SevenTvId.IsValid(id)
            ? new Uri($"https://7tv.app/emotes/{id}")
            : EmoteImages.RequestUrl(emote.Image);
}
