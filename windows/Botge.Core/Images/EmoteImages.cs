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

        var queryIndex = path.IndexOf('?', StringComparison.Ordinal);
        var file = queryIndex < 0 ? path : path[..queryIndex];
        var query = queryIndex < 0 ? "" : path[queryIndex..];
        var dot = file.LastIndexOf('.');
        var slash = file.LastIndexOf('/');
        var stem = dot > slash ? file[..dot] : file;
        return stem + (isAnimated ? ".gif" : ".png") + query;
    }

    /// <summary>The URL for a load path, or <see langword="null"/> when the path is not a 7TV catalog path.</summary>
    /// <param name="path">A path from <see cref="LoadPath"/>.</param>
    /// <returns>The CDN URL.</returns>
    public static Uri? RequestUrl(string path)
    {
        if (!path.StartsWith('/')
            || path.Contains('\\', StringComparison.Ordinal)
            || path.Contains("..", StringComparison.Ordinal))
        {
            return null;
        }

        var queryIndex = path.IndexOf('?', StringComparison.Ordinal);
        var file = queryIndex < 0 ? path : path[..queryIndex];
        var slash = file.IndexOf('/', 1);
        if (slash < 0 || file[..slash] != "/7tv-cdn")
        {
            return null;
        }

        var rest = file[(slash + 1)..];
        if (rest.EndsWith(".avif", StringComparison.OrdinalIgnoreCase))
        {
            return null;
        }

        var query = queryIndex < 0 ? "" : path[queryIndex..];
        return new Uri(Host + rest + query);
    }
}
