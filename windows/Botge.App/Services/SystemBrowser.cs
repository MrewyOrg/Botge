using System.Diagnostics;

namespace Botge.Services;

/// <summary>Opens Discord in the user's browser.</summary>
public sealed class SystemBrowser : IBrowser
{
    /// <inheritdoc />
    public void Open(Uri url)
    {
        if (!url.IsAbsoluteUri || !string.Equals(url.Scheme, Uri.UriSchemeHttps, StringComparison.OrdinalIgnoreCase))
        {
            throw new ArgumentException("Only HTTPS URLs can be opened in the browser.", nameof(url));
        }

        using var process = Process.Start(new ProcessStartInfo(url.AbsoluteUri) { UseShellExecute = true });
    }
}
