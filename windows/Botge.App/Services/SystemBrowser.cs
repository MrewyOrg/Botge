using System.Diagnostics;

namespace Botge.Services;

/// <summary>Opens Discord in the user's browser.</summary>
public sealed class SystemBrowser : IBrowser
{
    /// <inheritdoc />
    public void Open(Uri url)
    {
        Process.Start(new ProcessStartInfo(url.AbsoluteUri) { UseShellExecute = true });
    }
}
