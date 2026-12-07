using Microsoft.Windows.AppNotifications;

namespace Botge.Services;

/// <summary>Posts the Guess match text. Windows can show it on the lock screen.</summary>
public static class GuessNotifier
{
    private static bool _ready;
    private static string? _last = "";

    /// <summary>Replaces the Guess toast, or removes it when <paramref name="text"/> is null.</summary>
    /// <param name="text">The match summary from <see cref="GuessNotice"/>.</param>
    public static void Show(string? text)
    {
        if (text == _last)
        {
            return;
        }

        _last = text;
        if (!AppNotificationManager.IsSupported())
        {
            return;
        }

        try
        {
            if (!_ready)
            {
                var iconPath = Path.Join(AppContext.BaseDirectory, "Assets", "Botge.ico");
                if (!AppHost.IsPackaged && File.Exists(iconPath))
                {
                    AppNotificationManager.Default.Register("Botge", new Uri(iconPath));
                }
                else
                {
                    AppNotificationManager.Default.Register();
                }

                _ready = true;
            }

            if (text is null)
            {
                _ = AppNotificationManager.Default.RemoveByTagAsync("guess");
                return;
            }

            var body = System.Security.SecurityElement.Escape(text);
            var notification = new AppNotification(
                "<toast><visual><binding template=\"ToastGeneric\"><text>Guess</text><text>"
                + body
                + "</text></binding></visual></toast>")
            {
                Tag = "guess",
            };
            AppNotificationManager.Default.Show(notification);
        }
        catch (System.Runtime.InteropServices.COMException)
        {
            // An unpackaged app without a Start menu identity cannot post toasts.
        }
    }

    /// <summary>Clears any active Guess toast and unregisters the notification sink.</summary>
    public static void Shutdown()
    {
        if (!_ready)
        {
            return;
        }

        _last = "";
        _ready = false;
        try
        {
            _ = AppNotificationManager.Default.RemoveByTagAsync("guess");
            AppNotificationManager.Default.Unregister();
        }
        catch (System.Runtime.InteropServices.COMException)
        {
            // Ignore shutdown errors in unpackaged hosts.
        }
    }
}
