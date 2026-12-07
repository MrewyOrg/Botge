using System.Runtime.InteropServices;
using Microsoft.Windows.AppNotifications;
using Microsoft.Windows.AppNotifications.Builder;

namespace Botge.Services;

/// <summary>Posts the Guess match text. Windows can show it on the lock screen.</summary>
public static class GuessNotifier
{
    private static readonly Lock Gate = new();
    private static bool _ready;
    private static string? _last = "";

    /// <summary>Replaces the Guess toast, or removes it when <paramref name="text"/> is null.</summary>
    /// <param name="text">The match summary from <see cref="GuessNotice"/>.</param>
    public static void Show(string? text)
    {
        if (!AppNotificationManager.IsSupported())
        {
            return;
        }

        lock (Gate)
        {
            if (text == _last)
            {
                return;
            }

            _last = text;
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
                    AppHost.Observe(AppNotificationManager.Default.RemoveByTagAsync("guess").AsTask());
                    return;
                }

                var notification = new AppNotificationBuilder()
                    .AddText("Guess")
                    .AddText(text)
                    .SetTag("guess")
                    .BuildNotification();
                AppNotificationManager.Default.Show(notification);
            }
            catch (COMException)
            {
                // An unpackaged app without a Start menu identity cannot post toasts.
            }
        }
    }

    /// <summary>Clears any active Guess toast and unregisters the notification sink.</summary>
    public static void Shutdown()
    {
        lock (Gate)
        {
            if (!_ready)
            {
                return;
            }

            _last = "";
            _ready = false;
            try
            {
                AppHost.Observe(AppNotificationManager.Default.RemoveByTagAsync("guess").AsTask());
                AppNotificationManager.Default.Unregister();
            }
            catch (COMException)
            {
                // Ignore shutdown errors in unpackaged hosts.
            }
        }
    }
}
