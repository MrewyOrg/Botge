using Microsoft.UI.Xaml;
using Microsoft.UI.Xaml.Controls;

namespace Botge.Pages;

/// <summary>Version, terms, privacy, and license.</summary>
public sealed partial class AboutPage : Page
{
    /// <summary>Creates the page.</summary>
    public AboutPage()
    {
        InitializeComponent();
        var version = typeof(AboutPage).Assembly.GetName().Version;
        Version.Text = version is null ? "Botge" : $"Version {version}";
        LockTimeout.ItemsSource = Enum.GetValues<AppLockTimeout>();
        LockTimeout.SelectedItem = AppLockPreferences.Timeout;
        Lock.IsChecked = AppLockPreferences.IsEnabled;
        _ready = true;
    }

    private bool _ready;

    private async void Lock_Changed(object sender, RoutedEventArgs args)
    {
        if (!_ready)
        {
            return;
        }

        var enabled = Lock.IsChecked == true;
        if (enabled)
        {
            var result = await Windows.Security.Credentials.UI.UserConsentVerifier.RequestVerificationAsync(
                "Turn on App Lock");
            if (result != Windows.Security.Credentials.UI.UserConsentVerificationResult.Verified)
            {
                _ready = false;
                Lock.IsChecked = false;
                _ready = true;
                LockNotice.Text = "Windows Hello did not confirm App Lock.";
                return;
            }
        }

        AppLockPreferences.Save(enabled, LockTimeout.SelectedItem is AppLockTimeout timeout
            ? timeout
            : AppLockTimeout.Immediately);
        LockNotice.Text = enabled ? "App Lock is on." : "";
    }

    private void LockTimeout_SelectionChanged(object sender, SelectionChangedEventArgs args)
    {
        if (!_ready || LockTimeout.SelectedItem is not AppLockTimeout timeout)
        {
            return;
        }

        AppLockPreferences.Save(Lock.IsChecked == true, timeout);
    }
}
