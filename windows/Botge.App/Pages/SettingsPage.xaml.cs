using System.Runtime.InteropServices;
using Microsoft.UI.Xaml;
using Microsoft.UI.Xaml.Controls;

namespace Botge.Pages;

/// <summary>In-shell app preferences, Windows Hello App Lock, cache, account, and legal info.</summary>
public sealed partial class SettingsPage : Page
{
    private static readonly ThemeChoice[] ThemeChoices =
    [
        new(AppearancePreference.System, "Use system setting"),
        new(AppearancePreference.Light, "Light"),
        new(AppearancePreference.Dark, "Dark"),
    ];

    private static readonly LockTimeoutChoice[] TimeoutChoices =
    [
        new(AppLockTimeout.Immediately, "Immediately"),
        new(AppLockTimeout.OneMinute, "After 1 minute"),
        new(AppLockTimeout.FifteenMinutes, "After 15 minutes"),
        new(AppLockTimeout.OneHour, "After 1 hour"),
    ];

    private readonly Func<string, string, Task<WindowsHelloResult>> _verifyWithHello;
    private readonly Action<AppearancePreference> _onAppearanceChanged;
    private readonly Func<Task> _onSignOut;
    private readonly Action _onClearCache;
    private bool _ready;
    private bool _verifyingLock;
    private bool _signingOut;

    /// <summary>Creates the settings page.</summary>
    /// <param name="verifyWithHello">Prompts Windows Hello for toggling App Lock.</param>
    /// <param name="onAppearanceChanged">Applies a theme update to open windows.</param>
    /// <param name="onSignOut">Signs out and returns to the login view.</param>
    /// <param name="onClearCache">Clears cached emote frames and disk snapshots.</param>
    public SettingsPage(
        Func<string, string, Task<WindowsHelloResult>> verifyWithHello,
        Action<AppearancePreference> onAppearanceChanged,
        Func<Task> onSignOut,
        Action onClearCache)
    {
        _verifyWithHello = verifyWithHello;
        _onAppearanceChanged = onAppearanceChanged;
        _onSignOut = onSignOut;
        _onClearCache = onClearCache;
        InitializeComponent();

        var preferences = AppPreferences.Load();
        ThemePicker.ItemsSource = ThemeChoices;
        ThemePicker.SelectedItem = Array.Find(ThemeChoices, item => item.Value == preferences.Appearance)
            ?? ThemeChoices[0];

        LockSwitch.IsOn = preferences.AppLock;
        LockTimeoutPicker.ItemsSource = TimeoutChoices;
        LockTimeoutPicker.SelectedItem = Array.Find(TimeoutChoices, item => item.Value == preferences.AppLockTimeout)
            ?? TimeoutChoices[0];
        LockTimeoutPicker.IsEnabled = LockSwitch.IsOn;

        VersionText.Text = $"Version {AppHost.AppVersion}";
        _ready = true;
    }

    private void ThemePicker_SelectionChanged(object sender, SelectionChangedEventArgs args)
    {
        if (!_ready || ThemePicker.SelectedItem is not ThemeChoice choice)
        {
            return;
        }

        AppPreferences.SaveAppearance(choice.Value);
        _onAppearanceChanged(choice.Value);
    }

    private async void LockSwitch_Toggled(object sender, RoutedEventArgs args)
    {
        if (!_ready || _verifyingLock)
        {
            return;
        }

        _verifyingLock = true;
        LockSwitch.IsEnabled = false;
        try
        {
            var next = LockSwitch.IsOn;
            var prompt = next ? "Turn on Botge App Lock" : "Turn off Botge App Lock";
            var failure = next
                ? "Windows Hello could not turn on App Lock."
                : "Windows Hello is required to turn off App Lock.";
            var result = await _verifyWithHello(prompt, failure);
            if (!result.Verified)
            {
                _ready = false;
                try
                {
                    LockSwitch.IsOn = !next;
                }
                finally
                {
                    _ready = true;
                }

                ShowStatus(InfoBarSeverity.Warning, "Windows Hello", result.Message ?? failure);
                return;
            }

            StatusBar.IsOpen = false;
            LockTimeoutPicker.IsEnabled = next;
            AppPreferences.SaveAppLock(next, SelectedTimeout());
        }
        catch (Exception exception) when (exception is OperationCanceledException or ObjectDisposedException or COMException)
        {
            // Window closed during Windows Hello verification.
        }
        finally
        {
            LockSwitch.IsEnabled = true;
            _verifyingLock = false;
        }
    }

    private void LockTimeoutPicker_SelectionChanged(object sender, SelectionChangedEventArgs args)
    {
        if (!_ready)
        {
            return;
        }

        AppPreferences.SaveAppLock(LockSwitch.IsOn, SelectedTimeout());
    }

    private void ClearCache_Click(object sender, RoutedEventArgs args)
    {
        _onClearCache();
        ShowStatus(InfoBarSeverity.Success, "Cache cleared", "Cached emotes and server snapshots have been removed.");
    }

    private async void SignOut_Click(object sender, RoutedEventArgs args)
    {
        if (_signingOut)
        {
            return;
        }

        if (!await AppHost.ConfirmAsync(
            XamlRoot,
            "Sign out of Discord?",
            "Your local tokens and cached server snapshots will be removed.",
            "Sign out"))
        {
            return;
        }

        _signingOut = true;
        try
        {
            await _onSignOut();
        }
        catch (IOException)
        {
            ShowStatus(
                InfoBarSeverity.Error,
                "Couldn’t log out",
                "Botge couldn’t remove your login from this device, so you’re still logged in.");
        }
        catch (Exception exception) when (exception is OperationCanceledException or ObjectDisposedException or COMException)
        {
            // Window closed while signing out.
        }
        finally
        {
            _signingOut = false;
        }
    }

    private AppLockTimeout SelectedTimeout() =>
        LockTimeoutPicker.SelectedItem is LockTimeoutChoice choice
            ? choice.Value
            : AppLockTimeout.Immediately;

    private void ShowStatus(InfoBarSeverity severity, string title, string message)
    {
        StatusBar.Severity = severity;
        StatusBar.Title = title;
        StatusBar.Message = message;
        StatusBar.IsOpen = true;
    }
}

internal sealed record ThemeChoice(AppearancePreference Value, string Label);

internal sealed record LockTimeoutChoice(AppLockTimeout Value, string Label);
