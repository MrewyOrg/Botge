using Microsoft.UI.Xaml;
using Microsoft.UI.Xaml.Automation;
using Microsoft.UI.Xaml.Controls;
using Microsoft.UI.Xaml.Input;
using Windows.System;

namespace Botge;

/// <summary>The signed-in shell: sidebar, shortcuts, and the current section.</summary>
public sealed partial class MainWindow : Window
{
    private readonly AppRuntime _runtime;
    private readonly ShellModel _shell;
    private EmotesPage? _emotes;
    private GuessPage? _guess;
    private ServerPage? _server;

    /// <summary>Creates the shell.</summary>
    /// <param name="runtime">The clients for this process.</param>
    public MainWindow(AppRuntime runtime)
    {
        _runtime = runtime;
        _shell = new ShellModel(runtime.Api);
        InitializeComponent();
        AppWindow.Resize(new Windows.Graphics.SizeInt32(1100, 760));
        Navigation.SelectedItem = Navigation.MenuItems[0];
        SetAccelerator(0, "Control+1");
        SetAccelerator(1, "Control+2");
        SetAccelerator(2, "Control+3");
        AddAccelerator(VirtualKey.Number1, ShowEmotes);
        AddAccelerator(VirtualKey.Number2, ShowGuess);
        AddAccelerator(VirtualKey.Number3, ShowServer);
        AddAccelerator(VirtualKey.F, FocusSearch, VirtualKeyModifiers.Control);
        AddAccelerator(VirtualKey.R, RefreshSection, VirtualKeyModifiers.Control);
        AddAccelerator(VirtualKey.C, CopyEmoteName, VirtualKeyModifiers.Control | VirtualKeyModifiers.Shift);
        var settings = new KeyboardAccelerator { Key = VirtualKey.OemComma, Modifiers = VirtualKeyModifiers.Control };
        settings.Invoked += (_, args) =>
        {
            args.Handled = true;
            OpenSettings();
        };
        Content.KeyboardAccelerators.Add(settings);
        if (Navigation.SettingsItem is DependencyObject settingsItem)
        {
            AutomationProperties.SetAcceleratorKey(settingsItem, "Control+,");
            ToolTipService.SetToolTip(settingsItem, "Settings (Ctrl+,)");
        }

        Activated += Window_Activated;
    }

    private DateTimeOffset? _backgrounded;
    private bool _sawLaunch;

    private void Window_Activated(object sender, WindowActivatedEventArgs args)
    {
        if (args.WindowActivationState == WindowActivationState.Deactivated)
        {
            _backgrounded ??= DateTimeOffset.UtcNow;
            return;
        }

        if (!_sawLaunch)
        {
            _sawLaunch = true;
            if (AppLockPreferences.IsEnabled)
            {
                ShowLock();
            }

            return;
        }

        if (_backgrounded is null)
        {
            return;
        }

        var ask = AppLockPolicy.RequiresUnlock(
            AppLockPreferences.IsEnabled,
            AppLockPreferences.Timeout,
            _backgrounded,
            DateTimeOffset.UtcNow);
        _backgrounded = null;
        if (ask)
        {
            ShowLock();
        }
    }

    private void ShowLock() => LockCover.Visibility = Visibility.Visible;

    private async void Unlock_Click(object sender, RoutedEventArgs args)
    {
        try
        {
            var result = await Windows.Security.Credentials.UI.UserConsentVerifier.RequestVerificationAsync(
                "Unlock Botge");
            if (result == Windows.Security.Credentials.UI.UserConsentVerificationResult.Verified)
            {
                LockCover.Visibility = Visibility.Collapsed;
                LockNotice.Text = "";
                return;
            }

            LockNotice.Text = "Windows Hello did not unlock Botge.";
        }
        catch (Exception exception) when (exception is UnauthorizedAccessException or InvalidOperationException)
        {
            LockNotice.Text = "Windows Hello is not available on this PC.";
        }
    }

    private void Navigation_SelectionChanged(NavigationView sender, NavigationViewSelectionChangedEventArgs args)
    {
        if (args.IsSettingsSelected)
        {
            OpenSettings();
            return;
        }

        switch ((args.SelectedItem as NavigationViewItem)?.Tag as string)
        {
            case "Guess":
                ShowGuess();
                break;
            case "Server":
                ShowServer();
                break;
            case "About":
                Content.Content = new AboutPage();
                break;
            default:
                ShowEmotes();
                break;
        }
    }

    private void ShowEmotes()
    {
        _shell.Section = AppSection.Emotes;
        _emotes ??= new EmotesPage(_runtime, _shell);
        Content.Content = _emotes;
        Select(Navigation.MenuItems[0]);
    }

    private void ShowGuess()
    {
        _shell.Section = AppSection.Guess;
        _guess ??= new GuessPage(_runtime, _shell);
        Content.Content = _guess;
        Select(Navigation.MenuItems[1]);
    }

    private void ShowServer()
    {
        _shell.Section = AppSection.Server;
        _server ??= new ServerPage(_runtime, _shell);
        Content.Content = _server;
        Select(Navigation.MenuItems[2]);
    }

    private void OpenSettings()
    {
        var window = new SettingsWindow(new ServerPage(_runtime, _shell));
        window.Activate();
    }

    private void FocusSearch()
    {
        ShowEmotes();
        _emotes?.FocusSearch();
    }

    private void RefreshSection()
    {
        if (_shell.Section == AppSection.Guess)
        {
            return;
        }

        if (_shell.Section == AppSection.Server)
        {
            _ = _server?.ReloadAsync(force: true);
            return;
        }

        _ = _emotes?.ReloadAsync();
    }

    private void CopyEmoteName() => _emotes?.CopySelectedName();

    private void AddAccelerator(VirtualKey key, Action action, VirtualKeyModifiers modifiers = VirtualKeyModifiers.Control)
    {
        var accelerator = new KeyboardAccelerator { Key = key, Modifiers = modifiers };
        accelerator.Invoked += (_, args) =>
        {
            args.Handled = true;
            action();
        };
        Content.KeyboardAccelerators.Add(accelerator);
    }

    private void Select(object item)
    {
        if (!ReferenceEquals(Navigation.SelectedItem, item))
        {
            Navigation.SelectedItem = item;
        }
    }

    private void SetAccelerator(int index, string key)
    {
        if (Navigation.MenuItems[index] is DependencyObject item)
        {
            AutomationProperties.SetAcceleratorKey(item, key);
        }
    }
}
