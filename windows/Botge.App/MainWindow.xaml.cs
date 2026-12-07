using System.Runtime.InteropServices;
using Microsoft.UI.Xaml;
using Microsoft.UI.Xaml.Automation;
using Microsoft.UI.Xaml.Controls;
using Microsoft.UI.Xaml.Input;
using Microsoft.UI.Xaml.Media;
using Microsoft.UI.Xaml.Media.Imaging;
using Windows.System;

namespace Botge;

/// <summary>The main window: custom title bar, auth gate, server switcher, navigation, and App Lock.</summary>
public sealed partial class MainWindow : Window, IDisposable
{
    private readonly AppRuntime _runtime;
    private readonly ShellModel _shell;
    private EmotesPage? _emotes;
    private GuessPage? _guess;
    private ServerPage? _server;
    private SettingsPage? _settings;
    private HistoryPage? _history;
    private LoginPage? _login;
    private DateTimeOffset? _backgrounded;
    private bool _sawLaunch;
    private bool _verifying;
    private bool _locked;
    private bool _showingSettings;
    private bool _updatingGuilds;
    private bool _dialogOpen;
    private bool _disposed;

    /// <summary>Creates the shell window.</summary>
    /// <param name="configuration">The deployment this build talks to.</param>
    public MainWindow(AppConfiguration configuration)
    {
        _runtime = new AppRuntime(configuration);
        _shell = new ShellModel(_runtime.Api, _runtime.Snapshots);
        InitializeComponent();
        ExtendsContentIntoTitleBar = true;
        SetTitleBar(AppTitleBar);
        AppHost.ApplyWindowIcon(this);
        RootGrid.RequestedTheme = AppHost.ToElementTheme(AppPreferences.Appearance);
        AppWindow.Resize(new Windows.Graphics.SizeInt32(1140, 780));

        SetAccelerator(0, "Control+1");
        SetAccelerator(1, "Control+2");
        SetAccelerator(2, "Control+3");
        AddAccelerator(VirtualKey.Number1, ShowEmotes);
        AddAccelerator(VirtualKey.Number2, ShowGuess);
        AddAccelerator(VirtualKey.Number3, ShowServer);
        AddAccelerator(VirtualKey.F, FocusSearch, VirtualKeyModifiers.Control);
        AddAccelerator(VirtualKey.R, RefreshSection, VirtualKeyModifiers.Control);
        AddAccelerator(VirtualKey.C, CopyEmoteName, VirtualKeyModifiers.Control | VirtualKeyModifiers.Shift);

        var settingsAccelerator = new KeyboardAccelerator
        {
            Key = (VirtualKey)0xBC,
            Modifiers = VirtualKeyModifiers.Control,
        };
        settingsAccelerator.Invoked += (_, args) =>
        {
            args.Handled = true;
            if (!_locked && _runtime.Session.IsSignedIn)
            {
                ShowSettings();
            }
        };
        RootGrid.KeyboardAccelerators.Add(settingsAccelerator);
        if (Navigation.SettingsItem is DependencyObject settingsItem)
        {
            AutomationProperties.SetAcceleratorKey(settingsItem, "Control+,");
        }

        Activated += Window_Activated;
        Closed += Window_Closed;

        if (_runtime.Session.IsSignedIn)
        {
            ShowSignedInShell();
            _ = EnterSignedInAsync();
        }
        else
        {
            ShowLoginView();
        }
    }

    /// <summary>Disposes owned pages and runtime clients.</summary>
    public void Dispose()
    {
        if (_disposed)
        {
            return;
        }

        _disposed = true;
        _login?.Dispose();
        _emotes?.Dispose();
        _guess?.Dispose();
        GuessNotifier.Shutdown();
        _runtime.Dispose();
    }

    internal async Task<WindowsHelloResult> VerifyWithHelloAsync(string prompt, string failureMessage)
    {
        _verifying = true;
        try
        {
            return await WindowsHello.VerifyAsync(this, prompt, failureMessage);
        }
        finally
        {
            _backgrounded = null;
            _verifying = false;
        }
    }

    private void ShowLoginView()
    {
        Navigation.Visibility = Visibility.Collapsed;
        LoginFrame.Visibility = Visibility.Visible;
        _login ??= new LoginPage(_runtime, OnSignedIn);
        LoginFrame.Content = _login;
    }

    private void ShowSignedInShell()
    {
        LoginFrame.Visibility = Visibility.Collapsed;
        Navigation.Visibility = Visibility.Visible;
        Navigation.SelectedItem = Navigation.MenuItems[0];
    }

    private void OnSignedIn()
    {
        _login?.Dispose();
        _login = null;
        LoginFrame.Content = null;
        ShowSignedInShell();
        _ = EnterSignedInAsync();
    }

    private async Task EnterSignedInAsync()
    {
        var preferred = AppPreferences.SelectedGuildId;
        if (_shell.LoadCached(preferred))
        {
            SyncGuildPicker();
        }

        ShowEmotes();
        await _shell.LoadAsync();
        if (preferred is not null && _shell.Guilds.Any(guild => guild.Id == preferred))
        {
            _shell.SelectGuild(preferred);
        }

        SyncGuildPicker();
        if (!string.IsNullOrEmpty(_shell.Error))
        {
            _emotes?.ShowError(_shell.Error);
        }
    }

    private void SyncGuildPicker()
    {
        _updatingGuilds = true;
        try
        {
            var options = _shell.Guilds
                .Select(static guild => new GuildOption(
                    guild,
                    guild.Name,
                    guild.SafeIconUrl is { } icon ? new BitmapImage(icon) : null))
                .ToArray();
            GuildPicker.ItemsSource = options;
            GuildPicker.SelectedItem = Array.Find(options, option => option.Guild.Id == _shell.GuildId)
                ?? (options.Length > 0 ? options[0] : null);
        }
        finally
        {
            _updatingGuilds = false;
        }
    }

    private async void GuildPicker_SelectionChanged(object sender, SelectionChangedEventArgs args)
    {
        if (_updatingGuilds || GuildPicker.SelectedItem is not GuildOption next)
        {
            return;
        }

        if (next.Guild.Id == _shell.GuildId)
        {
            return;
        }

        if (_server?.HasUnsavedChanges == true)
        {
            var discard = await ConfirmAsync(
                "Discard unsaved server settings?",
                "Switching servers drops the changes you have not saved yet.",
                "Discard",
                "Keep editing");
            if (!discard)
            {
                if (args.RemovedItems.FirstOrDefault() is GuildOption previous)
                {
                    _updatingGuilds = true;
                    try
                    {
                        GuildPicker.SelectedItem = previous;
                    }
                    finally
                    {
                        _updatingGuilds = false;
                    }
                }

                return;
            }

            _server.DiscardDrafts();
        }

        if (SectionFrame.Content is HistoryPage)
        {
            ShowServer();
        }

        _shell.SelectGuild(next.Guild.Id);
        AppPreferences.SaveSelectedGuild(next.Guild.Id);
    }

    private void Window_Closed(object sender, WindowEventArgs args) => Dispose();

    private void Window_Activated(object sender, WindowActivatedEventArgs args)
    {
        _emotes?.SetWindowActive(args.WindowActivationState != WindowActivationState.Deactivated);
        if (_verifying)
        {
            return;
        }

        if (args.WindowActivationState == WindowActivationState.Deactivated)
        {
            if (!_locked)
            {
                _backgrounded ??= DateTimeOffset.UtcNow;
            }

            return;
        }

        if (!_sawLaunch)
        {
            _sawLaunch = true;
            if (AppPreferences.IsAppLockEnabled)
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
            AppPreferences.IsAppLockEnabled,
            AppPreferences.AppLockTimeout,
            _backgrounded,
            DateTimeOffset.UtcNow);
        _backgrounded = null;
        if (ask)
        {
            ShowLock();
        }
    }

    private void ShowLock()
    {
        _locked = true;
        Navigation.IsEnabled = false;
        LoginFrame.IsEnabled = false;
        LockCover.Visibility = Visibility.Visible;
    }

    private async void Unlock_Click(object sender, RoutedEventArgs args)
    {
        var result = await VerifyWithHelloAsync("Unlock Botge", "Windows Hello did not unlock Botge.");
        if (result.Verified)
        {
            _locked = false;
            Navigation.IsEnabled = true;
            LoginFrame.IsEnabled = true;
            LockCover.Visibility = Visibility.Collapsed;
            LockNotice.Text = "";
            return;
        }

        LockNotice.Text = result.Message ?? "Windows Hello did not unlock Botge.";
    }

    private void Navigation_SelectionChanged(NavigationView sender, NavigationViewSelectionChangedEventArgs args)
    {
        if (args.IsSettingsSelected)
        {
            ShowSettings();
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
            default:
                ShowEmotes();
                break;
        }
    }

    private void Navigation_BackRequested(NavigationView sender, NavigationViewBackRequestedEventArgs args) =>
        ShowServer();

    private void ShowEmotes()
    {
        _showingSettings = false;
        _history = null;
        _shell.Section = AppSection.Emotes;
        _emotes ??= new EmotesPage(_runtime, _shell);
        SectionFrame.Content = _emotes;
        Navigation.IsBackEnabled = false;
        Select(Navigation.MenuItems[0]);
    }

    private void ShowGuess()
    {
        _showingSettings = false;
        _history = null;
        _shell.Section = AppSection.Guess;
        _guess ??= new GuessPage(_runtime, _shell);
        SectionFrame.Content = _guess;
        Navigation.IsBackEnabled = false;
        Select(Navigation.MenuItems[1]);
    }

    private void ShowServer()
    {
        _showingSettings = false;
        _history = null;
        _shell.Section = AppSection.Server;
        _server ??= new ServerPage(_runtime, _shell, OpenHistory);
        SectionFrame.Content = _server;
        Navigation.IsBackEnabled = false;
        Select(Navigation.MenuItems[2]);
    }

    private void OpenHistory(string guildId)
    {
        _showingSettings = false;
        _history = new HistoryPage(_runtime.Api, guildId, _shell.Guild?.Name ?? "");
        SectionFrame.Content = _history;
        Navigation.IsBackEnabled = true;
    }

    private void ShowSettings()
    {
        _showingSettings = true;
        _history = null;
        _settings ??= new SettingsPage(VerifyWithHelloAsync, ApplyAppearance, SignOutAsync, ClearCache);
        SectionFrame.Content = _settings;
        Navigation.IsBackEnabled = false;
        if (Navigation.SettingsItem is not null && !ReferenceEquals(Navigation.SelectedItem, Navigation.SettingsItem))
        {
            Navigation.SelectedItem = Navigation.SettingsItem;
        }
    }

    private void ApplyAppearance(AppearancePreference appearance) =>
        RootGrid.RequestedTheme = AppHost.ToElementTheme(appearance);

    private void ClearCache()
    {
        _runtime.Snapshots.Clear();
        _runtime.ImageCache.Clear();
    }

    private async Task SignOutAsync()
    {
        _emotes?.Dispose();
        _guess?.Dispose();
        GuessNotifier.Shutdown();
        _emotes = null;
        _guess = null;
        _server = null;
        _history = null;
        _settings = null;
        SectionFrame.Content = null;

        await _runtime.Session.SignOutAsync();
        ClearCache();
        _shell.Clear();
        SyncGuildPicker();
        ShowLoginView();
    }

    private void FocusSearch()
    {
        ShowEmotes();
        _emotes?.FocusSearch();
    }

    private void RefreshSection()
    {
        if (_showingSettings)
        {
            return;
        }

        if (_history is not null)
        {
            _ = _history.ReloadAsync();
            return;
        }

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
            if (!_locked && _runtime.Session.IsSignedIn)
            {
                action();
            }
        };
        RootGrid.KeyboardAccelerators.Add(accelerator);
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

    private async Task<bool> ConfirmAsync(string title, string message, string confirm, string cancel)
    {
        if (_dialogOpen || RootGrid.XamlRoot is null)
        {
            return false;
        }

        _dialogOpen = true;
        try
        {
            var dialog = new ContentDialog
            {
                Title = title,
                Content = message,
                PrimaryButtonText = confirm,
                CloseButtonText = cancel,
                XamlRoot = RootGrid.XamlRoot,
                DefaultButton = ContentDialogButton.Close,
            };
            return await dialog.ShowAsync() == ContentDialogResult.Primary;
        }
        catch (COMException)
        {
            return false;
        }
        finally
        {
            _dialogOpen = false;
        }
    }

    private sealed record GuildOption(SharedGuild Guild, string Name, ImageSource? IconImage);
}
