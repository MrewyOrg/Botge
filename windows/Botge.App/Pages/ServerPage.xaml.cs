using System.ComponentModel;
using System.Globalization;
using System.Runtime.InteropServices;
using Microsoft.UI.Xaml;
using Microsoft.UI.Xaml.Controls;
using Microsoft.UI.Xaml.Media;

namespace Botge.Pages;

/// <summary>Server setting drafts and personal border color. Nothing is sent until Save.</summary>
public sealed partial class ServerPage : Page
{
    private readonly AppRuntime _runtime;
    private readonly ShellModel _shell;
    private readonly Action<string> _onOpenHistory;
    private ServerSettingsModel? _settings;
    private string? _loadedFor;
    private int _loadGeneration;
    private bool _subscribed;
    private bool _dialogOpen;
    private bool _syncingColor;
    private bool _populating;
    private bool _saving;

    /// <summary>Creates the server settings page.</summary>
    /// <param name="runtime">Shared clients and caches.</param>
    /// <param name="shell">The signed-in shell.</param>
    /// <param name="onOpenHistory">Opens the in-shell catalog history page for the current server.</param>
    public ServerPage(AppRuntime runtime, ShellModel shell, Action<string> onOpenHistory)
    {
        _runtime = runtime;
        _shell = shell;
        _onOpenHistory = onOpenHistory;
        InitializeComponent();
        Loaded += OnLoaded;
        Unloaded += OnUnloaded;
    }

    internal bool HasUnsavedChanges
    {
        get
        {
            if (_settings is null || _populating)
            {
                return false;
            }

            CopyDrafts();
            var borderInvalid = !string.IsNullOrWhiteSpace(Border.Text) && BorderColor.Parse(Border.Text) is null;
            return _settings.IsDirty || borderInvalid;
        }
    }

    internal void DiscardDrafts()
    {
        _settings?.Discard();
        ShowSaved();
    }

    /// <summary>Loads the saved settings for the selected server.</summary>
    /// <param name="force">Whether to reload even when this server is already loaded.</param>
    /// <returns>A task that completes when the drafts match the server.</returns>
    public async Task ReloadAsync(bool force = false)
    {
        if (_shell.GuildId is not { } guildId)
        {
            ShowNotice(InfoBarSeverity.Warning, "Sign in and choose a server.");
            return;
        }

        if (!force && _loadedFor == guildId && _settings is not null)
        {
            return;
        }

        var generation = Interlocked.Increment(ref _loadGeneration);
        var isAdmin = _shell.Guild?.IsAdministrator == true;
        AdminPanel.Visibility = isAdmin ? Visibility.Visible : Visibility.Collapsed;
        HistoryButton.Visibility = isAdmin ? Visibility.Visible : Visibility.Collapsed;

        var next = new ServerSettingsModel(_runtime.Api, guildId, isAdmin);
        LoadingRing.IsActive = true;
        UpdateActionButtons();
        try
        {
            await next.LoadAsync();
            if (generation != _loadGeneration)
            {
                return;
            }

            _settings = next;
            ShowSaved();
            NoticeBar.IsOpen = false;
            _loadedFor = guildId;
        }
        catch (ApiException exception)
        {
            if (generation == _loadGeneration)
            {
                ShowNotice(InfoBarSeverity.Error, exception.Message);
            }
        }
        finally
        {
            if (generation == _loadGeneration)
            {
                LoadingRing.IsActive = false;
                UpdateActionButtons();
            }
        }
    }

    private void OnLoaded(object sender, RoutedEventArgs args)
    {
        if (!_subscribed)
        {
            _shell.PropertyChanged += OnShellPropertyChanged;
            _subscribed = true;
        }

        _ = ReloadAsync();
    }

    private void OnUnloaded(object sender, RoutedEventArgs args)
    {
        if (_subscribed)
        {
            _shell.PropertyChanged -= OnShellPropertyChanged;
            _subscribed = false;
        }
    }

    private void OnShellPropertyChanged(object? sender, PropertyChangedEventArgs args)
    {
        if (args.PropertyName == nameof(ShellModel.GuildId))
        {
            DispatcherQueue.TryEnqueue(() => _ = ReloadAsync(force: true));
        }
    }

    private async void Save_Click(object sender, RoutedEventArgs args)
    {
        if (_settings is null || _saving || !HasUnsavedChanges)
        {
            return;
        }

        if (_settings.IsAdministrator && Roles.SelectedItems.Count > EmotePolicy.MaxRoles)
        {
            ShowNotice(
                InfoBarSeverity.Warning,
                string.Create(CultureInfo.InvariantCulture, $"Choose at most {EmotePolicy.MaxRoles} roles."));
            return;
        }

        if (!string.IsNullOrWhiteSpace(Border.Text) && BorderColor.Parse(Border.Text) is null)
        {
            ShowNotice(InfoBarSeverity.Warning, "Enter a border color like #FF00AA, or leave it blank.");
            return;
        }

        CopyDrafts();
        _saving = true;
        LoadingRing.IsActive = true;
        UpdateActionButtons();
        try
        {
            await _settings.SaveAsync();
            ShowSaved();
            ShowNotice(
                _settings.IsDirty ? InfoBarSeverity.Warning : InfoBarSeverity.Success,
                _settings.IsDirty ? "Some settings were not saved." : "Saved.");
        }
        catch (ApiException exception)
        {
            ShowNotice(InfoBarSeverity.Error, exception.Message);
        }
        finally
        {
            _saving = false;
            LoadingRing.IsActive = false;
            UpdateActionButtons();
        }
    }

    private async void Discard_Click(object sender, RoutedEventArgs args)
    {
        if (_settings is null || _dialogOpen || _saving || XamlRoot is null || !HasUnsavedChanges)
        {
            return;
        }

        _dialogOpen = true;
        try
        {
            var dialog = new ContentDialog
            {
                Title = "Discard changes?",
                Content = "The drafts go back to the last saved settings.",
                PrimaryButtonText = "Discard",
                CloseButtonText = "Keep editing",
                XamlRoot = XamlRoot,
                DefaultButton = ContentDialogButton.Close,
            };
            if (await dialog.ShowAsync() != ContentDialogResult.Primary)
            {
                return;
            }
        }
        catch (COMException)
        {
            return;
        }
        finally
        {
            _dialogOpen = false;
        }

        DiscardDrafts();
        NoticeBar.IsOpen = false;
    }

    private void History_Click(object sender, RoutedEventArgs args)
    {
        if (_shell.GuildId is not { } guildId)
        {
            ShowNotice(InfoBarSeverity.Warning, "Sign in and choose a server.");
            return;
        }

        _onOpenHistory(guildId);
    }

    private void Draft_SelectionChanged(object sender, SelectionChangedEventArgs args) =>
        UpdateActionButtons();

    private void Draft_TextChanged(object sender, TextChangedEventArgs args) =>
        UpdateActionButtons();

    private void Draft_Checked(object sender, RoutedEventArgs args) =>
        UpdateActionButtons();

    private void Border_TextChanged(object sender, TextChangedEventArgs args)
    {
        if (_syncingColor)
        {
            return;
        }

        SyncColorControls(BorderColor.Parse(Border.Text));
        UpdateActionButtons();
    }

    private void BorderPicker_ColorChanged(ColorPicker sender, ColorChangedEventArgs args)
    {
        if (_syncingColor)
        {
            return;
        }

        var color = args.NewColor;
        var hex = string.Create(CultureInfo.InvariantCulture, $"{color.R:X2}{color.G:X2}{color.B:X2}");
        _syncingColor = true;
        try
        {
            Border.Text = hex;
            BorderSwatch.Background = new SolidColorBrush(color);
        }
        finally
        {
            _syncingColor = false;
        }

        UpdateActionButtons();
    }

    private void ClearBorder_Click(object sender, RoutedEventArgs args)
    {
        _syncingColor = true;
        try
        {
            Border.Text = "";
            BorderSwatch.Background = null;
            BorderPicker.Color = Windows.UI.Color.FromArgb(255, 255, 255, 255);
        }
        finally
        {
            _syncingColor = false;
        }

        UpdateActionButtons();
    }

    private void SyncColorControls(BorderColor? borderColor)
    {
        _syncingColor = true;
        try
        {
            if (borderColor is null)
            {
                BorderSwatch.Background = null;
                BorderPicker.Color = Windows.UI.Color.FromArgb(255, 255, 255, 255);
                return;
            }

            var rgb = borderColor.Rgb;
            var uiColor = Windows.UI.Color.FromArgb(
                255,
                (byte)((rgb >> 16) & 0xFF),
                (byte)((rgb >> 8) & 0xFF),
                (byte)(rgb & 0xFF));
            BorderSwatch.Background = new SolidColorBrush(uiColor);
            BorderPicker.Color = uiColor;
        }
        finally
        {
            _syncingColor = false;
        }
    }

    private void CopyDrafts()
    {
        if (_settings is null)
        {
            return;
        }

        if (_settings.IsAdministrator)
        {
            var channel = (Channels.SelectedItem as VoiceChannel)?.Id ?? "";
            var roles = Roles.SelectedItems.OfType<GuildRole>().Select(static role => role.Id).ToArray();
            _settings.EditVoice(new VoiceSettings
            {
                ChannelId = channel.Length == 0 ? null : channel,
                Status = Status.Text,
                IsStatusEnabled = StatusEnabled.IsChecked == true,
            }.Normalized());
            _settings.EditPolicy((_settings.Policy with
            {
                SevenTvSet = Set.Text,
                AllowsEveryone = Everyone.IsChecked == true,
                AllowedRoleIds = roles,
            }).Normalized());
        }

        if (string.IsNullOrWhiteSpace(Border.Text))
        {
            _settings.EditBorder(null);
        }
        else if (BorderColor.Parse(Border.Text) is { } color)
        {
            _settings.EditBorder(color);
        }
    }

    private void ShowSaved()
    {
        if (_settings is null)
        {
            UpdateActionButtons();
            return;
        }

        _populating = true;
        try
        {
            if (_settings.IsAdministrator)
            {
                List<VoiceChannel> channels = [new(string.Empty, "Disconnected"), .. _settings.Channels];
                Channels.ItemsSource = channels;
                var selected = _settings.Voice.ChannelId ?? "";
                Channels.SelectedItem = channels.Find(channel => channel.Id == selected) ?? channels[0];
                Roles.ItemsSource = _settings.Roles;
                Roles.SelectedItems.Clear();
                foreach (var role in _settings.Roles.Where(role => _settings.Policy.AllowedRoleIds.Contains(role.Id)))
                {
                    Roles.SelectedItems.Add(role);
                }

                Status.Text = _settings.Voice.Status ?? "";
                StatusEnabled.IsChecked = _settings.Voice.IsStatusEnabled;
                Set.Text = _settings.Policy.SevenTvSet ?? "";
                Everyone.IsChecked = _settings.Policy.AllowsEveryone;
            }

            _syncingColor = true;
            try
            {
                Border.Text = _settings.Border?.Hex ?? "";
            }
            finally
            {
                _syncingColor = false;
            }

            SyncColorControls(_settings.Border);
        }
        finally
        {
            _populating = false;
        }

        UpdateActionButtons();
    }

    private void UpdateActionButtons()
    {
        var dirty = !_populating && !_saving && !LoadingRing.IsActive && HasUnsavedChanges;
        SaveButton.IsEnabled = dirty;
        DiscardButton.IsEnabled = dirty;
    }

    private void ShowNotice(InfoBarSeverity severity, string message)
    {
        NoticeBar.Severity = severity;
        NoticeBar.Message = message;
        NoticeBar.IsOpen = !string.IsNullOrWhiteSpace(message);
    }
}
