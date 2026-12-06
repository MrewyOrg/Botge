using Microsoft.UI.Xaml;
using Microsoft.UI.Xaml.Controls;

namespace Botge.Pages;

/// <summary>Server setting drafts. Nothing is sent until Save.</summary>
public sealed partial class ServerPage : Page
{
    private readonly AppRuntime _runtime;
    private readonly ShellModel _shell;
    private ServerSettingsModel? _settings;
    private string? _loadedFor;

    /// <summary>Creates the page.</summary>
    /// <param name="runtime">The clients.</param>
    /// <param name="shell">The signed-in shell.</param>
    public ServerPage(AppRuntime runtime, ShellModel shell)
    {
        _runtime = runtime;
        _shell = shell;
        InitializeComponent();
        _shell.PropertyChanged += (_, args) =>
        {
            if (args.PropertyName == nameof(ShellModel.GuildId))
            {
                _ = ReloadAsync();
            }
        };
        Loaded += async (_, _) => await ReloadAsync();
    }

    /// <summary>Loads the saved settings for the selected server.</summary>
    /// <returns>A task that completes when the drafts match the server.</returns>
    public async Task ReloadAsync(bool force = false)
    {
        if (_shell.GuildId is not { } guildId)
        {
            Notice.Text = "Sign in and choose a server.";
            return;
        }

        if (!force && _loadedFor == guildId && _settings is not null)
        {
            return;
        }

        _settings = new ServerSettingsModel(_runtime.Api, guildId);
        try
        {
            await _settings.LoadAsync();
            ShowSaved();
            Notice.Text = "";
            _loadedFor = guildId;
        }
        catch (ApiException exception)
        {
            Notice.Text = exception.Message;
        }
    }

    private async void Save_Click(object sender, RoutedEventArgs args)
    {
        if (_settings is null)
        {
            return;
        }

        if (Roles.SelectedItems.Count > EmotePolicy.MaxRoles)
        {
            Notice.Text = $"Choose at most {EmotePolicy.MaxRoles} roles.";
            return;
        }

        if (!string.IsNullOrWhiteSpace(Border.Text) && BorderColor.Parse(Border.Text) is null)
        {
            Notice.Text = "Enter a border color like #FF00AA, or leave it blank.";
            return;
        }

        CopyDrafts();
        try
        {
            await _settings.SaveAsync();
            ShowSaved();
            Notice.Text = _settings.IsDirty ? "Some settings were not saved." : "Saved.";
        }
        catch (ApiException exception)
        {
            Notice.Text = exception.Message;
        }
    }

    private async void Discard_Click(object sender, RoutedEventArgs args)
    {
        if (_settings is null)
        {
            return;
        }

        CopyDrafts();
        var borderInvalid = !string.IsNullOrWhiteSpace(Border.Text) && BorderColor.Parse(Border.Text) is null;
        if (!_settings.IsDirty && !borderInvalid)
        {
            return;
        }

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

        _settings.Discard();
        ShowSaved();
    }

    private void History_Click(object sender, RoutedEventArgs args)
    {
        if (_shell.GuildId is not { } guildId)
        {
            Notice.Text = "Sign in and choose a server.";
            return;
        }

        var window = new HistoryWindow(_runtime.Api, guildId);
        window.Activate();
    }

    private void CopyDrafts()
    {
        if (_settings is null)
        {
            return;
        }

        var channel = (Channels.SelectedItem as VoiceChannel)?.Id ?? "";
        var roles = Roles.SelectedItems.OfType<GuildRole>().Select(static role => role.Id).ToArray();
        _settings.EditVoice(new VoiceSettings
        {
            ChannelId = channel.Length == 0 ? null : channel,
            Status = Status.Text,
            IsStatusEnabled = StatusEnabled.IsChecked == true,
        });
        _settings.EditPolicy(_settings.Policy with
        {
            SevenTvSet = Set.Text,
            AllowsEveryone = Everyone.IsChecked == true,
            AllowedRoleIds = roles,
        });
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
            return;
        }

        var channels = new List<VoiceChannel> { new(string.Empty, "Disconnected") };
        channels.AddRange(_settings.Channels);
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
        Border.Text = _settings.Border?.Hex ?? "";
    }
}
