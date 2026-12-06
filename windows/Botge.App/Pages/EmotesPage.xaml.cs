using Microsoft.UI.Xaml;
using Microsoft.UI.Xaml.Automation;
using Microsoft.UI.Xaml.Controls;
using Microsoft.UI.Xaml.Input;
using Windows.ApplicationModel.DataTransfer;

namespace Botge;

/// <summary>The emote catalog and 7TV discovery for the selected server.</summary>
public sealed partial class EmotesPage : Page
{
    private readonly AppRuntime _runtime;
    private readonly ShellModel _shell;
    private EmotesModel? _emotes;
    private string? _contextId;

    /// <summary>Creates the page.</summary>
    /// <param name="runtime">The clients.</param>
    /// <param name="shell">The signed-in shell.</param>
    public EmotesPage(AppRuntime runtime, ShellModel shell)
    {
        _runtime = runtime;
        _shell = shell;
        InitializeComponent();
        AutomationProperties.SetAcceleratorKey(Search, "Control+F");
        Loaded += async (_, _) =>
        {
            if (_runtime.Session.IsSignedIn)
            {
                await _shell.LoadAsync();
                ShowSignedIn();
            }
        };
    }

    /// <summary>Puts the caret in the search box.</summary>
    public void FocusSearch() => Search.Focus(FocusState.Programmatic);

    /// <summary>Reloads the catalog.</summary>
    /// <returns>A task that completes when the catalog is stored.</returns>
    public async Task ReloadAsync()
    {
        if (_emotes is not null)
        {
            await _emotes.LoadAsync();
            Show();
        }
    }

    /// <summary>Copies the selected emote's name.</summary>
    public void CopySelectedName()
    {
        if (Emotes.SelectedItem is not CatalogEmote emote)
        {
            return;
        }

        var data = new DataPackage();
        data.SetText(emote.Name);
        Clipboard.SetContent(data);
    }

    private async void SignIn_Click(object sender, RoutedEventArgs args)
    {
        try
        {
            await LoginCoordinator.SignInAsync(
                _runtime.Session,
                _runtime.Configuration.DiscordApplicationId,
                _runtime.Configuration.RedirectPort,
                _runtime.Browser);
            await _shell.LoadAsync();
            ShowSignedIn();
        }
        catch (LoginException exception)
        {
            Status.Text = exception.Message;
        }
    }

    private async void SignOut_Click(object sender, RoutedEventArgs args)
    {
        await _runtime.Session.SignOutAsync();
        _emotes = null;
        Guilds.ItemsSource = null;
        Emotes.ItemsSource = null;
        SignIn.Visibility = Visibility.Visible;
        SignOut.Visibility = Visibility.Collapsed;
        Status.Text = "Signed out.";
    }

    private async void Guilds_SelectionChanged(object sender, SelectionChangedEventArgs args)
    {
        if (Guilds.SelectedItem is not SharedGuild guild)
        {
            return;
        }

        _shell.SelectGuild(guild.Id);
        _emotes = new EmotesModel(_runtime.Api, _runtime.Discovery, guild.Id);
        try
        {
            await _emotes.LoadAsync();
            await _emotes.LoadTrendingAsync(1);
            Show();
        }
        catch (ApiException exception)
        {
            Status.Text = exception.Message;
        }
    }

    private void Search_TextChanged(object sender, TextChangedEventArgs args)
    {
        if (_emotes is null)
        {
            return;
        }

        _emotes.Filter.Query = Search.Text;
        Show();
    }

    private void Emotes_RightTapped(object sender, RightTappedRoutedEventArgs args)
    {
        if ((args.OriginalSource as FrameworkElement)?.DataContext is not CatalogEmote emote || emote.SevenTvId is null)
        {
            return;
        }

        _contextId = emote.SevenTvId;
        var menu = new MenuFlyout();
        menu.Items.Add(Item("Add", EmoteAction.Add));
        menu.Items.Add(Item("Remove", EmoteAction.Remove));
        menu.ShowAt(Emotes, args.GetPosition(Emotes));
    }

    private MenuFlyoutItem Item(string label, EmoteAction action)
    {
        var item = new MenuFlyoutItem { Text = label };
        item.Click += async (_, _) =>
        {
            if (_emotes is null || _contextId is null)
            {
                return;
            }

            if (action == EmoteAction.Remove && !await ConfirmAsync("Remove this emote?"))
            {
                return;
            }

            await ApplyIds(action, [_contextId]);
        };
        return item;
    }

    private async void Add_Click(object sender, RoutedEventArgs args) =>
        await ApplyIds(EmoteAction.Add, Chosen());

    private async void Remove_Click(object sender, RoutedEventArgs args)
    {
        if (!await ConfirmAsync("Remove the selected emotes?"))
        {
            return;
        }

        await ApplyIds(EmoteAction.Remove, Chosen());
    }

    private async void Refresh_Click(object sender, RoutedEventArgs args) => await ReloadAsync();

    private async Task ApplyIds(EmoteAction action, IReadOnlyList<string> emoteIds)
    {
        if (_emotes is null || emoteIds.Count == 0)
        {
            return;
        }

        try
        {
            await _emotes.ApplyAsync(action, emoteIds);
            Status.Text = _emotes.Status ?? "";
            Show();
        }
        catch (ApiException exception)
        {
            Status.Text = exception.Message;
        }
    }

    private void Show()
    {
        if (_emotes is null)
        {
            return;
        }

        Emotes.ItemsSource = _emotes.Visible.Concat(_emotes.Trending.Where(_emotes.Filter.Matches)).ToArray();
    }

    private void ShowSignedIn()
    {
        SignIn.Visibility = Visibility.Collapsed;
        SignOut.Visibility = Visibility.Visible;
        Guilds.ItemsSource = _shell.Guilds;
        if (Guilds.SelectedItem is null && _shell.Guilds.Count > 0)
        {
            Guilds.SelectedItem = _shell.Guilds[0];
        }
    }

    private IReadOnlyList<string> Chosen() =>
        Emotes.SelectedItems
            .OfType<CatalogEmote>()
            .Select(static emote => emote.SevenTvId)
            .OfType<string>()
            .Distinct(StringComparer.Ordinal)
            .Take(BotgeApi.MaxBatch)
            .ToArray();

    private async Task<bool> ConfirmAsync(string message)
    {
        var dialog = new ContentDialog
        {
            Title = message,
            PrimaryButtonText = "Remove",
            CloseButtonText = "Cancel",
            XamlRoot = XamlRoot,
            DefaultButton = ContentDialogButton.Close,
        };
        return await dialog.ShowAsync() == ContentDialogResult.Primary;
    }
}
