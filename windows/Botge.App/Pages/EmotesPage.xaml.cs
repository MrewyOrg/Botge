using System.Collections.ObjectModel;
using System.Net.Http;
using System.Runtime.InteropServices.WindowsRuntime;
using Microsoft.UI.Xaml;
using Microsoft.UI.Xaml.Automation;
using Microsoft.UI.Xaml.Controls;
using Microsoft.UI.Xaml.Input;
using Microsoft.UI.Xaml.Media.Imaging;
using Windows.ApplicationModel.DataTransfer;

namespace Botge.Pages;

/// <summary>The emote catalog and 7TV discovery for the selected server.</summary>
public sealed partial class EmotesPage : Page
{
    private static readonly HttpClient Images = new();

    private readonly AppRuntime _runtime;
    private readonly ShellModel _shell;
    private readonly ObservableCollection<CatalogEmote> _shown = [];
    private readonly Dictionary<Image, DispatcherTimer> _animations = [];
    private EmotesModel? _emotes;
    private CancellationTokenSource? _watch;
    private CancellationTokenSource? _search;
    private string? _contextId;
    private int _discoveryShown;
    private int _tileTicket;
    private bool _loadingPage;
    private bool _filtersReady;

    /// <summary>Creates the page.</summary>
    /// <param name="runtime">The clients.</param>
    /// <param name="shell">The signed-in shell.</param>
    public EmotesPage(AppRuntime runtime, ShellModel shell)
    {
        _runtime = runtime;
        _shell = shell;
        InitializeComponent();
        AutomationProperties.SetAcceleratorKey(Search, "Control+F");
        AutomationProperties.SetAcceleratorKey(Refresh, "Control+R");
        AutomationProperties.SetAcceleratorKey(Emotes, "Control+Shift+C");
        ToolTipService.SetToolTip(Refresh, "Refresh (Ctrl+R)");
        ToolTipService.SetToolTip(Emotes, "Copy the selected name (Ctrl+Shift+C)");
        Emotes.ItemsSource = _shown;
        Ranking.ItemsSource = new[] { "Trending", "Top" };
        Ranking.SelectedIndex = 0;
        Motion.ItemsSource = Enum.GetValues<MotionFilter>();
        Motion.SelectedItem = MotionFilter.Any;
        Overlay.ItemsSource = Enum.GetValues<OverlayFilter>();
        Overlay.SelectedItem = OverlayFilter.Any;
        _filtersReady = true;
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
        if (_emotes is null)
        {
            return;
        }

        await _emotes.LoadAsync();
        ShowAll();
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
        if (!await ConfirmAsync("Sign out of Discord?", "Sign out"))
        {
            return;
        }

        StopWatch();
        await _runtime.Session.SignOutAsync();
        _emotes = null;
        _shown.Clear();
        Guilds.ItemsSource = null;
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

        var previous = args.RemovedItems.Count > 0 ? args.RemovedItems[0] : null;
        _shell.SelectGuild(guild.Id);
        var next = new EmotesModel(_runtime.Api, _runtime.Discovery, guild.Id);
        try
        {
            await next.LoadAsync();
            _emotes = next;
            await LoadRankingAsync(reset: true);
            ShowAll();
            StartWatch(guild.Id);
        }
        catch (ApiException exception)
        {
            Status.Text = exception.Message;
            if (previous is not null)
            {
                Guilds.SelectedItem = previous;
            }
        }
    }

    private void Search_TextChanged(object sender, TextChangedEventArgs args)
    {
        if (_emotes is null)
        {
            return;
        }

        _emotes.Filter.Query = Search.Text;
        ShowAll();
        _search?.Cancel();
        var search = new CancellationTokenSource();
        _search = search;
        _ = SearchDiscoveryAsync(search.Token);
    }

    private async Task SearchDiscoveryAsync(CancellationToken cancellationToken)
    {
        try
        {
            await Task.Delay(350, cancellationToken);
            await LoadRankingAsync(reset: true, cancellationToken);
            ShowAll();
        }
        catch (OperationCanceledException)
        {
            // Another keystroke replaced this search.
        }
        catch (ApiException exception)
        {
            Status.Text = exception.Message;
        }
    }

    private async void Ranking_SelectionChanged(object sender, SelectionChangedEventArgs args)
    {
        if (!_filtersReady || _emotes is null)
        {
            return;
        }

        try
        {
            await LoadRankingAsync(reset: true);
            ShowAll();
        }
        catch (ApiException exception)
        {
            Status.Text = exception.Message;
        }
    }

    private async void Filter_SelectionChanged(object sender, RoutedEventArgs args) =>
        await ApplyFilterAsync();

    private async void Filter_SelectionChanged(object sender, SelectionChangedEventArgs args) =>
        await ApplyFilterAsync();

    private async Task ApplyFilterAsync()
    {
        if (!_filtersReady || _emotes is null)
        {
            return;
        }

        _emotes.Filter.Motion = Motion.SelectedItem is MotionFilter motion ? motion : MotionFilter.Any;
        _emotes.Filter.Overlay = Overlay.SelectedItem is OverlayFilter overlay ? overlay : OverlayFilter.Any;
        _emotes.Filter.ShowsOnlyAdded = AddedOnly.IsChecked == true;
        try
        {
            await LoadRankingAsync(reset: true);
            ShowAll();
        }
        catch (ApiException exception)
        {
            Status.Text = exception.Message;
        }
    }

    private void Emotes_Loaded(object sender, RoutedEventArgs args)
    {
        if (FindScrollViewer(Emotes) is not ScrollViewer scroll || scroll.Tag is true)
        {
            return;
        }

        scroll.Tag = true;
        scroll.ViewChanged += Scroller_ViewChanged;
    }

    private static ScrollViewer? FindScrollViewer(DependencyObject root)
    {
        var count = Microsoft.UI.Xaml.Media.VisualTreeHelper.GetChildrenCount(root);
        for (var index = 0; index < count; index++)
        {
            var child = Microsoft.UI.Xaml.Media.VisualTreeHelper.GetChild(root, index);
            if (child is ScrollViewer viewer)
            {
                return viewer;
            }

            var nested = FindScrollViewer(child);
            if (nested is not null)
            {
                return nested;
            }
        }

        return null;
    }

    private async void Scroller_ViewChanged(object sender, ScrollViewerViewChangedEventArgs args)
    {
        if (_loadingPage || _emotes is null || !_emotes.HasMoreDiscovery || args.IsIntermediate)
        {
            return;
        }

        if (sender is not ScrollViewer scroll
            || (scroll.ScrollableHeight > 0 && scroll.VerticalOffset < scroll.ScrollableHeight - 240))
        {
            return;
        }

        _loadingPage = true;
        try
        {
            await _emotes.LoadDiscoveryAsync(_emotes.Discovery, _emotes.DiscoveryPage + 1);
            AppendDiscovery();
        }
        catch (ApiException exception)
        {
            Status.Text = exception.Message;
        }
        finally
        {
            _loadingPage = false;
        }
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

            if (action == EmoteAction.Remove && !await ConfirmAsync("Remove this emote?", "Remove"))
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
        if (!await ConfirmAsync("Remove the selected emotes?", "Remove"))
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
            ShowAll();
        }
        catch (ApiException exception)
        {
            Status.Text = exception.Message;
        }
    }

    private async Task LoadRankingAsync(bool reset, CancellationToken cancellationToken = default)
    {
        if (_emotes is null)
        {
            return;
        }

        _loadingPage = true;
        try
        {
            await LoadRankingCoreAsync(reset, cancellationToken);
        }
        finally
        {
            _loadingPage = false;
        }
    }

    private async Task LoadRankingCoreAsync(bool reset, CancellationToken cancellationToken)
    {
        if (_emotes is null)
        {
            return;
        }

        var mode = Ranking.SelectedIndex == 1 ? DiscoveryMode.Top : DiscoveryMode.Trending;
        await _emotes.LoadDiscoveryAsync(mode, 1, cancellationToken);
        if (reset)
        {
            _discoveryShown = 0;
        }
    }

    private void ShowAll()
    {
        if (_emotes is null)
        {
            return;
        }

        _shown.Clear();
        foreach (var emote in _emotes.Visible)
        {
            _shown.Add(emote);
        }

        _discoveryShown = 0;
        AppendDiscovery();
    }

    private void AppendDiscovery()
    {
        if (_emotes is null)
        {
            return;
        }

        var discovery = _emotes.Trending.Where(_emotes.Filter.Matches).ToArray();
        for (var index = _discoveryShown; index < discovery.Length; index++)
        {
            _shown.Add(discovery[index]);
        }

        _discoveryShown = discovery.Length;
    }

    private void ShowSignedIn()
    {
        SignIn.Visibility = Visibility.Collapsed;
        SignOut.Visibility = Visibility.Visible;
        if (!string.IsNullOrEmpty(_shell.Error))
        {
            Status.Text = _shell.Error;
        }

        var selectedId = (Guilds.SelectedItem as SharedGuild)?.Id ?? _shell.GuildId;
        Guilds.ItemsSource = _shell.Guilds;
        var match = _shell.Guilds.FirstOrDefault(guild => guild.Id == selectedId);
        if (match is null && _shell.Guilds.Count > 0)
        {
            match = _shell.Guilds[0];
        }

        if (match is not null && !ReferenceEquals(Guilds.SelectedItem, match))
        {
            Guilds.SelectedItem = match;
        }
    }

    private void StartWatch(string guildId)
    {
        StopWatch();
        var cancellation = new CancellationTokenSource();
        _watch = cancellation;
        var watch = new CatalogWatch(_runtime.Api, new ClientWebSocketConnector());
        _ = WatchAsync(watch, guildId, cancellation.Token);
    }

    private async Task WatchAsync(CatalogWatch watch, string guildId, CancellationToken cancellationToken)
    {
        try
        {
            await watch.RunAsync(guildId, RefreshFromWatchAsync, cancellationToken);
        }
        catch (ApiException exception) when (exception.Failure == ApiFailure.SignedOut)
        {
            DispatcherQueue.TryEnqueue(() => Status.Text = "Signed out.");
        }
        catch (OperationCanceledException)
        {
            // The next server, or sign-out, replaces the watch.
        }
    }

    private async Task RefreshFromWatchAsync()
    {
        if (_emotes is null)
        {
            return;
        }

        await _emotes.LoadAsync();
        DispatcherQueue.TryEnqueue(ShowAll);
    }

    private void StopWatch()
    {
        _watch?.Cancel();
        _watch?.Dispose();
        _watch = null;
    }

    private void Emotes_ContainerContentChanging(ListViewBase sender, ContainerContentChangingEventArgs args)
    {
        if (args.ItemContainer.ContentTemplateRoot is not StackPanel panel
            || panel.Children.FirstOrDefault() is not Image image)
        {
            return;
        }

        StopAnimation(image);
        image.Source = null;
        image.Tag = null;
        if (args.InRecycleQueue || args.Item is not CatalogEmote emote)
        {
            return;
        }

        var generation = Interlocked.Increment(ref _tileTicket);
        image.Tag = generation;
        var animationsEnabled = new Windows.UI.ViewManagement.UISettings().AnimationsEnabled;
        args.RegisterUpdateCallback((_, _) => _ = ShowTileAsync(image, emote, generation, animationsEnabled));
    }

    private async Task ShowTileAsync(Image image, CatalogEmote emote, int generation, bool animationsEnabled)
    {
        var url = EmoteImages.RequestUrl(EmoteImages.LoadPath(emote.Image, emote.IsAnimated));
        if (url is null)
        {
            return;
        }

        try
        {
            var bytes = await Images.GetByteArrayAsync(url);
            if (image.Tag is not int current || current != generation)
            {
                return;
            }

            var frames = EmoteFrames.Decode(bytes, animationsEnabled);
            ShowFrame(image, frames[0]);
            if (animationsEnabled && frames.Count > 1)
            {
                Play(image, frames);
            }
        }
        catch (HttpRequestException)
        {
            // A missing picture still leaves the name.
        }
        catch (ApiException)
        {
            // A missing picture still leaves the name.
        }
    }

    private void Play(Image image, IReadOnlyList<EmoteFrame> frames)
    {
        var index = 0;
        var timer = new DispatcherTimer
        {
            Interval = TimeSpan.FromMilliseconds(Math.Max(frames[0].DurationMilliseconds, 16)),
        };
        timer.Tick += (_, _) =>
        {
            index = (index + 1) % frames.Count;
            ShowFrame(image, frames[index]);
            timer.Interval = TimeSpan.FromMilliseconds(Math.Max(frames[index].DurationMilliseconds, 16));
        };
        _animations[image] = timer;
        timer.Start();
    }

    private void StopAnimation(Image image)
    {
        if (_animations.Remove(image, out var timer))
        {
            timer.Stop();
        }
    }

    private static void ShowFrame(Image image, EmoteFrame frame)
    {
        var bitmap = new WriteableBitmap(frame.Width, frame.Height);
        using (var stream = bitmap.PixelBuffer.AsStream())
        {
            stream.Write(frame.Bgra, 0, frame.Bgra.Length);
        }

        image.Source = bitmap;
    }

    private IReadOnlyList<string> Chosen() =>
        Emotes.SelectedItems
            .OfType<CatalogEmote>()
            .Select(static emote => emote.SevenTvId)
            .OfType<string>()
            .Distinct(StringComparer.Ordinal)
            .Take(BotgeApi.MaxBatch)
            .ToArray();

    private async Task<bool> ConfirmAsync(string message, string confirm)
    {
        var dialog = new ContentDialog
        {
            Title = message,
            PrimaryButtonText = confirm,
            CloseButtonText = "Cancel",
            XamlRoot = XamlRoot,
            DefaultButton = ContentDialogButton.Close,
        };
        return await dialog.ShowAsync() == ContentDialogResult.Primary;
    }
}
