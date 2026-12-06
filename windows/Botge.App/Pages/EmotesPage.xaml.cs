using System.Collections.ObjectModel;
using System.ComponentModel;
using System.Globalization;
using System.Runtime.InteropServices;
using Microsoft.UI.Xaml;
using Microsoft.UI.Xaml.Automation;
using Microsoft.UI.Xaml.Controls;
using Microsoft.UI.Xaml.Input;
using Windows.UI.ViewManagement;

namespace Botge.Pages;

/// <summary>The emote catalog, 7TV discovery, preview dialog, and compose builder for the selected server.</summary>
public sealed partial class EmotesPage : Page, IDisposable
{
    private static readonly string[] Rankings = ["Trending", "Top"];

    private readonly AppRuntime _runtime;
    private readonly ShellModel _shell;
    private readonly UISettings _uiSettings = new();
    private readonly ObservableCollection<CatalogEmote> _shown = [];
    private readonly Dictionary<Image, DispatcherTimer> _animations = [];
    private readonly Composition _composition = new();
    private EmotesModel? _emotes;
    private CancellationTokenSource? _watch;
    private CancellationTokenSource? _search;
    private string? _loadedGuildId;
    private int _discoveryShown;
    private int _tileTicket;
    private int _guildGeneration;
    private bool _loadingPage;
    private bool _filtersReady;
    private bool _subscribed;
    private bool _dialogOpen;

    /// <summary>Creates the emote catalog page.</summary>
    /// <param name="runtime">Shared clients and caches.</param>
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
        Ranking.ItemsSource = Rankings;
        Ranking.SelectedIndex = 0;
        Motion.ItemsSource = Enum.GetValues<MotionFilter>();
        Motion.SelectedItem = MotionFilter.Any;
        Overlay.ItemsSource = Enum.GetValues<OverlayFilter>();
        Overlay.SelectedItem = OverlayFilter.Any;
        _filtersReady = true;
        Loaded += OnLoaded;
        Unloaded += OnUnloaded;
    }

    /// <summary>Disposes active watch and search tokens and stops frame animations.</summary>
    public void Dispose()
    {
        _watch?.Cancel();
        _watch?.Dispose();
        _watch = null;
        _search?.Cancel();
        _search?.Dispose();
        _search = null;
        StopAnimations();
    }

    internal void ShowError(string message) => ShowStatus(InfoBarSeverity.Error, message);

    /// <summary>Puts keyboard focus in the search box.</summary>
    public void FocusSearch() => Search.Focus(FocusState.Programmatic);

    /// <summary>Reloads the server catalog.</summary>
    /// <returns>A task that completes when the catalog is updated.</returns>
    public async Task ReloadAsync()
    {
        if (_emotes is null)
        {
            return;
        }

        LoadingRing.IsActive = true;
        try
        {
            await _emotes.LoadAsync();
            ShowAll();
        }
        catch (ApiException exception)
        {
            ShowStatus(InfoBarSeverity.Error, exception.Message);
        }
        finally
        {
            LoadingRing.IsActive = false;
        }
    }

    /// <summary>Copies the selected emote's name.</summary>
    public void CopySelectedName()
    {
        if (Emotes.SelectedItem is not CatalogEmote emote)
        {
            return;
        }

        AppHost.CopyText(emote.Name);
        ShowStatus(InfoBarSeverity.Informational, $"Copied {emote.Name}.");
    }

    private void OnLoaded(object sender, RoutedEventArgs args)
    {
        if (!_subscribed)
        {
            _shell.PropertyChanged += OnShellPropertyChanged;
            _subscribed = true;
        }

        if (_loadedGuildId != _shell.GuildId)
        {
            _ = LoadGuildAsync(_shell.GuildId);
        }
    }

    private void OnUnloaded(object sender, RoutedEventArgs args)
    {
        if (_subscribed)
        {
            _shell.PropertyChanged -= OnShellPropertyChanged;
            _subscribed = false;
        }

        StopAnimations();
    }

    private void OnShellPropertyChanged(object? sender, PropertyChangedEventArgs args)
    {
        if (args.PropertyName == nameof(ShellModel.GuildId))
        {
            DispatcherQueue.TryEnqueue(() => _ = LoadGuildAsync(_shell.GuildId));
        }
    }

    private async Task LoadGuildAsync(string? guildId)
    {
        var generation = Interlocked.Increment(ref _guildGeneration);
        StopWatch();
        CancelSearch();
        _composition.Clear();
        RefreshComposeBar();

        if (string.IsNullOrEmpty(guildId))
        {
            _loadedGuildId = null;
            _emotes = null;
            _shown.Clear();
            UpdateEmptyState();
            UpdateMutationButtons();
            return;
        }

        _loadedGuildId = guildId;
        var next = new EmotesModel(_runtime.Api, _runtime.Discovery, guildId, _runtime.Snapshots);
        ApplyCurrentFilters(next.Filter);
        if (next.LoadCached())
        {
            _emotes = next;
            ShowAll();
        }

        LoadingRing.IsActive = true;
        try
        {
            await next.LoadAsync();
            if (generation != _guildGeneration)
            {
                return;
            }

            _emotes = next;
            await LoadRankingAsync(reset: true);
            if (generation != _guildGeneration)
            {
                return;
            }

            StatusBar.IsOpen = false;
            ShowAll();
            StartWatch(guildId);
        }
        catch (ApiException exception)
        {
            if (generation == _guildGeneration)
            {
                ShowStatus(InfoBarSeverity.Error, exception.Message);
            }
        }
        finally
        {
            if (generation == _guildGeneration)
            {
                LoadingRing.IsActive = false;
            }
        }
    }

    private void Search_TextChanged(object sender, TextChangedEventArgs args) =>
        OnFilterTextChanged();

    private void Tags_TextChanged(object sender, TextChangedEventArgs args) =>
        OnFilterTextChanged();

    private void OnFilterTextChanged()
    {
        if (_emotes is null)
        {
            return;
        }

        ApplyCurrentFilters(_emotes.Filter);
        ShowAll();
        CancelSearch();
        _search = new CancellationTokenSource();
        _ = SearchDiscoveryAsync(_search.Token);
    }

    private void CancelSearch()
    {
        _search?.Cancel();
        _search?.Dispose();
        _search = null;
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
            ShowStatus(InfoBarSeverity.Error, exception.Message);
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
            ShowStatus(InfoBarSeverity.Error, exception.Message);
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

        ApplyCurrentFilters(_emotes.Filter);
        try
        {
            if (!_emotes.Filter.ShowsOnlyAdded)
            {
                await LoadRankingAsync(reset: true);
            }

            ShowAll();
        }
        catch (ApiException exception)
        {
            ShowStatus(InfoBarSeverity.Error, exception.Message);
        }
    }

    private void ApplyCurrentFilters(EmoteFilter filter)
    {
        filter.Query = Search.Text;
        filter.Tags = Tags.Text;
        filter.Motion = Motion.SelectedItem is MotionFilter motion ? motion : MotionFilter.Any;
        filter.Overlay = Overlay.SelectedItem is OverlayFilter overlay ? overlay : OverlayFilter.Any;
        filter.ShowsOnlyAdded = AddedOnly.IsChecked == true;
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

    private async void Scroller_ViewChanged(object? sender, ScrollViewerViewChangedEventArgs args)
    {
        if (_loadingPage || _emotes is null || _emotes.Filter.ShowsOnlyAdded || !_emotes.HasMoreDiscovery || args.IsIntermediate)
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
            ShowStatus(InfoBarSeverity.Error, exception.Message);
        }
        finally
        {
            _loadingPage = false;
        }
    }

    private void Emotes_ItemClick(object sender, ItemClickEventArgs args)
    {
        if (args.ClickedItem is CatalogEmote emote)
        {
            _ = ShowPreviewAsync(emote);
        }
    }

    private void Emotes_RightTapped(object sender, RightTappedRoutedEventArgs args)
    {
        if ((args.OriginalSource as FrameworkElement)?.DataContext is not CatalogEmote emote)
        {
            return;
        }

        var menu = new MenuFlyout();
        var previewItem = new MenuFlyoutItem { Text = "Preview" };
        previewItem.Click += (_, _) => _ = ShowPreviewAsync(emote);
        menu.Items.Add(previewItem);

        var copyNameItem = new MenuFlyoutItem { Text = "Copy name" };
        copyNameItem.Click += (_, _) =>
        {
            AppHost.CopyText(emote.Name);
            ShowStatus(InfoBarSeverity.Informational, $"Copied {emote.Name}.");
        };
        menu.Items.Add(copyNameItem);

        if (EmoteLink.Url(emote) is { } link)
        {
            var copyLinkItem = new MenuFlyoutItem { Text = "Copy link" };
            copyLinkItem.Click += (_, _) =>
            {
                AppHost.CopyText(link.AbsoluteUri);
                ShowStatus(InfoBarSeverity.Informational, $"Copied link for {emote.Name}.");
            };
            menu.Items.Add(copyLinkItem);
        }

        if (emote.ComposeToken is { } token && Composition.IsComposeToken(token))
        {
            var composeItem = new MenuFlyoutItem { Text = "Add to compose" };
            composeItem.Click += (_, _) => AddToComposition(emote);
            menu.Items.Add(composeItem);
        }

        if (_emotes?.Catalog?.CanManageEmotes == true && emote.SevenTvId is { } sevenTvId)
        {
            menu.Items.Add(new MenuFlyoutSeparator());
            menu.Items.Add(ActionMenuItem("Add to server", EmoteAction.Add, sevenTvId));
            menu.Items.Add(ActionMenuItem("Remove from server", EmoteAction.Remove, sevenTvId));
        }

        menu.ShowAt(Emotes, args.GetPosition(Emotes));
    }

    private MenuFlyoutItem ActionMenuItem(string label, EmoteAction action, string sevenTvId)
    {
        var item = new MenuFlyoutItem { Text = label };
        item.Click += async (_, _) =>
        {
            if (action == EmoteAction.Remove && !await ConfirmAsync("Remove this emote?", "Remove"))
            {
                return;
            }

            await ApplyIds(action, [sevenTvId]);
        };
        return item;
    }

    private async Task ShowPreviewAsync(CatalogEmote emote)
    {
        if (_dialogOpen)
        {
            return;
        }

        _dialogOpen = true;
        var previewImage = new Image
        {
            Width = 144,
            Height = 144,
            Stretch = Microsoft.UI.Xaml.Media.Stretch.Uniform,
            HorizontalAlignment = HorizontalAlignment.Center,
        };
        try
        {
            List<string> badges =
            [
                emote.Source == EmoteSource.SevenTv ? "7TV" : emote.Source.ToString(),
                emote.IsAnimated ? "Animated" : "Static",
            ];
            if (emote.IsOverlay)
            {
                badges.Add("Overlaying");
            }

            if (emote.IsAdded)
            {
                badges.Add("Added to server");
            }

            var actions = new StackPanel { Orientation = Orientation.Horizontal, Spacing = 8 };
            var copyName = new Button { Content = "Copy name" };
            copyName.Click += (_, _) =>
            {
                AppHost.CopyText(emote.Name);
                ShowStatus(InfoBarSeverity.Informational, $"Copied {emote.Name}.");
            };
            actions.Children.Add(copyName);

            if (EmoteLink.Url(emote) is { } link)
            {
                var copyLink = new Button { Content = "Copy link" };
                copyLink.Click += (_, _) =>
                {
                    AppHost.CopyText(link.AbsoluteUri);
                    ShowStatus(InfoBarSeverity.Informational, $"Copied link for {emote.Name}.");
                };
                actions.Children.Add(copyLink);
            }

            if (emote.ComposeToken is { } token && Composition.IsComposeToken(token))
            {
                var composeButton = new Button { Content = "Add to compose" };
                composeButton.Click += (_, _) => AddToComposition(emote);
                actions.Children.Add(composeButton);
            }

            var body = new StackPanel { Spacing = 10, MinWidth = 320 };
            body.Children.Add(previewImage);
            body.Children.Add(new TextBlock
            {
                Text = string.Join(" · ", badges),
                HorizontalAlignment = HorizontalAlignment.Center,
            });
            if (emote.Tags.Count > 0)
            {
                body.Children.Add(new TextBlock
                {
                    Text = "Tags: " + string.Join(", ", emote.Tags),
                    TextWrapping = TextWrapping.WrapWholeWords,
                });
            }

            body.Children.Add(actions);

            var animationsEnabled = _uiSettings.AnimationsEnabled;
            var frames = await LoadFramesAsync(emote, preferPreview: true, animationsEnabled);
            if (frames is { Count: > 0 })
            {
                AppHost.WriteFrame(previewImage, frames[0]);
                if (animationsEnabled && frames.Count > 1)
                {
                    Play(previewImage, frames);
                }
            }

            var canManage = _emotes?.Catalog?.CanManageEmotes == true && emote.SevenTvId is not null;
            var dialog = new ContentDialog
            {
                Title = emote.Name,
                Content = body,
                PrimaryButtonText = canManage ? (emote.IsAdded ? "Remove" : "Add") : "",
                CloseButtonText = "Close",
                XamlRoot = XamlRoot,
                DefaultButton = ContentDialogButton.Close,
            };
            if (await dialog.ShowAsync() == ContentDialogResult.Primary && emote.SevenTvId is { } sevenTvId)
            {
                var action = emote.IsAdded ? EmoteAction.Remove : EmoteAction.Add;
                if (action == EmoteAction.Add || await ConfirmAsync("Remove this emote?", "Remove"))
                {
                    await ApplyIds(action, [sevenTvId]);
                }
            }
        }
        catch (COMException)
        {
            // Ignore dialog host failures when the window closes.
        }
        finally
        {
            StopAnimation(previewImage);
            _dialogOpen = false;
        }
    }

    private void AddToComposition(CatalogEmote emote)
    {
        if (!_composition.Add(emote))
        {
            ShowStatus(
                InfoBarSeverity.Warning,
                string.Create(CultureInfo.InvariantCulture, $"Composition supports at most {Composition.MaxLayers} layers."));
            return;
        }

        RefreshComposeBar();
    }

    private void RemoveLayer_Click(object sender, RoutedEventArgs args)
    {
        if ((sender as FrameworkElement)?.Tag is int index && _composition.RemoveAt(index))
        {
            RefreshComposeBar();
        }
    }

    private void CopyCompose_Click(object sender, RoutedEventArgs args)
    {
        var text = _composition.CommandText;
        if (string.IsNullOrEmpty(text))
        {
            return;
        }

        AppHost.CopyText(text);
        ShowStatus(InfoBarSeverity.Informational, "Copied /emote-compose command.");
    }

    private void ClearCompose_Click(object sender, RoutedEventArgs args)
    {
        _composition.Clear();
        RefreshComposeBar();
    }

    private void RefreshComposeBar()
    {
        var layers = _composition.Layers;
        ComposeBar.Visibility = layers.Count > 0 ? Visibility.Visible : Visibility.Collapsed;
        ComposeCount.Text = string.Create(CultureInfo.InvariantCulture, $"{layers.Count} / {Composition.MaxLayers}");
        ComposeLayers.ItemsSource = layers
            .Select(static (layer, index) => new ComposeLayerItem(index, $"{layer.Name} ×"))
            .ToArray();
    }

    private async void Add_Click(object sender, RoutedEventArgs args) =>
        await ApplyIds(EmoteAction.Add, Chosen());

    private async void Remove_Click(object sender, RoutedEventArgs args)
    {
        var ids = Chosen();
        if (ids.Count == 0)
        {
            return;
        }

        if (!await ConfirmAsync("Remove the selected emotes?", "Remove"))
        {
            return;
        }

        await ApplyIds(EmoteAction.Remove, ids);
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
            if (!string.IsNullOrEmpty(_emotes.Status))
            {
                ShowStatus(InfoBarSeverity.Informational, _emotes.Status);
            }

            ShowAll();
        }
        catch (ApiException exception)
        {
            ShowStatus(InfoBarSeverity.Error, exception.Message);
        }
    }

    private async Task LoadRankingAsync(bool reset, CancellationToken cancellationToken = default)
    {
        if (_emotes is null || _emotes.Filter.ShowsOnlyAdded)
        {
            return;
        }

        _loadingPage = true;
        try
        {
            var mode = Ranking.SelectedIndex == 1 ? DiscoveryMode.Top : DiscoveryMode.Trending;
            await _emotes.LoadDiscoveryAsync(mode, 1, cancellationToken);
            if (reset)
            {
                _discoveryShown = 0;
            }
        }
        finally
        {
            _loadingPage = false;
        }
    }

    private void ShowAll()
    {
        if (_emotes is null)
        {
            return;
        }

        UpdateMutationButtons();
        _shown.Clear();
        foreach (var emote in _emotes.Visible)
        {
            _shown.Add(emote);
        }

        _discoveryShown = 0;
        AppendDiscovery();
        UpdateEmptyState();
    }

    private void AppendDiscovery()
    {
        if (_emotes is null || _emotes.Filter.ShowsOnlyAdded)
        {
            return;
        }

        var existing = new HashSet<string>(
            _shown.Select(static emote => emote.SevenTvId).OfType<string>(),
            StringComparer.Ordinal);
        var discovery = _emotes.Trending.Where(_emotes.Filter.Matches).ToArray();
        for (var index = _discoveryShown; index < discovery.Length; index++)
        {
            var item = discovery[index];
            if (item.SevenTvId is not null && existing.Contains(item.SevenTvId))
            {
                continue;
            }

            _shown.Add(item);
        }

        _discoveryShown = discovery.Length;
        UpdateEmptyState();
    }

    private void UpdateEmptyState() =>
        EmptyState.Visibility = _shown.Count == 0 ? Visibility.Visible : Visibility.Collapsed;

    private void UpdateMutationButtons()
    {
        var canManage = _emotes?.Catalog?.CanManageEmotes == true;
        AddButton.IsEnabled = canManage;
        RemoveButton.IsEnabled = canManage;
    }

    private void StartWatch(string guildId)
    {
        StopWatch();
        _watch = new CancellationTokenSource();
        var watch = new CatalogWatch(_runtime.Api, new ClientWebSocketConnector());
        _ = WatchAsync(watch, guildId, _watch.Token);
    }

    private async Task WatchAsync(CatalogWatch watch, string guildId, CancellationToken cancellationToken)
    {
        try
        {
            await watch.RunAsync(guildId, () => RefreshFromWatchAsync(cancellationToken), cancellationToken);
        }
        catch (ApiException exception) when (exception.Failure == ApiFailure.SignedOut)
        {
            DispatcherQueue.TryEnqueue(() => ShowStatus(InfoBarSeverity.Warning, "Signed out."));
        }
        catch (OperationCanceledException)
        {
            // The next server, or sign-out, replaces the watch.
        }
    }

    private async Task RefreshFromWatchAsync(CancellationToken cancellationToken)
    {
        if (_emotes is null || cancellationToken.IsCancellationRequested)
        {
            return;
        }

        try
        {
            await _emotes.LoadAsync(cancellationToken);
            DispatcherQueue.TryEnqueue(ShowAll);
        }
        catch (ApiException exception)
        {
            DispatcherQueue.TryEnqueue(() => ShowStatus(InfoBarSeverity.Error, exception.Message));
        }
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
        var animationsEnabled = _uiSettings.AnimationsEnabled;
        args.RegisterUpdateCallback((_, _) => _ = ShowTileAsync(image, emote, generation, animationsEnabled));
    }

    private async Task ShowTileAsync(Image image, CatalogEmote emote, int generation, bool animationsEnabled)
    {
        var frames = await LoadFramesAsync(emote, preferPreview: false, animationsEnabled);
        if (frames is null || frames.Count == 0 || image.Tag is not int after || after != generation)
        {
            return;
        }

        AppHost.WriteFrame(image, frames[0]);
        if (animationsEnabled && frames.Count > 1)
        {
            Play(image, frames);
        }
    }

    private async Task<IReadOnlyList<EmoteFrame>?> LoadFramesAsync(
        CatalogEmote emote,
        bool preferPreview,
        bool animationsEnabled)
    {
        var sourcePath = preferPreview && emote.Preview is not null ? emote.Preview : emote.Image;
        var url = EmoteImages.RequestUrl(EmoteImages.LoadPath(sourcePath, emote.IsAnimated));
        if (url is null)
        {
            return null;
        }

        var cacheKey = string.Create(CultureInfo.InvariantCulture, $"{url}|{(animationsEnabled ? 1 : 0)}");
        if (_runtime.ImageCache.TryGet(cacheKey, out var cached))
        {
            return cached;
        }

        try
        {
            var bytes = await _runtime.Http.GetByteArrayAsync(url);
            var frames = await Task.Run(() => EmoteFrames.Decode(bytes, animationsEnabled));
            _runtime.ImageCache.Set(cacheKey, frames);
            return frames;
        }
        catch (HttpRequestException)
        {
            return null;
        }
        catch (ApiException)
        {
            return null;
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
            AppHost.WriteFrame(image, frames[index]);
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

    private void StopAnimations()
    {
        foreach (var timer in _animations.Values)
        {
            timer.Stop();
        }

        _animations.Clear();
    }

    private IReadOnlyList<string> Chosen() =>
        Emotes.SelectedItems
            .OfType<CatalogEmote>()
            .Select(static emote => emote.SevenTvId)
            .OfType<string>()
            .Distinct(StringComparer.Ordinal)
            .Take(BotgeApi.MaxBatch)
            .ToArray();

    private void ShowStatus(InfoBarSeverity severity, string message)
    {
        StatusBar.Severity = severity;
        StatusBar.Message = message;
        StatusBar.IsOpen = !string.IsNullOrWhiteSpace(message);
    }

    private async Task<bool> ConfirmAsync(string message, string confirm)
    {
        if (_dialogOpen)
        {
            return false;
        }

        _dialogOpen = true;
        try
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
        catch (COMException)
        {
            return false;
        }
        finally
        {
            _dialogOpen = false;
        }
    }

    private sealed record ComposeLayerItem(int Index, string Label);
}
