using System.Collections.ObjectModel;
using System.ComponentModel;
using System.Globalization;
using Microsoft.UI.Dispatching;
using Microsoft.UI.Xaml;
using Microsoft.UI.Xaml.Automation;
using Microsoft.UI.Xaml.Controls;
using Microsoft.UI.Xaml.Input;
using Microsoft.UI.Xaml.Media;
using Windows.UI.ViewManagement;

namespace Botge.Pages;

/// <summary>The emote catalog, 7TV discovery, preview pop-up, and compose builder for the selected server.</summary>
public sealed partial class EmotesPage : Page, IDisposable
{
    private const int MaxAutoFillBurst = 16;

    private readonly AppRuntime _runtime;
    private readonly ShellModel _shell;
    private readonly UISettings _uiSettings = new();
    private readonly EmoteAnimator _animator;
    private readonly ObservableCollection<CatalogEmote> _shown = [];
    private readonly List<Image> _composeImages = [];
    private readonly Composition _composition = new();
    private EmotesModel? _emotes;
    private CatalogEmote? _previewEmote;
    private ScrollViewer? _emotesScroller;
    private CancellationTokenSource? _watch;
    private CancellationTokenSource? _search;
    private CancellationTokenSource? _previewCts;
    private CancellationTokenSource? _discoveryCts;
    private CancellationTokenSource? _tileCts;
    private string? _loadedGuildId;
    private EmoteListSource _source = EmoteListSource.Server;
    private int _tileTicket;
    private int _composeTicket;
    private int _guildGeneration;
    private int _sourceGeneration;
    private int _activeDiscoveryRequestId;
    private int _activeLoads;
    private int _autoFillBurst;
    private bool _loadingPage;
    private readonly bool _filtersReady;
    private bool _subscribed;
    private bool _disposed;

    /// <summary>Creates the emote catalog page.</summary>
    /// <param name="runtime">Shared clients and caches.</param>
    /// <param name="shell">The signed-in shell.</param>
    public EmotesPage(AppRuntime runtime, ShellModel shell)
    {
        _runtime = runtime;
        _shell = shell;
        _animator = new EmoteAnimator(_uiSettings);
        InitializeComponent();
        AutomationProperties.SetAcceleratorKey(Search, "Control+F");
        AutomationProperties.SetAcceleratorKey(Refresh, "Control+R");
        Emotes.ItemsSource = _shown;
        Motion.ItemsSource = Enum.GetValues<MotionFilter>();
        Motion.SelectedItem = MotionFilter.Any;
        Overlay.ItemsSource = Enum.GetValues<OverlayFilter>();
        Overlay.SelectedItem = OverlayFilter.Any;
        _filtersReady = true;
        Loaded += OnLoaded;
        Unloaded += OnUnloaded;
    }

    /// <summary>Disposes active watch, search, discovery, tile, and preview tokens and stops frame animations.</summary>
    public void Dispose()
    {
        if (_disposed)
        {
            return;
        }

        _disposed = true;
        _watch?.Cancel();
        _watch?.Dispose();
        _watch = null;
        _search?.Cancel();
        _search?.Dispose();
        _search = null;
        CancelDiscovery();
        _tileCts?.Cancel();
        _tileCts?.Dispose();
        _tileCts = null;
        CancelPreviewLoad();
        if (_emotesScroller is not null)
        {
            _emotesScroller.ViewChanged -= Scroller_ViewChanged;
            _emotesScroller = null;
        }

        _animator.Clear();
        _composeImages.Clear();
    }

    internal void ShowError(string message) => ShowStatus(InfoBarSeverity.Error, message);

    internal void SetWindowActive(bool active) => _animator.SetActive(active);

    /// <summary>Puts keyboard focus in the search box.</summary>
    public void FocusSearch() => Search.Focus(FocusState.Programmatic);

    /// <summary>Reloads the server catalog and, when viewing 7TV, the active discovery page.</summary>
    /// <returns>A task that completes when the catalog is updated.</returns>
    public async Task ReloadAsync()
    {
        if (_emotes is null)
        {
            return;
        }

        CancelDiscovery();
        _autoFillBurst = 0;
        _emotes.ClearDiscoveryCache();
        BeginLoading();
        try
        {
            await _emotes.LoadAsync();
            if (IsDiscoverySource)
            {
                await LoadRankingAsync(forceRefresh: true);
            }

            ShowAll();
        }
        catch (OperationCanceledException)
        {
            // A newer reload or source change replaced this request.
        }
        catch (ApiException exception)
        {
            ShowStatus(InfoBarSeverity.Error, exception.Message);
        }
        finally
        {
            EndLoading();
        }
    }

    /// <summary>Copies the active preview or selected emote's name.</summary>
    public void CopySelectedName()
    {
        var target = _previewEmote ?? Emotes.SelectedItem as CatalogEmote;
        if (target is null)
        {
            return;
        }

        AppHost.CopyText(target.Name);
        ShowStatus(InfoBarSeverity.Informational, $"Copied {target.Name}.");
    }

    private bool IsDiscoverySource => _source is EmoteListSource.Trending or EmoteListSource.Top;

    private void OnLoaded(object sender, RoutedEventArgs args)
    {
        _animator.SetLoaded(true);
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

        ClosePreview();
        _animator.SetLoaded(false);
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
        CancelDiscovery();
        _autoFillBurst = 0;
        ResetTileLoads();
        ClosePreview();
        ExitSelectionMode();
        _composition.Clear();
        RefreshComposeBar();

        if (string.IsNullOrEmpty(guildId))
        {
            _loadedGuildId = null;
            _emotes = null;
            _shown.Clear();
            UpdateEmptyState();
            UpdateDiscoveryFooter();
            UpdateSelectionUi();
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

        BeginLoading();
        try
        {
            await next.LoadAsync();
            if (generation != _guildGeneration)
            {
                return;
            }

            _emotes = next;
            if (IsDiscoverySource)
            {
                await LoadRankingAsync();
                if (generation != _guildGeneration)
                {
                    return;
                }
            }

            StatusBar.IsOpen = false;
            ShowAll();
            StartWatch(guildId);
        }
        catch (OperationCanceledException)
        {
            // A newer guild switch or reload superseded this load.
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
            EndLoading();
        }
    }

    private async void SourceBar_SelectionChanged(SelectorBar sender, SelectorBarSelectionChangedEventArgs args)
    {
        if (!_filtersReady)
        {
            return;
        }

        var nextSource = (sender.SelectedItem?.Tag as string) switch
        {
            "Added" => EmoteListSource.Added,
            "Trending" => EmoteListSource.Trending,
            "Top" => EmoteListSource.Top,
            _ => EmoteListSource.Server,
        };
        if (nextSource == _source)
        {
            return;
        }

        _source = nextSource;
        var sourceGeneration = Interlocked.Increment(ref _sourceGeneration);
        CancelSearch();
        CancelDiscovery();
        _autoFillBurst = 0;
        ExitSelectionMode();
        if (_emotes is null)
        {
            UpdateDiscoveryFooter();
            return;
        }

        ApplyCurrentFilters(_emotes.Filter);
        if (!IsDiscoverySource)
        {
            ShowAll();
            return;
        }

        if (_emotes.TryApplyCachedDiscovery(ActiveDiscoveryMode))
        {
            ShowAll();
        }
        else
        {
            ResetTileLoads();
            _shown.Clear();
            EmptyState.Visibility = Visibility.Collapsed;
            UpdateDiscoveryFooter();
        }

        BeginLoading();
        try
        {
            await LoadRankingAsync();
            if (sourceGeneration != _sourceGeneration)
            {
                return;
            }

            ShowAll();
        }
        catch (OperationCanceledException)
        {
            // Switching tabs again cancelled this request.
        }
        catch (ApiException exception)
        {
            if (sourceGeneration == _sourceGeneration)
            {
                ShowStatus(InfoBarSeverity.Error, exception.Message);
            }
        }
        finally
        {
            EndLoading();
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
        if (!IsDiscoverySource)
        {
            return;
        }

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
        var sourceGeneration = _sourceGeneration;
        try
        {
            await Task.Delay(350, cancellationToken);
        }
        catch (OperationCanceledException)
        {
            return;
        }

        BeginLoading();
        try
        {
            await LoadRankingAsync(cancellationToken: cancellationToken);
            if (sourceGeneration == _sourceGeneration)
            {
                ShowAll();
            }
        }
        catch (OperationCanceledException)
        {
            // Another keystroke replaced this search.
        }
        catch (ApiException exception)
        {
            if (sourceGeneration == _sourceGeneration)
            {
                ShowStatus(InfoBarSeverity.Error, exception.Message);
            }
        }
        finally
        {
            EndLoading();
        }
    }

    private async void Motion_SelectionChanged(object sender, SelectionChangedEventArgs args)
    {
        if (!_filtersReady || _emotes is null)
        {
            return;
        }

        var next = Motion.SelectedItem is MotionFilter motion ? motion : MotionFilter.Any;
        if (next == _emotes.Filter.Motion)
        {
            return;
        }

        await ApplyFilterAsync();
    }

    private async void Overlay_SelectionChanged(object sender, SelectionChangedEventArgs args)
    {
        if (!_filtersReady || _emotes is null)
        {
            return;
        }

        var next = Overlay.SelectedItem is OverlayFilter overlay ? overlay : OverlayFilter.Any;
        if (next == _emotes.Filter.Overlay)
        {
            return;
        }

        await ApplyFilterAsync();
    }

    private async Task ApplyFilterAsync()
    {
        if (!_filtersReady || _emotes is null)
        {
            return;
        }

        ApplyCurrentFilters(_emotes.Filter);
        if (!IsDiscoverySource)
        {
            ShowAll();
            return;
        }

        CancelDiscovery();
        var sourceGeneration = _sourceGeneration;
        BeginLoading();
        try
        {
            await LoadRankingAsync();
            if (sourceGeneration == _sourceGeneration)
            {
                ShowAll();
            }
        }
        catch (OperationCanceledException)
        {
            // Another filter or tab change superseded this request.
        }
        catch (ApiException exception)
        {
            if (sourceGeneration == _sourceGeneration)
            {
                ShowStatus(InfoBarSeverity.Error, exception.Message);
            }
        }
        finally
        {
            EndLoading();
        }
    }

    private void ApplyCurrentFilters(EmoteFilter filter)
    {
        filter.Query = Search.Text;
        filter.Tags = Tags.Text;
        filter.Motion = Motion.SelectedItem is MotionFilter motion ? motion : MotionFilter.Any;
        filter.Overlay = Overlay.SelectedItem is OverlayFilter overlay ? overlay : OverlayFilter.Any;
        filter.ShowsOnlyAdded = _source == EmoteListSource.Added;
        _autoFillBurst = 0;
    }

    private void Emotes_Loaded(object sender, RoutedEventArgs args)
    {
        _ = EnsureScrollerHooked();
        if (IsDiscoverySource)
        {
            ScheduleEnsureDiscoveryFilled(_sourceGeneration);
        }
    }

    private void Emotes_SizeChanged(object sender, SizeChangedEventArgs args)
    {
        if (IsDiscoverySource)
        {
            _autoFillBurst = 0;
            ScheduleEnsureDiscoveryFilled(_sourceGeneration);
        }
    }

    private ScrollViewer? EnsureScrollerHooked()
    {
        if (_emotesScroller is not null)
        {
            return _emotesScroller;
        }

        if (FindScrollViewer(Emotes) is not ScrollViewer scroll)
        {
            return null;
        }

        _emotesScroller = scroll;
        if (scroll.Tag is not true)
        {
            scroll.Tag = true;
            scroll.ViewChanged += Scroller_ViewChanged;
        }

        return scroll;
    }

    private static ScrollViewer? FindScrollViewer(DependencyObject root)
    {
        var count = VisualTreeHelper.GetChildrenCount(root);
        for (var index = 0; index < count; index++)
        {
            var child = VisualTreeHelper.GetChild(root, index);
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
        if (_loadingPage || _emotes is null || !IsDiscoverySource || !_emotes.HasMoreDiscovery)
        {
            return;
        }

        if (sender is not ScrollViewer scroll)
        {
            return;
        }

        if (scroll.ScrollableHeight > 40)
        {
            _autoFillBurst = 0;
        }

        if (scroll.ScrollableHeight > 40 && scroll.VerticalOffset < scroll.ScrollableHeight - 320)
        {
            return;
        }

        await LoadNextDiscoveryPageAsync();
    }

    private void ScheduleEnsureDiscoveryFilled(int sourceGeneration)
    {
        _ = DispatcherQueue.TryEnqueue(DispatcherQueuePriority.Low, async () =>
        {
            if (_disposed
                || sourceGeneration != _sourceGeneration
                || !IsLoaded
                || !IsDiscoverySource
                || _loadingPage
                || _emotes is null)
            {
                return;
            }

            Emotes.UpdateLayout();
            var scroll = EnsureScrollerHooked();
            if (scroll is null || !_emotes.HasMoreDiscovery || _autoFillBurst >= MaxAutoFillBurst)
            {
                return;
            }

            var needsMore = scroll.ScrollableHeight <= 40 || scroll.VerticalOffset >= scroll.ScrollableHeight - 320;
            if (!needsMore)
            {
                _autoFillBurst = 0;
                return;
            }

            _autoFillBurst++;
            await LoadNextDiscoveryPageAsync();
        });
    }

    private void SelectToggle_Changed(object sender, RoutedEventArgs args)
    {
        var selecting = SelectToggle.IsChecked == true;
        ClearSelection();
        Emotes.SelectionMode = selecting ? ListViewSelectionMode.Multiple : ListViewSelectionMode.None;
        Emotes.IsItemClickEnabled = !selecting;
        UpdateSelectionUi();
    }

    private void CancelSelection_Click(object sender, RoutedEventArgs args) => ExitSelectionMode();

    private void ExitSelectionMode()
    {
        if (SelectToggle.IsChecked == true)
        {
            SelectToggle.IsChecked = false;
        }
        else
        {
            ClearSelection();
            Emotes.SelectionMode = ListViewSelectionMode.None;
            Emotes.IsItemClickEnabled = true;
            UpdateSelectionUi();
        }
    }

    private void ClearSelection()
    {
        if (Emotes.SelectionMode != ListViewSelectionMode.None && Emotes.SelectedItems.Count > 0)
        {
            Emotes.SelectedItems.Clear();
        }
    }

    private void Emotes_SelectionChanged(object sender, SelectionChangedEventArgs args) =>
        UpdateSelectionUi();

    private void Emotes_ItemClick(object sender, ItemClickEventArgs args)
    {
        if (args.ClickedItem is CatalogEmote emote)
        {
            _ = ShowPreviewAsync(emote);
        }
    }

    private void Emotes_ContextRequested(UIElement sender, ContextRequestedEventArgs args)
    {
        if (FindEmoteFromOrigin(args.OriginalSource as DependencyObject) is not { } emote)
        {
            return;
        }

        args.Handled = true;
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
            menu.Items.Add(emote.IsAdded
                ? ActionMenuItem("Remove from server", EmoteAction.Remove, sevenTvId)
                : ActionMenuItem("Add to server", EmoteAction.Add, sevenTvId));
        }

        if (args.TryGetPosition(Emotes, out var position))
        {
            menu.ShowAt(Emotes, position);
        }
        else
        {
            menu.ShowAt(Emotes);
        }
    }

    private static CatalogEmote? FindEmoteFromOrigin(DependencyObject? origin)
    {
        var current = origin;
        while (current is not null)
        {
            if (current is FrameworkElement element && element.DataContext is CatalogEmote emote)
            {
                return emote;
            }

            current = VisualTreeHelper.GetParent(current);
        }

        return null;
    }

    private MenuFlyoutItem ActionMenuItem(string label, EmoteAction action, string sevenTvId)
    {
        var item = new MenuFlyoutItem { Text = label };
        item.Click += async (_, _) =>
        {
            if (action == EmoteAction.Remove
                && !await AppHost.ConfirmAsync(XamlRoot, "Remove this emote?", null, "Remove"))
            {
                return;
            }

            await ApplyIds(action, [sevenTvId]);
        };
        return item;
    }

    private async Task ShowPreviewAsync(CatalogEmote emote)
    {
        CancelPreviewLoad();
        _previewEmote = emote;
        _previewCts = new CancellationTokenSource();
        var token = _previewCts.Token;

        PreviewTitle.Text = emote.Name;
        PreviewImage.Source = null;
        _animator.Stop(PreviewImage);
        PreviewLoadingRing.IsActive = true;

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

        PreviewBadges.Text = string.Join(" · ", badges);
        if (emote.Tags.Count > 0)
        {
            PreviewTags.Text = "Tags: " + string.Join(", ", emote.Tags);
            PreviewTags.Visibility = Visibility.Visible;
        }
        else
        {
            PreviewTags.Text = "";
            PreviewTags.Visibility = Visibility.Collapsed;
        }

        PreviewCopyLinkButton.Visibility = EmoteLink.Url(emote) is not null ? Visibility.Visible : Visibility.Collapsed;
        PreviewComposeButton.Visibility = emote.ComposeToken is { } composeToken && Composition.IsComposeToken(composeToken)
            ? Visibility.Visible
            : Visibility.Collapsed;

        var canManage = _emotes?.Catalog?.CanManageEmotes == true && emote.SevenTvId is not null;
        PreviewManageButton.Visibility = canManage ? Visibility.Visible : Visibility.Collapsed;
        if (canManage)
        {
            PreviewManageButton.Content = emote.IsAdded ? "Remove from server" : "Add to server";
        }

        PreviewOverlay.Visibility = Visibility.Visible;

        var animationsEnabled = _uiSettings.AnimationsEnabled;
        if (EmoteUrl(emote, preferPreview: false) is { } tileUrl
            && _runtime.FrameLoader.TryGetCached(tileUrl, animationsEnabled) is { Count: > 0 } tileFrames)
        {
            AppHost.WriteFrame(PreviewImage, tileFrames[0]);
        }

        try
        {
            var frames = await LoadFramesAsync(emote, preferPreview: true, animationsEnabled, cancellationToken: token);
            if (token.IsCancellationRequested || !ReferenceEquals(_previewEmote, emote))
            {
                return;
            }

            if (frames is { Count: > 0 })
            {
                AppHost.WriteFrame(PreviewImage, frames[0]);
                if (animationsEnabled && frames.Count > 1)
                {
                    _animator.Start(PreviewImage, frames);
                }
            }
        }
        catch (OperationCanceledException)
        {
            // Preview was closed or replaced before finishing.
        }
        finally
        {
            if (ReferenceEquals(_previewEmote, emote))
            {
                PreviewLoadingRing.IsActive = false;
            }
        }
    }

    private void ClosePreview()
    {
        CancelPreviewLoad();
        _previewEmote = null;
        PreviewLoadingRing.IsActive = false;
        _animator.Stop(PreviewImage);
        PreviewImage.Source = null;
        PreviewOverlay.Visibility = Visibility.Collapsed;
        if (SelectToggle.IsChecked != true)
        {
            ClearSelection();
        }
    }

    private void CancelPreviewLoad()
    {
        _previewCts?.Cancel();
        _previewCts?.Dispose();
        _previewCts = null;
    }

    private void PreviewBackdrop_PointerPressed(object sender, PointerRoutedEventArgs args) => ClosePreview();

    private void ClosePreview_Click(object sender, RoutedEventArgs args) => ClosePreview();

    private void PreviewEscape_Invoked(KeyboardAccelerator sender, KeyboardAcceleratorInvokedEventArgs args)
    {
        if (PreviewOverlay.Visibility == Visibility.Visible)
        {
            args.Handled = true;
            ClosePreview();
        }
    }

    private void PreviewCopyName_Click(object sender, RoutedEventArgs args)
    {
        if (_previewEmote is not { } emote)
        {
            return;
        }

        AppHost.CopyText(emote.Name);
        ShowStatus(InfoBarSeverity.Informational, $"Copied {emote.Name}.");
    }

    private void PreviewCopyLink_Click(object sender, RoutedEventArgs args)
    {
        if (_previewEmote is not { } emote || EmoteLink.Url(emote) is not { } link)
        {
            return;
        }

        AppHost.CopyText(link.AbsoluteUri);
        ShowStatus(InfoBarSeverity.Informational, $"Copied link for {emote.Name}.");
    }

    private void PreviewCompose_Click(object sender, RoutedEventArgs args)
    {
        if (_previewEmote is { } emote)
        {
            AddToComposition(emote);
        }
    }

    private async void PreviewManage_Click(object sender, RoutedEventArgs args)
    {
        if (_previewEmote is not { SevenTvId: { } sevenTvId } emote)
        {
            return;
        }

        var action = emote.IsAdded ? EmoteAction.Remove : EmoteAction.Add;
        ClosePreview();
        if (action == EmoteAction.Remove
            && !await AppHost.ConfirmAsync(XamlRoot, "Remove this emote?", null, "Remove"))
        {
            return;
        }

        await ApplyIds(action, [sevenTvId]);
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
        _ = RefreshComposePreviewAsync(_composition.Columns);
    }

    private async Task RefreshComposePreviewAsync(IReadOnlyList<IReadOnlyList<CatalogEmote>> columns)
    {
        var ticket = Interlocked.Increment(ref _composeTicket);
        foreach (var image in _composeImages)
        {
            _animator.Stop(image);
        }

        _composeImages.Clear();
        ComposePreviewPanel.Children.Clear();
        if (columns.Count == 0)
        {
            return;
        }

        var animationsEnabled = _uiSettings.AnimationsEnabled;
        List<(Image Image, CatalogEmote Emote)> slots = [with(_composition.Layers.Count)];
        foreach (var column in columns)
        {
            var stack = new Grid
            {
                Height = 48,
                MinWidth = 48,
            };
            foreach (var layer in column)
            {
                var image = new Image
                {
                    Height = 48,
                    MaxWidth = 96,
                    Stretch = Stretch.Uniform,
                    HorizontalAlignment = HorizontalAlignment.Center,
                    VerticalAlignment = VerticalAlignment.Center,
                };
                _composeImages.Add(image);
                stack.Children.Add(image);
                slots.Add((image, layer));
            }

            ComposePreviewPanel.Children.Add(stack);
        }

        foreach (var (image, layer) in slots)
        {
            try
            {
                var frames = await LoadFramesAsync(layer, preferPreview: false, animationsEnabled);
                if (ticket != _composeTicket || frames is null || frames.Count == 0)
                {
                    continue;
                }

                AppHost.WriteFrame(image, frames[0]);
                if (animationsEnabled && frames.Count > 1)
                {
                    _animator.Start(image, frames);
                }
            }
            catch (Exception exception) when (exception is OperationCanceledException or ObjectDisposedException)
            {
                return;
            }
        }
    }

    private async void Add_Click(object sender, RoutedEventArgs args) =>
        await ApplyIds(EmoteAction.Add, Chosen(isAdded: false));

    private async void Remove_Click(object sender, RoutedEventArgs args)
    {
        var ids = Chosen(isAdded: true);
        if (ids.Length == 0)
        {
            return;
        }

        if (!await AppHost.ConfirmAsync(XamlRoot, "Remove the selected emotes?", null, "Remove"))
        {
            return;
        }

        await ApplyIds(EmoteAction.Remove, ids);
    }

    private async void Refresh_Click(object sender, RoutedEventArgs args) => await ReloadAsync();

    private async Task ApplyIds(EmoteAction action, string[] emoteIds)
    {
        if (_emotes is null || emoteIds.Length == 0)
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

            ExitSelectionMode();
            ShowAll();
        }
        catch (ApiException exception)
        {
            ShowStatus(InfoBarSeverity.Error, exception.Message);
        }
    }

    private async Task LoadRankingAsync(
        bool forceRefresh = false,
        CancellationToken cancellationToken = default)
    {
        if (_emotes is null || !IsDiscoverySource)
        {
            return;
        }

        var mode = ActiveDiscoveryMode;
        if (!forceRefresh && _emotes.TryApplyCachedDiscovery(mode))
        {
            return;
        }

        var sourceGeneration = _sourceGeneration;
        var guildGeneration = _guildGeneration;
        var (requestId, pageToken) = BeginDiscoveryRequest(cancellationToken);
        _loadingPage = true;
        UpdateDiscoveryFooter();
        try
        {
            await _emotes.LoadDiscoveryAsync(mode, page: 1, forceRefresh, pageToken);
            if (pageToken.IsCancellationRequested
                || sourceGeneration != _sourceGeneration
                || guildGeneration != _guildGeneration)
            {
                return;
            }

            if (StatusBar.Severity == InfoBarSeverity.Error)
            {
                StatusBar.IsOpen = false;
            }
        }
        finally
        {
            if (requestId == _activeDiscoveryRequestId)
            {
                _loadingPage = false;
                UpdateDiscoveryFooter();
            }
        }
    }

    private async Task LoadNextDiscoveryPageAsync()
    {
        if (_loadingPage || _emotes is null || !IsDiscoverySource || !_emotes.HasMoreDiscovery)
        {
            return;
        }

        var mode = ActiveDiscoveryMode;
        var nextPage = _emotes.DiscoveryPage + 1;
        var sourceGeneration = _sourceGeneration;
        var guildGeneration = _guildGeneration;
        var (requestId, pageToken) = BeginDiscoveryRequest();
        _loadingPage = true;
        UpdateDiscoveryFooter();
        BeginLoading();
        var loadedMore = false;
        try
        {
            await _emotes.LoadDiscoveryAsync(mode, nextPage, forceRefresh: false, pageToken);
            if (pageToken.IsCancellationRequested
                || sourceGeneration != _sourceGeneration
                || guildGeneration != _guildGeneration)
            {
                return;
            }

            AppendDiscovery();
            loadedMore = true;
            if (StatusBar.Severity == InfoBarSeverity.Error)
            {
                StatusBar.IsOpen = false;
            }
        }
        catch (OperationCanceledException)
        {
            // A tab change or new search replaced this page request.
        }
        catch (ApiException exception)
        {
            if (sourceGeneration == _sourceGeneration && guildGeneration == _guildGeneration)
            {
                ShowStatus(InfoBarSeverity.Error, exception.Message);
            }
        }
        finally
        {
            if (requestId == _activeDiscoveryRequestId)
            {
                _loadingPage = false;
                UpdateDiscoveryFooter();
            }

            EndLoading();
            if (loadedMore && requestId == _activeDiscoveryRequestId)
            {
                ScheduleEnsureDiscoveryFilled(sourceGeneration);
            }
        }
    }

    private DiscoveryMode ActiveDiscoveryMode =>
        _source == EmoteListSource.Top ? DiscoveryMode.Top : DiscoveryMode.Trending;

    private (int RequestId, CancellationToken Token) BeginDiscoveryRequest(CancellationToken externalToken = default)
    {
        CancelDiscovery();
        _discoveryCts = externalToken.CanBeCanceled
            ? CancellationTokenSource.CreateLinkedTokenSource(externalToken)
            : new CancellationTokenSource();
        return (_activeDiscoveryRequestId, _discoveryCts.Token);
    }

    private void CancelDiscovery()
    {
        Interlocked.Increment(ref _activeDiscoveryRequestId);
        _discoveryCts?.Cancel();
        _discoveryCts?.Dispose();
        _discoveryCts = null;
        _loadingPage = false;
    }

    private void ShowAll()
    {
        if (_emotes is null)
        {
            return;
        }

        ResetTileLoads();
        UpdateSelectionUi();
        _shown.Clear();

        if (IsDiscoverySource)
        {
            AppendDiscovery();
            ScheduleEnsureDiscoveryFilled(_sourceGeneration);
        }
        else
        {
            foreach (var emote in _emotes.Visible)
            {
                _shown.Add(emote);
            }

            UpdateEmptyState();
            UpdateDiscoveryFooter();
        }
    }

    private void AppendDiscovery()
    {
        if (_emotes is null || !IsDiscoverySource)
        {
            UpdateEmptyState();
            UpdateDiscoveryFooter();
            return;
        }

        var discovery = _emotes.VisibleDiscovery;
        for (var index = _shown.Count; index < discovery.Count; index++)
        {
            _shown.Add(discovery[index]);
        }

        UpdateEmptyState();
        UpdateDiscoveryFooter();
    }

    private void UpdateEmptyState() =>
        EmptyState.Visibility = _shown.Count == 0 ? Visibility.Visible : Visibility.Collapsed;

    private void UpdateDiscoveryFooter()
    {
        var active = IsDiscoverySource && _loadingPage && _shown.Count > 0;
        DiscoveryFooter.Visibility = active ? Visibility.Visible : Visibility.Collapsed;
        DiscoveryLoadingRing.IsActive = active;
    }

    private void UpdateSelectionUi()
    {
        var canManage = _emotes?.Catalog?.CanManageEmotes == true;
        SelectToggle.Visibility = canManage ? Visibility.Visible : Visibility.Collapsed;

        var selecting = canManage && SelectToggle.IsChecked == true && Emotes.SelectionMode != ListViewSelectionMode.None;
        SelectionBar.Visibility = selecting ? Visibility.Visible : Visibility.Collapsed;
        if (!selecting)
        {
            AddButton.IsEnabled = false;
            RemoveButton.IsEnabled = false;
            SelectionCountText.Text = "";
            return;
        }

        var addable = Chosen(isAdded: false);
        var removable = Chosen(isAdded: true);
        SelectionCountText.Text = string.Create(CultureInfo.InvariantCulture, $"{Emotes.SelectedItems.Count} selected");
        AddButton.Visibility = _source == EmoteListSource.Added ? Visibility.Collapsed : Visibility.Visible;
        AddButton.IsEnabled = addable.Length > 0;
        RemoveButton.IsEnabled = removable.Length > 0;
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
            DispatcherQueue.TryEnqueue(() =>
            {
                if (!IsDiscoverySource)
                {
                    ShowAll();
                }
                else
                {
                    UpdateSelectionUi();
                }
            });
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

    private void ResetTileLoads()
    {
        _tileCts?.Cancel();
        _tileCts?.Dispose();
        _tileCts = _disposed ? null : new CancellationTokenSource();
    }

    private void Emotes_ContainerContentChanging(ListViewBase sender, ContainerContentChangingEventArgs args)
    {
        if (args.ItemContainer.ContentTemplateRoot is not StackPanel panel
            || panel.Children.FirstOrDefault() is not Image image)
        {
            return;
        }

        _animator.Stop(image);
        image.Source = null;
        image.Tag = null;
        if (args.InRecycleQueue || args.Item is not CatalogEmote emote)
        {
            return;
        }

        var generation = Interlocked.Increment(ref _tileTicket);
        image.Tag = generation;
        var animationsEnabled = _uiSettings.AnimationsEnabled;
        var tileToken = _tileCts?.Token ?? CancellationToken.None;
        args.RegisterUpdateCallback((_, _) => _ = ShowTileAsync(image, emote, generation, animationsEnabled, tileToken));
    }

    private async Task ShowTileAsync(
        Image image,
        CatalogEmote emote,
        int generation,
        bool animationsEnabled,
        CancellationToken cancellationToken)
    {
        try
        {
            var frames = await LoadFramesAsync(
                emote,
                preferPreview: false,
                animationsEnabled,
                throttled: true,
                cancellationToken: cancellationToken);
            if (cancellationToken.IsCancellationRequested
                || frames is null
                || frames.Count == 0
                || image.Tag is not int after
                || after != generation)
            {
                return;
            }

            AppHost.WriteFrame(image, frames[0]);
            if (animationsEnabled && frames.Count > 1)
            {
                _animator.Start(image, frames);
            }
        }
        catch (OperationCanceledException)
        {
            // Switching tabs or filtering cancelled stale tile loads.
        }
    }

    private static Uri? EmoteUrl(CatalogEmote emote, bool preferPreview)
    {
        var sourcePath = preferPreview && emote.Preview is not null ? emote.Preview : emote.Image;
        return EmoteImages.RequestUrl(EmoteImages.LoadPath(sourcePath, emote.IsAnimated));
    }

    private Task<IReadOnlyList<EmoteFrame>?> LoadFramesAsync(
        CatalogEmote emote,
        bool preferPreview,
        bool animationsEnabled,
        bool throttled = false,
        CancellationToken cancellationToken = default) =>
        EmoteUrl(emote, preferPreview) is { } url
            ? _runtime.FrameLoader.LoadAsync(url, animationsEnabled, throttled, cancellationToken)
            : Task.FromResult<IReadOnlyList<EmoteFrame>?>(null);

    private void BeginLoading()
    {
        _activeLoads++;
        LoadingRing.IsActive = true;
    }

    private void EndLoading()
    {
        _activeLoads = Math.Max(0, _activeLoads - 1);
        LoadingRing.IsActive = _activeLoads > 0;
    }

    private string[] Chosen(bool isAdded) =>
        Emotes.SelectionMode == ListViewSelectionMode.None
            ? []
            :
            [
                .. Emotes.SelectedItems
                    .OfType<CatalogEmote>()
                    .Where(emote => emote.IsAdded == isAdded)
                    .Select(static emote => emote.SevenTvId)
                    .OfType<string>()
                    .Distinct(StringComparer.Ordinal)
                    .Take(BotgeApi.MaxBatch),
            ];

    private void ShowStatus(InfoBarSeverity severity, string message)
    {
        StatusBar.Severity = severity;
        StatusBar.Message = message;
        StatusBar.IsOpen = !string.IsNullOrWhiteSpace(message);
    }

    private enum EmoteListSource
    {
        Server,
        Added,
        Trending,
        Top,
    }
}

internal sealed record ComposeLayerItem(int Index, string Label);
