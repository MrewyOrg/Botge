using System.Collections.ObjectModel;
using System.ComponentModel;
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
    private readonly AppRuntime _runtime;
    private readonly ShellModel _shell;
    private readonly UISettings _uiSettings = new();
    private readonly EmoteAnimator _animator;
    private readonly ObservableCollection<CatalogEmote> _shown = [];
    private readonly List<Image> _composeImages = [];
    private readonly Composition _composition = new();
    private readonly EmotesPageModel _page = new();
    private EmotesModel? _emotes;
    private CatalogEmote? _previewEmote;
    private ScrollViewer? _emotesScroller;
    private CancellationTokenSource? _watch;
    private CancellationTokenSource? _previewCts;
    private CancellationTokenSource? _tileCts;
    private string? _loadedGuildId;
    private int _tileTicket;
    private int _composeTicket;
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
        _page.LoadingPageChanged += (_, _) => UpdateDiscoveryFooter();
        _page.LoadingChanged += (_, _) => LoadingRing.IsActive = _page.IsLoading;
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
        _page.Dispose();
        _emotes?.Dispose();
        _emotes = null;
        _tileCts?.Cancel();
        _tileCts?.Dispose();
        _tileCts = null;
        CancelPreviewLoad();
        _emotesScroller?.ViewChanged -= Scroller_ViewChanged;
        _emotesScroller = null;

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

        _page.BeginReload();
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

    private bool IsDiscoverySource => _page.IsDiscoverySource;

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
            _ = DispatcherQueue.TryEnqueue(() => _ = LoadGuildAsync(_shell.GuildId));
        }
    }

    private async Task LoadGuildAsync(string? guildId)
    {
        var generation = _page.BeginGuild();
        StopWatch();
        ResetTileLoads();
        ClosePreview();
        ExitSelectionMode();
        _composition.Clear();
        RefreshComposeBar();

        if (string.IsNullOrEmpty(guildId))
        {
            _loadedGuildId = null;
            _emotes?.Dispose();
            _emotes = null;
            _shown.Clear();
            UpdateEmptyState();
            UpdateDiscoveryFooter();
            UpdateSelectionUi();
            return;
        }

        _loadedGuildId = guildId;
        var hasCached = false;
        EmotesModel? pending = null;
        try
        {
            pending = new EmotesModel(_runtime.Api, _runtime.Discovery, guildId, _runtime.Snapshots);
            ApplyCurrentFilters(pending.Filter);
            if (pending.LoadCached())
            {
                _emotes?.Dispose();
                _emotes = pending;
                pending = null;
                hasCached = true;
                ShowAll();
            }
            else
            {
                BeginLoading();
                try
                {
                    await pending.LoadAsync();
                }
                catch (OperationCanceledException)
                {
                    return;
                }
                catch (ApiException exception)
                {
                    if (generation == _page.GuildGeneration)
                    {
                        ShowStatus(InfoBarSeverity.Error, exception.Message);
                    }

                    return;
                }
                finally
                {
                    EndLoading();
                }

                if (generation != _page.GuildGeneration)
                {
                    return;
                }

                _emotes?.Dispose();
                _emotes = pending;
                pending = null;
            }
        }
        finally
        {
            pending?.Dispose();
        }

        if (_emotes is { } model)
        {
            await CompleteLoadedGuildAsync(model, guildId, generation, needsCatalogLoad: hasCached);
        }
    }

    private async Task CompleteLoadedGuildAsync(
        EmotesModel model,
        string guildId,
        int generation,
        bool needsCatalogLoad)
    {
        BeginLoading();
        try
        {
            if (needsCatalogLoad)
            {
                await model.LoadAsync();
                if (generation != _page.GuildGeneration)
                {
                    return;
                }
            }

            if (IsDiscoverySource)
            {
                await LoadRankingAsync();
                if (generation != _page.GuildGeneration)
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
            if (generation == _page.GuildGeneration)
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

        if (_page.SelectSource(EmotesPageModel.ParseSource(sender.SelectedItem?.Tag as string)) is not { } sourceGeneration)
        {
            return;
        }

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

        if (_emotes.TryApplyCachedDiscovery(_page.ActiveDiscoveryMode))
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
            if (!_page.IsCurrentSource(sourceGeneration))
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
            if (_page.IsCurrentSource(sourceGeneration))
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
        _page.CancelSearch();
        if (!IsDiscoverySource)
        {
            return;
        }

        _ = SearchDiscoveryAsync(_page.RestartSearch());
    }

    private async Task SearchDiscoveryAsync(CancellationToken cancellationToken)
    {
        var sourceGeneration = _page.SourceGeneration;
        if (!await _page.DebounceAsync(cancellationToken))
        {
            return;
        }

        BeginLoading();
        try
        {
            await LoadRankingAsync(cancellationToken: cancellationToken);
            if (_page.IsCurrentSource(sourceGeneration))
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
            if (_page.IsCurrentSource(sourceGeneration))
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

        if (SelectedMotion == _emotes.Filter.Motion)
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

        if (SelectedOverlay == _emotes.Filter.Overlay)
        {
            return;
        }

        await ApplyFilterAsync();
    }

    /// <summary>Gets the motion filter the picker shows; no selection is <see cref="MotionFilter.Any"/>.</summary>
    private MotionFilter SelectedMotion => Motion.SelectedItem as MotionFilter? ?? MotionFilter.Any;

    /// <summary>Gets the overlay filter the picker shows; no selection is <see cref="OverlayFilter.Any"/>.</summary>
    private OverlayFilter SelectedOverlay => Overlay.SelectedItem as OverlayFilter? ?? OverlayFilter.Any;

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

        _page.CancelDiscovery();
        var sourceGeneration = _page.SourceGeneration;
        BeginLoading();
        try
        {
            await LoadRankingAsync();
            if (_page.IsCurrentSource(sourceGeneration))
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
            if (_page.IsCurrentSource(sourceGeneration))
            {
                ShowStatus(InfoBarSeverity.Error, exception.Message);
            }
        }
        finally
        {
            EndLoading();
        }
    }

    private void ApplyCurrentFilters(EmoteFilter filter) =>
        _page.ApplyFilters(filter, Search.Text, Tags.Text, SelectedMotion, SelectedOverlay);

    private void Emotes_Loaded(object sender, RoutedEventArgs args)
    {
        _ = EnsureScrollerHooked();
        if (IsDiscoverySource)
        {
            ScheduleEnsureDiscoveryFilled(_page.SourceGeneration);
        }
    }

    private void Emotes_SizeChanged(object sender, SizeChangedEventArgs args)
    {
        if (IsDiscoverySource)
        {
            _page.ResetFill();
            ScheduleEnsureDiscoveryFilled(_page.SourceGeneration);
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
        if (_emotes is null
            || sender is not ScrollViewer scroll
            || !_page.ShouldLoadOnScroll(scroll.ScrollableHeight, scroll.VerticalOffset, _emotes.HasMoreDiscovery))
        {
            return;
        }

        await LoadNextDiscoveryPageAsync();
    }

    private void ScheduleEnsureDiscoveryFilled(int sourceGeneration) =>
        _ = DispatcherQueue.TryEnqueue(DispatcherQueuePriority.Low, async () =>
        {
            if (_disposed
                || !_page.IsCurrentSource(sourceGeneration)
                || !IsLoaded
                || !IsDiscoverySource
                || _page.IsLoadingPage
                || _emotes is null)
            {
                return;
            }

            Emotes.UpdateLayout();
            var scroll = EnsureScrollerHooked();
            if (scroll is null
                || !_page.ShouldFill(scroll.ScrollableHeight, scroll.VerticalOffset, _emotes.HasMoreDiscovery))
            {
                return;
            }

            await LoadNextDiscoveryPageAsync();
        });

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
            ShowStatus(InfoBarSeverity.Warning, EmotesPageModel.CompositionFull);
            return;
        }

        RefreshComposeBar();
    }

    private void RemoveLayer_Click(object sender, RoutedEventArgs args)
    {
        if (sender is FrameworkElement { Tag: int index } && _composition.RemoveAt(index))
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
        var bar = EmotesPageModel.ComposeBar(_composition);
        ComposeBar.Visibility = bar.Visible ? Visibility.Visible : Visibility.Collapsed;
        ComposeCount.Text = bar.CountText;
        ComposeLayers.ItemsSource = bar.Labels
            .Select(static (label, index) => new ComposeLayerItem(index, label))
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
        try
        {
            var change = await EmotesPageModel.ApplyIdsAsync(_emotes, action, emoteIds);
            if (!change.Applied)
            {
                return;
            }

            if (change.Status is { } status)
            {
                ShowStatus(InfoBarSeverity.Informational, status);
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
        if (await _page.LoadRankingAsync(_emotes, forceRefresh, cancellationToken) == DiscoveryLoadOutcome.Loaded
            && StatusBar.Severity == InfoBarSeverity.Error)
        {
            StatusBar.IsOpen = false;
        }
    }

    private async Task LoadNextDiscoveryPageAsync()
    {
        var sourceGeneration = _page.SourceGeneration;
        var load = await _page.LoadNextPageAsync(_emotes);
        switch (load.Outcome)
        {
            case DiscoveryLoadOutcome.Loaded:
                AppendDiscovery();
                if (StatusBar.Severity == InfoBarSeverity.Error)
                {
                    StatusBar.IsOpen = false;
                }

                break;
            case DiscoveryLoadOutcome.Failed:
                ShowStatus(InfoBarSeverity.Error, load.Error ?? "");
                break;
            case DiscoveryLoadOutcome.Skipped:
            case DiscoveryLoadOutcome.Cached:
            case DiscoveryLoadOutcome.Superseded:
            default:
                break;
        }

        if (load.FillAgain)
        {
            ScheduleEnsureDiscoveryFilled(sourceGeneration);
        }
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
            ScheduleEnsureDiscoveryFilled(_page.SourceGeneration);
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

        foreach (var emote in EmotesPageModel.Unshown(_emotes.VisibleDiscovery, _shown.Count).ToArray())
        {
            _shown.Add(emote);
        }

        UpdateEmptyState();
        UpdateDiscoveryFooter();
    }

    private void UpdateEmptyState() =>
        EmptyState.Visibility = _shown.Count == 0 ? Visibility.Visible : Visibility.Collapsed;

    private void UpdateDiscoveryFooter()
    {
        var active = _page.ShowsDiscoveryFooter(_shown.Count);
        DiscoveryFooter.Visibility = active ? Visibility.Visible : Visibility.Collapsed;
        DiscoveryLoadingRing.IsActive = active;
    }

    private void UpdateSelectionUi()
    {
        CatalogEmote[] selected = [.. Emotes.SelectedItems.OfType<CatalogEmote>()];
        var bar = _page.SelectionBar(
            _emotes?.Catalog?.CanManageEmotes == true,
            SelectToggle.IsChecked == true && Emotes.SelectionMode != ListViewSelectionMode.None,
            selected);
        SelectToggle.Visibility = bar.SelectToggleVisible ? Visibility.Visible : Visibility.Collapsed;
        SelectionBar.Visibility = bar.BarVisible ? Visibility.Visible : Visibility.Collapsed;
        SelectionCountText.Text = bar.CountText;
        AddButton.IsEnabled = bar.AddEnabled;
        RemoveButton.IsEnabled = bar.RemoveEnabled;
        if (bar.BarVisible)
        {
            AddButton.Visibility = bar.AddVisible ? Visibility.Visible : Visibility.Collapsed;
        }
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
            _ = DispatcherQueue.TryEnqueue(() => ShowStatus(InfoBarSeverity.Warning, "Signed out."));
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
            _ = DispatcherQueue.TryEnqueue(() =>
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
            _ = DispatcherQueue.TryEnqueue(() => ShowStatus(InfoBarSeverity.Error, exception.Message));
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

    private void BeginLoading() => _page.BeginLoading();

    private void EndLoading() => _page.EndLoading();

    private string[] Chosen(bool isAdded) =>
        Emotes.SelectionMode == ListViewSelectionMode.None ? [] : EmotesPageModel.Chosen(Emotes.SelectedItems.OfType<CatalogEmote>(), isAdded);

    private void ShowStatus(InfoBarSeverity severity, string message)
    {
        StatusBar.Severity = severity;
        StatusBar.Message = message;
        StatusBar.IsOpen = !string.IsNullOrWhiteSpace(message);
    }
}

internal sealed record ComposeLayerItem(int Index, string Label);
