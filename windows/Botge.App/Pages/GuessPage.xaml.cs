using System.ComponentModel;
using System.Globalization;
using System.Net.WebSockets;
using System.Runtime.InteropServices;
using Microsoft.UI.Xaml;
using Microsoft.UI.Xaml.Controls;
using Microsoft.UI.Xaml.Input;
using Windows.System;
using Windows.UI.ViewManagement;

namespace Botge.Pages;

/// <summary>A Guess room for the selected server. App rooms stay separate from Activity rooms.</summary>
public sealed partial class GuessPage : Page, IDisposable
{
    private readonly AppRuntime _runtime;
    private readonly ShellModel _shell;
    private readonly UISettings _uiSettings = new();
    private GuessModel? _guess;
    private DispatcherTimer? _frames;
    private DispatcherTimer? _blur;
    private IReadOnlyList<EmoteFrame>? _clearFrames;
    private DateTimeOffset _roundAt;
    private DateTimeOffset _frameChangedAt;
    private int _remainingMs;
    private int _roundMs;
    private int _roundFrameIndex;
    private int _blurGeneration;
    private bool _blurPending;
    private string? _shownImage;
    private GamePhase? _shownPhase;
    private bool _subscribed;
    private bool _dialogOpen;

    /// <summary>Creates the Guess page.</summary>
    /// <param name="runtime">Shared clients and caches.</param>
    /// <param name="shell">The signed-in shell.</param>
    public GuessPage(AppRuntime runtime, ShellModel shell)
    {
        _runtime = runtime;
        _shell = shell;
        InitializeComponent();
        Loaded += OnLoaded;
        Unloaded += OnUnloaded;
    }

    /// <summary>Stops timers, leaves any open room, and clears Guess notifications.</summary>
    public void Dispose()
    {
        StopTimers();
        if (_guess is not null)
        {
            _guess.PropertyChanged -= OnGuessChanged;
            _ = _guess.DisposeAsync().AsTask();
            _guess = null;
        }

        _shownImage = null;
        _shownPhase = null;
        _clearFrames = null;
        GuessNotifier.Show(null);
    }

    private void OnLoaded(object sender, RoutedEventArgs args)
    {
        if (!_subscribed)
        {
            _shell.PropertyChanged += OnShellPropertyChanged;
            _subscribed = true;
        }
    }

    private void OnUnloaded(object sender, RoutedEventArgs args)
    {
        if (_subscribed)
        {
            _shell.PropertyChanged -= OnShellPropertyChanged;
            _subscribed = false;
        }

        StopTimers();
    }

    private void OnShellPropertyChanged(object? sender, PropertyChangedEventArgs args)
    {
        if (args.PropertyName != nameof(ShellModel.GuildId))
        {
            return;
        }

        DispatcherQueue.TryEnqueue(() =>
        {
            if (_guess is not null && _guess.GuildId != _shell.GuildId && !_guess.NeedsLeaveConfirmation)
            {
                Dispose();
                ShowState();
            }
        });
    }

    private GuessModel? TryGetModel()
    {
        if (_shell.GuildId is not { } guild || guild.Length == 0)
        {
            return null;
        }

        if (_guess is not null && _guess.GuildId == guild)
        {
            return _guess;
        }

        if (_guess is not null)
        {
            _guess.PropertyChanged -= OnGuessChanged;
            _ = _guess.LeaveAsync();
        }

        StopTimers();
        _shownImage = null;
        _shownPhase = null;
        _clearFrames = null;
        _guess = new GuessModel(_runtime.Api, new ClientWebSocketConnector(), guild);
        _guess.PropertyChanged += OnGuessChanged;
        return _guess;
    }

    private async void Create_Click(object sender, RoutedEventArgs args)
    {
        if (TryGetModel() is not { } model)
        {
            ShowNotice(InfoBarSeverity.Warning, "Choose a server first.");
            return;
        }

        try
        {
            await model.CreateAsync();
            Code.Text = model.Room?.Code ?? "";
            NoticeBar.IsOpen = false;
            ShowState();
        }
        catch (ApiException exception)
        {
            ShowNotice(InfoBarSeverity.Error, exception.Message);
        }
        catch (WebSocketException)
        {
            ShowNotice(InfoBarSeverity.Error, "The room connection closed.");
        }
    }

    private async void Join_Click(object sender, RoutedEventArgs args)
    {
        if (TryGetModel() is not { } model)
        {
            ShowNotice(InfoBarSeverity.Warning, "Choose a server first.");
            return;
        }

        var room = GameRoomCode.Parse(Code.Text);
        if (room is null)
        {
            ShowNotice(InfoBarSeverity.Warning, "Enter a room code.");
            return;
        }

        try
        {
            await model.JoinAsync(room);
            NoticeBar.IsOpen = false;
            ShowState();
        }
        catch (ApiException exception)
        {
            ShowNotice(InfoBarSeverity.Error, exception.Message);
        }
        catch (WebSocketException)
        {
            ShowNotice(InfoBarSeverity.Error, "The room connection closed.");
        }
    }

    private void CopyCode_Click(object sender, RoutedEventArgs args)
    {
        if (_guess?.Room is not { } room)
        {
            return;
        }

        AppHost.CopyText(room.Code);
        ShowNotice(InfoBarSeverity.Informational, $"Copied room code {room.Code}.");
    }

    private async void Start_Click(object sender, RoutedEventArgs args)
    {
        if (TryGetModel() is not { } model)
        {
            ShowNotice(InfoBarSeverity.Warning, "Choose a server first.");
            return;
        }

        try
        {
            await model.StartAsync();
        }
        catch (WebSocketException)
        {
            ShowNotice(InfoBarSeverity.Error, "The room connection closed.");
        }
    }

    private async void Leave_Click(object sender, RoutedEventArgs args)
    {
        if (_guess is null)
        {
            return;
        }

        if (_guess.NeedsLeaveConfirmation && !await ConfirmAsync())
        {
            return;
        }

        StopTimers();
        _shownImage = null;
        _shownPhase = null;
        _clearFrames = null;
        await _guess.LeaveAsync();
        ShowState();
    }

    private async void Submit_Click(object sender, RoutedEventArgs args) => await SubmitAsync();

    private async void Draft_KeyDown(object sender, KeyRoutedEventArgs args)
    {
        if (args.Key == VirtualKey.Enter)
        {
            args.Handled = true;
            await SubmitAsync();
        }
    }

    private async Task SubmitAsync()
    {
        if (_guess is null)
        {
            return;
        }

        _guess.Draft = _guess.State?.LimitedGuess(Draft.Text) ?? Draft.Text;
        try
        {
            await _guess.SubmitAsync();
        }
        catch (WebSocketException)
        {
            ShowNotice(InfoBarSeverity.Error, "The room connection closed.");
            return;
        }

        Draft.Text = _guess.Draft;
        ShowState();
    }

    private void OnGuessChanged(object? sender, PropertyChangedEventArgs args) =>
        DispatcherQueue.TryEnqueue(ShowState);

    private void ShowState()
    {
        if (_guess?.State is not { } state)
        {
            var inRoom = _guess?.Room is not null;
            CopyCodeButton.IsEnabled = inRoom;
            LeaveButton.IsEnabled = inRoom;
            StartButton.IsEnabled = false;
            Draft.IsEnabled = false;
            SubmitButton.IsEnabled = false;
            CountdownPanel.Visibility = Visibility.Collapsed;
            Round.Text = "";
            Scores.ItemsSource = null;
            Guesses.Text = "";
            Picture.Source = null;
            StopTimers();
            _shownImage = null;
            _shownPhase = null;
            _clearFrames = null;
            if (!string.IsNullOrEmpty(_guess?.Notice))
            {
                ShowNotice(InfoBarSeverity.Warning, _guess.Notice);
            }

            GuessNotifier.Show(null);
            return;
        }

        CopyCodeButton.IsEnabled = _guess.Room is not null;
        LeaveButton.IsEnabled = _guess.Room is not null;
        StartButton.IsEnabled = _guess.Room is not null && state.Phase is GamePhase.Lobby or GamePhase.Final;
        var isRound = state.Phase == GamePhase.Round;
        Draft.IsEnabled = isRound;
        SubmitButton.IsEnabled = isRound;
        CountdownPanel.Visibility = isRound ? Visibility.Visible : Visibility.Collapsed;

        Round.Text = FormatRoundHeader(state, _guess.PlayerId);
        var playerId = _guess.PlayerId;
        Scores.ItemsSource = state.Players.Select(player => ScoreLabel(player, playerId)).ToArray();
        Guesses.Text = string.Join("  ", state.Guesses.Select(static guess => $"{Tail(guess.Id)}: {guess.Text}"));
        if (!string.IsNullOrEmpty(_guess.Notice))
        {
            ShowNotice(InfoBarSeverity.Warning, _guess.Notice);
        }
        else if (_guess.WasWrong)
        {
            ShowNotice(InfoBarSeverity.Warning, "Wrong guess.");
        }

        GuessNotifier.Show(GuessNotice.Text(state, _guess.PlayerId, AppPreferences.IsAppLockEnabled));

        var token = state.Image;
        if (token != _shownImage)
        {
            _shownImage = token;
            _shownPhase = state.Phase;
            _ = ShowImageAsync(token);
            return;
        }

        if (state.Phase != _shownPhase)
        {
            _shownPhase = state.Phase;
            TrackRound(state);
        }
    }

    private static string FormatRoundHeader(GameState state, string playerId)
    {
        List<string> parts = [string.Create(CultureInfo.InvariantCulture, $"{state.Phase} {state.Round}/{state.Rounds}")];
        if (!string.IsNullOrWhiteSpace(state.Hint))
        {
            parts.Add(state.Hint);
        }

        if (state.Phase == GamePhase.Reveal && !string.IsNullOrWhiteSpace(state.Answer))
        {
            var points = state.Points ?? 0;
            var winner = state.Winner is null
                ? "Time's up"
                : state.Winner == playerId
                    ? string.Create(CultureInfo.InvariantCulture, $"You got +{points}")
                    : string.Create(CultureInfo.InvariantCulture, $"Player {Tail(state.Winner)} got +{points}");
            parts.Add($"{state.Answer} ({winner})");
        }
        else if (state.Result is { } result)
        {
            parts.Add(result switch
            {
                MatchResult.NobodyScored => "Nobody scored",
                MatchResult.Tie => "Tie match",
                MatchResult.Won won => won.PlayerId == playerId
                    ? "You won!"
                    : $"Player {Tail(won.PlayerId)} won",
                _ => "",
            });
        }

        if (!string.IsNullOrEmpty(state.Notice))
        {
            parts.Add(state.Notice);
        }

        return string.Join("  ", parts.Where(static part => !string.IsNullOrEmpty(part)));
    }

    private async Task ShowImageAsync(string? token)
    {
        StopTimers();
        _clearFrames = null;
        Picture.Source = null;
        if (token is null)
        {
            return;
        }

        var url = _runtime.Api.ImageUrl(token);
        if (url is null)
        {
            return;
        }

        var animationsEnabled = _uiSettings.AnimationsEnabled;
        var cacheKey = string.Create(CultureInfo.InvariantCulture, $"{url}|{(animationsEnabled ? 1 : 0)}");
        if (_runtime.ImageCache.TryGet(cacheKey, out var cached))
        {
            _clearFrames = cached;
            TrackRound(_guess?.State);
            return;
        }

        try
        {
            var bytes = await _runtime.Http.GetByteArrayAsync(url);
            if (token != _shownImage)
            {
                return;
            }

            var decoded = await Task.Run(() => EmoteFrames.Decode(bytes, animationsEnabled));
            _runtime.ImageCache.Set(cacheKey, decoded);
            if (token != _shownImage)
            {
                return;
            }

            _clearFrames = decoded;
            TrackRound(_guess?.State);
        }
        catch (HttpRequestException)
        {
            ShowNotice(InfoBarSeverity.Error, "The round image could not be loaded.");
        }
        catch (ApiException)
        {
            ShowNotice(InfoBarSeverity.Error, "The round image could not be loaded.");
        }
    }

    private static string ScoreLabel(GameScore player, string playerId) =>
        player.Id == playerId
            ? string.Create(CultureInfo.InvariantCulture, $"You  {player.Score}")
            : string.Create(CultureInfo.InvariantCulture, $"Player {Tail(player.Id)}  {player.Score}");

    private static string Tail(string id) => id.Length <= 4 ? id : id[^4..];

    private void TrackRound(GameState? state)
    {
        if (_clearFrames is null || _clearFrames.Count == 0)
        {
            return;
        }

        _frames?.Stop();
        Interlocked.Increment(ref _blurGeneration);
        _blurPending = false;
        if (state is not { Phase: GamePhase.Round })
        {
            _blur?.Stop();
            Play(_clearFrames);
            return;
        }

        _remainingMs = state.RemainingMilliseconds ?? state.RoundMilliseconds;
        _roundMs = state.RoundMilliseconds;
        _roundAt = DateTimeOffset.UtcNow;
        _frameChangedAt = _roundAt;
        _roundFrameIndex = 0;
        UpdateCountdownUi(_remainingMs);

        _blur ??= new DispatcherTimer { Interval = TimeSpan.FromMilliseconds(100) };
        _blur.Tick -= BlurTick;
        _blur.Tick += BlurTick;
        _blur.Start();
        _ = RenderBlurredFrameAsync(_clearFrames[0], CurrentBlur(), _blurGeneration);
    }

    private void BlurTick(object? sender, object args)
    {
        if (_clearFrames is not { Count: > 0 } frames)
        {
            _blur?.Stop();
            return;
        }

        var now = DateTimeOffset.UtcNow;
        var elapsed = (now - _roundAt).TotalMilliseconds;
        var leftMs = Math.Max(0, _remainingMs - elapsed);
        UpdateCountdownUi(leftMs);
        if (leftMs <= 0)
        {
            _blur?.Stop();
        }

        if (_uiSettings.AnimationsEnabled && frames.Count > 1)
        {
            var duration = Math.Max(frames[_roundFrameIndex].DurationMilliseconds, 16);
            if ((now - _frameChangedAt).TotalMilliseconds >= duration)
            {
                _roundFrameIndex = (_roundFrameIndex + 1) % frames.Count;
                _frameChangedAt = now;
            }
        }

        if (!_blurPending)
        {
            _ = RenderBlurredFrameAsync(frames[_roundFrameIndex], CurrentBlur(), _blurGeneration);
        }
    }

    private async Task RenderBlurredFrameAsync(EmoteFrame source, float radius, int generation)
    {
        _blurPending = true;
        try
        {
            var blurred = await Task.Run(() => EmoteFrames.Blur(source, radius));
            if (generation == _blurGeneration)
            {
                AppHost.WriteFrame(Picture, blurred);
            }
        }
        finally
        {
            _blurPending = false;
        }
    }

    private void UpdateCountdownUi(double remainingMs)
    {
        var seconds = Math.Max(0, remainingMs) / 1000.0;
        Countdown.Text = string.Create(CultureInfo.InvariantCulture, $"{seconds:F1}s");
        RoundProgress.Value = _roundMs > 0 ? Math.Clamp(100.0 * remainingMs / _roundMs, 0, 100) : 0;
    }

    private float CurrentBlur()
    {
        var elapsed = (DateTimeOffset.UtcNow - _roundAt).TotalMilliseconds;
        var remainingSeconds = Math.Max(0, _remainingMs - elapsed) / 1000;
        return (float)GameState.Blur(remainingSeconds, _roundMs / 1000.0);
    }

    private void Play(IReadOnlyList<EmoteFrame> frames)
    {
        _frames?.Stop();
        var index = 0;
        AppHost.WriteFrame(Picture, frames[0]);
        if (!_uiSettings.AnimationsEnabled || frames.Count < 2)
        {
            return;
        }

        var timer = new DispatcherTimer
        {
            Interval = TimeSpan.FromMilliseconds(Math.Max(frames[0].DurationMilliseconds, 16)),
        };
        timer.Tick += (_, _) =>
        {
            index = (index + 1) % frames.Count;
            AppHost.WriteFrame(Picture, frames[index]);
            timer.Interval = TimeSpan.FromMilliseconds(Math.Max(frames[index].DurationMilliseconds, 16));
        };
        _frames = timer;
        timer.Start();
    }

    private void StopTimers()
    {
        Interlocked.Increment(ref _blurGeneration);
        _blurPending = false;
        _frames?.Stop();
        _frames = null;
        _blur?.Stop();
    }

    private void ShowNotice(InfoBarSeverity severity, string message)
    {
        NoticeBar.Severity = severity;
        NoticeBar.Message = message;
        NoticeBar.IsOpen = !string.IsNullOrWhiteSpace(message);
    }

    private async Task<bool> ConfirmAsync()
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
                Title = "Leave the match?",
                Content = "The match is still running.",
                PrimaryButtonText = "Leave",
                CloseButtonText = "Stay",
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
}
