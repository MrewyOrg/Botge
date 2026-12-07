using System.ComponentModel;
using System.Diagnostics;
using System.Globalization;
using System.Net.WebSockets;
using System.Runtime.InteropServices;
using Microsoft.UI.Xaml;
using Microsoft.UI.Xaml.Controls;
using Microsoft.UI.Xaml.Input;
using Microsoft.UI.Xaml.Media;
using Windows.System;
using Windows.UI.ViewManagement;

namespace Botge.Pages;

/// <summary>A Guess room for the selected server. App rooms stay separate from Activity rooms.</summary>
public sealed partial class GuessPage : Page, IDisposable
{
    private const float StageDisplaySize = 220f;
    private readonly AppRuntime _runtime;
    private readonly ShellModel _shell;
    private readonly UISettings _uiSettings = new();
    private GuessModel? _guess;
    private DispatcherTimer? _blur;
    private IReadOnlyList<EmoteFrame>? _clearFrames;
    private IReadOnlyList<EmoteFrame>? _revealFrames;
    private DateTimeOffset _roundAt;
    private DateTimeOffset _frameChangedAt;
    private long _revealNextTick;
    private int _remainingMs;
    private int _roundMs;
    private int _roundFrameIndex;
    private int _revealFrameIndex;
    private int _blurGeneration;
    private bool _blurPending;
    private bool _revealRenderingHooked;
    private string? _shownImage;
    private GamePhase? _shownPhase;
    private bool _subscribed;
    private bool _dialogOpen;
    private bool _connecting;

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
        if (_connecting)
        {
            return;
        }

        if (TryGetModel() is not { } model)
        {
            ShowNotice(InfoBarSeverity.Warning, "Choose a server first.");
            return;
        }

        _connecting = true;
        CreateButton.IsEnabled = false;
        JoinButton.IsEnabled = false;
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
        catch (Exception exception) when (exception is WebSocketException or IOException or ObjectDisposedException or OperationCanceledException)
        {
            ShowNotice(InfoBarSeverity.Error, "The room connection closed.");
        }
        finally
        {
            _connecting = false;
            CreateButton.IsEnabled = true;
            JoinButton.IsEnabled = true;
        }
    }

    private async void Join_Click(object sender, RoutedEventArgs args)
    {
        if (_connecting)
        {
            return;
        }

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

        _connecting = true;
        CreateButton.IsEnabled = false;
        JoinButton.IsEnabled = false;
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
        catch (Exception exception) when (exception is WebSocketException or IOException or ObjectDisposedException or OperationCanceledException)
        {
            ShowNotice(InfoBarSeverity.Error, "The room connection closed.");
        }
        finally
        {
            _connecting = false;
            CreateButton.IsEnabled = true;
            JoinButton.IsEnabled = true;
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
        catch (Exception exception) when (exception is WebSocketException or IOException or ObjectDisposedException or OperationCanceledException)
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

    private void Draft_TextChanged(object sender, TextChangedEventArgs args)
    {
        if (NoticeBar.IsOpen && NoticeBar.Message == "Wrong guess." && Draft.Text.Length > 0)
        {
            NoticeBar.IsOpen = false;
        }
    }

    private async Task SubmitAsync()
    {
        if (_guess is null)
        {
            return;
        }

        if (NoticeBar.IsOpen && NoticeBar.Message == "Wrong guess.")
        {
            NoticeBar.IsOpen = false;
        }

        _guess.Draft = _guess.State?.LimitedGuess(Draft.Text) ?? Draft.Text;
        try
        {
            await _guess.SubmitAsync();
        }
        catch (Exception exception) when (exception is WebSocketException or IOException or ObjectDisposedException or OperationCanceledException)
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
            Countdown.Visibility = Visibility.Collapsed;
            RoundProgress.Visibility = Visibility.Collapsed;
            HintPanel.Visibility = Visibility.Collapsed;
            RevealText.Visibility = Visibility.Collapsed;
            Round.Text = inRoom ? "Connecting to room..." : "Create or join a room to play";
            StageStatus.Text = inRoom ? "Waiting for room state..." : "";
            Scores.ItemsSource = null;
            Guesses.Text = "No guesses yet.";
            Picture.Source = null;
            Picture.Visibility = Visibility.Collapsed;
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

        var enteredRound = state.Phase == GamePhase.Round && _shownPhase != GamePhase.Round;
        CopyCodeButton.IsEnabled = _guess.Room is not null;
        LeaveButton.IsEnabled = _guess.Room is not null;
        StartButton.IsEnabled = _guess.Room is not null && state.Phase is GamePhase.Lobby or GamePhase.Final;
        var isRound = state.Phase == GamePhase.Round;
        Draft.IsEnabled = isRound;
        SubmitButton.IsEnabled = isRound;
        Countdown.Visibility = isRound ? Visibility.Visible : Visibility.Collapsed;
        RoundProgress.Visibility = isRound ? Visibility.Visible : Visibility.Collapsed;

        Round.Text = FormatRoundHeader(state, _guess.PlayerId);
        UpdateHint(state);
        UpdateReveal(state);
        StageStatus.Text = state.Phase switch
        {
            GamePhase.Lobby => "Press Start when everyone is ready.",
            GamePhase.Loading => "Picking emotes...",
            GamePhase.Ready => "Get ready...",
            GamePhase.Final when string.IsNullOrWhiteSpace(state.Notice) => "Match complete.",
            _ => "",
        };

        var playerId = _guess.PlayerId;
        Scores.ItemsSource = state.Players.Select(player => ScoreLabel(player, playerId)).ToArray();
        Guesses.Text = state.Guesses.Count == 0
            ? "No guesses yet."
            : string.Join(
                "\n",
                state.Guesses.Select(guess => guess.Id == playerId
                    ? $"You: {guess.Text}"
                    : $"Player {Tail(guess.Id)}: {guess.Text}"));

        if (!string.IsNullOrEmpty(_guess.Notice))
        {
            ShowNotice(InfoBarSeverity.Warning, _guess.Notice);
        }
        else if (_guess.WasWrong)
        {
            ShowNotice(InfoBarSeverity.Warning, "Wrong guess.");
        }
        else if (enteredRound || state.Phase is GamePhase.Reveal or GamePhase.Final or GamePhase.Ready or GamePhase.Loading)
        {
            NoticeBar.IsOpen = false;
        }

        if (enteredRound)
        {
            _ = Draft.Focus(FocusState.Programmatic);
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

    private void UpdateHint(GameState state)
    {
        var formatted = GameState.FormatHintSlots(state.Hint);
        if (formatted.Length == 0 || state.Phase != GamePhase.Round || state.Hint is null)
        {
            HintPanel.Visibility = Visibility.Collapsed;
            HintText.Text = "";
            HintLengthText.Text = "";
            return;
        }

        HintPanel.Visibility = Visibility.Visible;
        HintText.Text = formatted;
        var letterCount = state.Hint.Count(static ch => ch != ' ');
        HintLengthText.Text = letterCount == state.Hint.Length
            ? string.Create(CultureInfo.InvariantCulture, $"{letterCount} {(letterCount == 1 ? "letter" : "letters")}")
            : string.Create(CultureInfo.InvariantCulture, $"{letterCount} letters ({state.Hint.Length} characters)");
    }

    private void UpdateReveal(GameState state)
    {
        if (state.Phase == GamePhase.Reveal && !string.IsNullOrWhiteSpace(state.Answer))
        {
            var points = state.Points ?? 0;
            var winner = state.Winner is null
                ? "Time's up"
                : state.Winner == _guess?.PlayerId
                    ? string.Create(CultureInfo.InvariantCulture, $"You got +{points}")
                    : string.Create(CultureInfo.InvariantCulture, $"Player {Tail(state.Winner)} got +{points}");
            RevealText.Text = $"{state.Answer} ({winner})";
            RevealText.Visibility = Visibility.Visible;
            return;
        }

        RevealText.Visibility = Visibility.Collapsed;
        RevealText.Text = "";
    }

    private static string FormatRoundHeader(GameState state, string playerId)
    {
        List<string> parts = [string.Create(CultureInfo.InvariantCulture, $"{state.Phase} {state.Round}/{state.Rounds}")];
        if (state.Result is { } result)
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

        return string.Join(" · ", parts.Where(static part => !string.IsNullOrEmpty(part)));
    }

    private async Task ShowImageAsync(string? token)
    {
        StopTimers();
        _clearFrames = null;
        Picture.Source = null;
        Picture.Visibility = Visibility.Collapsed;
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
        StopRevealAnimation();
        _blur?.Stop();
        Interlocked.Increment(ref _blurGeneration);
        _blurPending = false;

        if (_clearFrames is null || _clearFrames.Count == 0 || state is null)
        {
            Picture.Source = null;
            Picture.Visibility = Visibility.Collapsed;
            return;
        }

        if (state.Phase == GamePhase.Reveal)
        {
            Picture.Visibility = Visibility.Visible;
            Play(_clearFrames);
            return;
        }

        if (state.Phase != GamePhase.Round)
        {
            // Keep preloaded frames hidden during Ready so the round starts blurred immediately.
            Picture.Source = null;
            Picture.Visibility = Visibility.Collapsed;
            return;
        }

        Picture.Visibility = Visibility.Visible;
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
            var duration = NormalizeFrameDurationMs(frames[_roundFrameIndex].DurationMilliseconds);
            var elapsedFrameMs = (now - _frameChangedAt).TotalMilliseconds;
            if (elapsedFrameMs >= duration)
            {
                if (elapsedFrameMs > 500)
                {
                    _roundFrameIndex = (_roundFrameIndex + 1) % frames.Count;
                    _frameChangedAt = now;
                }
                else
                {
                    var steps = 0;
                    while (elapsedFrameMs >= duration && steps < frames.Count)
                    {
                        _frameChangedAt = _frameChangedAt.AddMilliseconds(duration);
                        elapsedFrameMs -= duration;
                        _roundFrameIndex = (_roundFrameIndex + 1) % frames.Count;
                        duration = NormalizeFrameDurationMs(frames[_roundFrameIndex].DurationMilliseconds);
                        steps++;
                    }
                }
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
            var sigma = EmoteFrames.ScaleBlurSigma(radius, source.Width, source.Height, StageDisplaySize);
            var blurred = await Task.Run(() => EmoteFrames.Blur(source, sigma));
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
        StopRevealAnimation();
        AppHost.WriteFrame(Picture, frames[0]);
        if (!_uiSettings.AnimationsEnabled || frames.Count < 2)
        {
            return;
        }

        _revealFrames = frames;
        _revealFrameIndex = 0;
        _revealNextTick = Stopwatch.GetTimestamp() + DurationTicks(frames[0].DurationMilliseconds);
        if (!_revealRenderingHooked)
        {
            CompositionTarget.Rendering += RevealAnimation_Rendering;
            _revealRenderingHooked = true;
        }
    }

    private void RevealAnimation_Rendering(object? sender, object args)
    {
        if (!IsLoaded || !_uiSettings.AnimationsEnabled || _revealFrames is not { Count: > 1 } frames)
        {
            StopRevealAnimation();
            return;
        }

        var now = Stopwatch.GetTimestamp();
        if (now < _revealNextTick)
        {
            return;
        }

        if (now - _revealNextTick > Stopwatch.Frequency / 2)
        {
            _revealFrameIndex = (_revealFrameIndex + 1) % frames.Count;
            _revealNextTick = now + DurationTicks(frames[_revealFrameIndex].DurationMilliseconds);
        }
        else
        {
            var steps = 0;
            while (now >= _revealNextTick && steps < frames.Count)
            {
                _revealFrameIndex = (_revealFrameIndex + 1) % frames.Count;
                _revealNextTick += DurationTicks(frames[_revealFrameIndex].DurationMilliseconds);
                steps++;
            }

            if (now >= _revealNextTick)
            {
                _revealNextTick = now + DurationTicks(frames[_revealFrameIndex].DurationMilliseconds);
            }
        }

        AppHost.WriteFrame(Picture, frames[_revealFrameIndex]);
    }

    private void StopRevealAnimation()
    {
        if (_revealRenderingHooked)
        {
            CompositionTarget.Rendering -= RevealAnimation_Rendering;
            _revealRenderingHooked = false;
        }

        _revealFrames = null;
        _revealFrameIndex = 0;
        _revealNextTick = 0;
    }

    private void StopTimers()
    {
        Interlocked.Increment(ref _blurGeneration);
        _blurPending = false;
        StopRevealAnimation();
        _blur?.Stop();
    }

    private static int NormalizeFrameDurationMs(int durationMs) =>
        durationMs <= 0 ? 100 : Math.Max(durationMs, 10);

    private static long DurationTicks(int durationMs) =>
        (long)(NormalizeFrameDurationMs(durationMs) * (Stopwatch.Frequency / 1000.0));

    private void ShowNotice(InfoBarSeverity severity, string message)
    {
        NoticeBar.Severity = severity;
        NoticeBar.Message = message;
        NoticeBar.IsOpen = !string.IsNullOrWhiteSpace(message);
    }

    private async Task<bool> ConfirmAsync()
    {
        if (_dialogOpen || XamlRoot is null)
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
