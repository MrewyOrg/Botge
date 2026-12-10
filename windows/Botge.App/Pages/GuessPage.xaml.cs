using System.ComponentModel;
using System.Diagnostics;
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
    private const float StageDisplaySize = 220f;
    private readonly AppRuntime _runtime;
    private readonly ShellModel _shell;
    private readonly UISettings _uiSettings = new();
    private readonly EmoteAnimator _animator;
    private GuessModel? _guess;
    private DispatcherTimer? _blur;
    private IReadOnlyList<EmoteFrame>? _clearFrames;
    private long _roundAt;
    private long _frameChangedAt;
    private int _remainingMs;
    private int _roundMs;
    private int _roundFrameIndex;
    private int _blurGeneration;
    private bool _blurPending;
    private string? _shownImage;
    private GamePhase? _shownPhase;
    private bool _subscribed;
    private bool _connecting;

    /// <summary>Creates the Guess page.</summary>
    /// <param name="runtime">Shared clients and caches.</param>
    /// <param name="shell">The signed-in shell.</param>
    public GuessPage(AppRuntime runtime, ShellModel shell)
    {
        _runtime = runtime;
        _shell = shell;
        _animator = new EmoteAnimator(_uiSettings);
        InitializeComponent();
        Loaded += OnLoaded;
        Unloaded += OnUnloaded;
    }

    internal bool NeedsLeaveConfirmation => _guess?.NeedsLeaveConfirmation == true;

    /// <summary>Stops timers, leaves any open room, and clears Guess notifications.</summary>
    public void Dispose()
    {
        StopTimers();
        _animator.Clear();
        if (_guess is not null)
        {
            _guess.PropertyChanged -= OnGuessChanged;
            AppHost.Observe(_guess.DisposeAsync().AsTask());
            _guess = null;
        }

        _shownImage = null;
        _shownPhase = null;
        _clearFrames = null;
        GuessNotifier.Show(null);
    }

    private void OnLoaded(object sender, RoutedEventArgs args)
    {
        _animator.SetLoaded(true);
        if (!_subscribed)
        {
            _shell.PropertyChanged += OnShellPropertyChanged;
            _subscribed = true;
        }
    }

    private void OnUnloaded(object sender, RoutedEventArgs args)
    {
        _animator.SetLoaded(false);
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

        _ = DispatcherQueue.TryEnqueue(() =>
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

        try
        {
            if (_guess.NeedsLeaveConfirmation && !await AppHost.ConfirmAsync(
                XamlRoot,
                "Leave the match?",
                "The match is still running.",
                "Leave",
                "Stay"))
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
        catch (Exception exception) when (exception is OperationCanceledException or ObjectDisposedException or COMException)
        {
            // Page closed while leaving room.
        }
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
            if (IsLoaded)
            {
                ShowNotice(InfoBarSeverity.Error, "The room connection closed.");
            }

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
            GamePhase.Round or GamePhase.Reveal or GamePhase.Final => "",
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
        IReadOnlyList<EmoteFrame>? decoded;
        try
        {
            // Botge serves round images only with the seated player's bearer token.
            var bytes = await _runtime.Api.RoundImageAsync(url);
            decoded = await Task.Run(() => EmoteFrames.Decode(bytes, animationsEnabled));
        }
        catch (OperationCanceledException)
        {
            // HTTP timeout or page disposal cancelled the image download.
            return;
        }
        catch (ApiException)
        {
            // Refused, expired, unreachable or undecodable; the notice below says so.
            decoded = null;
        }

        if (token != _shownImage)
        {
            return;
        }

        if (decoded is null)
        {
            ShowNotice(InfoBarSeverity.Error, "The round image could not be loaded.");
            return;
        }

        _clearFrames = decoded;
        TrackRound(_guess?.State);
    }

    private static string ScoreLabel(GameScore player, string playerId) =>
        player.Id == playerId
            ? string.Create(CultureInfo.InvariantCulture, $"You  {player.Score}")
            : string.Create(CultureInfo.InvariantCulture, $"Player {Tail(player.Id)}  {player.Score}");

    private static string Tail(string id) => id.Length <= 4 ? id : id[^4..];

    private void TrackRound(GameState? state)
    {
        _animator.Stop(Picture);
        _blur?.Stop();
        _ = Interlocked.Increment(ref _blurGeneration);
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
            _animator.Start(Picture, _clearFrames);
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
        _roundAt = Stopwatch.GetTimestamp();
        _frameChangedAt = _roundAt;
        _roundFrameIndex = 0;
        UpdateCountdownUi(_remainingMs);

        _blur ??= new DispatcherTimer { Interval = TimeSpan.FromMilliseconds(100) };
        _blur.Tick -= BlurTick;
        _blur.Tick += BlurTick;
        _blur.Start();
        AppHost.Observe(RenderBlurredFrameAsync(_clearFrames[0], CurrentBlur(), _blurGeneration));
    }

    private void BlurTick(object? sender, object args)
    {
        if (_clearFrames is not { Count: > 0 } frames)
        {
            _blur?.Stop();
            return;
        }

        var now = Stopwatch.GetTimestamp();
        var elapsed = Stopwatch.GetElapsedTime(_roundAt, now).TotalMilliseconds;
        var leftMs = Math.Max(0, _remainingMs - elapsed);
        UpdateCountdownUi(leftMs);
        if (leftMs <= 0)
        {
            _blur?.Stop();
        }

        if (_uiSettings.AnimationsEnabled && frames.Count > 1)
        {
            var duration = EmoteFrameClock.NormalizeDurationMs(frames[_roundFrameIndex].DurationMilliseconds);
            var elapsedFrameMs = Stopwatch.GetElapsedTime(_frameChangedAt, now).TotalMilliseconds;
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
                        _frameChangedAt += EmoteFrameClock.DurationTicks(duration);
                        elapsedFrameMs -= duration;
                        _roundFrameIndex = (_roundFrameIndex + 1) % frames.Count;
                        duration = EmoteFrameClock.NormalizeDurationMs(frames[_roundFrameIndex].DurationMilliseconds);
                        steps++;
                    }
                }
            }
        }

        if (!_blurPending)
        {
            AppHost.Observe(RenderBlurredFrameAsync(frames[_roundFrameIndex], CurrentBlur(), _blurGeneration));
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
        var elapsed = Stopwatch.GetElapsedTime(_roundAt).TotalMilliseconds;
        var remainingSeconds = Math.Max(0, _remainingMs - elapsed) / 1000;
        return (float)GameState.Blur(remainingSeconds, _roundMs / 1000.0);
    }

    private void StopTimers()
    {
        _ = Interlocked.Increment(ref _blurGeneration);
        _blurPending = false;
        _animator.Stop(Picture);
        _blur?.Stop();
    }

    private void ShowNotice(InfoBarSeverity severity, string message)
    {
        NoticeBar.Severity = severity;
        NoticeBar.Message = message;
        NoticeBar.IsOpen = !string.IsNullOrWhiteSpace(message);
    }
}
