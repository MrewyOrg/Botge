using System.ComponentModel;
using System.Net.WebSockets;
using System.Runtime.InteropServices.WindowsRuntime;
using Microsoft.UI.Xaml;
using Microsoft.UI.Xaml.Controls;
using Microsoft.UI.Xaml.Input;
using Microsoft.UI.Xaml.Media.Imaging;
using Windows.System;

namespace Botge.Pages;

/// <summary>A Guess room for the selected server. App rooms stay separate from Activity rooms.</summary>
public sealed partial class GuessPage : Page
{
    private static readonly HttpClient Images = new();

    private readonly AppRuntime _runtime;
    private readonly ShellModel _shell;
    private GuessModel? _guess;
    private DispatcherTimer? _frames;
    private DispatcherTimer? _blur;
    private IReadOnlyList<EmoteFrame>? _clearFrames;
    private DateTimeOffset _roundAt;
    private int _remainingMs;
    private int _roundMs;
    private string? _shownImage;

    /// <summary>Creates the page.</summary>
    /// <param name="runtime">The clients.</param>
    /// <param name="shell">The signed-in shell.</param>
    public GuessPage(AppRuntime runtime, ShellModel shell)
    {
        _runtime = runtime;
        _shell = shell;
        InitializeComponent();
    }

    private GuessModel Model
    {
        get
        {
            var guild = _shell.GuildId ?? "";
            if (_guess is not null && _guess.GuildId == guild)
            {
                return _guess;
            }

            if (_guess is not null)
            {
                _guess.PropertyChanged -= OnGuessChanged;
                _ = _guess.LeaveAsync();
            }

            _guess = new GuessModel(_runtime.Api, new ClientWebSocketConnector(), guild);
            _guess.PropertyChanged += OnGuessChanged;
            return _guess;
        }
    }

    private async void Create_Click(object sender, RoutedEventArgs args)
    {
        try
        {
            await Model.CreateAsync();
            Code.Text = Model.Room?.Code ?? "";
            Notice.Text = "";
        }
        catch (ApiException exception)
        {
            Notice.Text = exception.Message;
        }
        catch (WebSocketException)
        {
            Notice.Text = "The room connection closed.";
        }
    }

    private async void Join_Click(object sender, RoutedEventArgs args)
    {
        var room = GameRoomCode.Parse(Code.Text);
        if (room is null)
        {
            Notice.Text = "Enter a room code.";
            return;
        }

        try
        {
            await Model.JoinAsync(room);
            Notice.Text = "";
        }
        catch (ApiException exception)
        {
            Notice.Text = exception.Message;
        }
        catch (WebSocketException)
        {
            Notice.Text = "The room connection closed.";
        }
    }

    private async void Start_Click(object sender, RoutedEventArgs args)
    {
        try
        {
            await Model.StartAsync();
        }
        catch (WebSocketException)
        {
            Notice.Text = "The room connection closed.";
        }
    }

    private async void Leave_Click(object sender, RoutedEventArgs args)
    {
        if (Model.NeedsLeaveConfirmation && !await ConfirmAsync())
        {
            return;
        }

        await Model.LeaveAsync();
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
        Model.Draft = Draft.Text;
        try
        {
            await Model.SubmitAsync();
        }
        catch (WebSocketException)
        {
            Notice.Text = "The room connection closed.";
            return;
        }

        Draft.Text = Model.Draft;
        ShowState();
    }

    private void OnGuessChanged(object? sender, PropertyChangedEventArgs args) =>
        DispatcherQueue.TryEnqueue(ShowState);

    private void ShowState()
    {
        if (_guess is null)
        {
            return;
        }

        if (_guess.State is not { } state)
        {
            Round.Text = "";
            Scores.ItemsSource = null;
            Guesses.Text = "";
            Picture.Source = null;
            _frames?.Stop();
            _blur?.Stop();
            Notice.Text = _guess.Notice ?? "";
            GuessNotifier.Show(null);
            return;
        }

        Round.Text = $"{state.Phase} {state.Round}/{state.Rounds} {state.Hint}";
        if (!string.IsNullOrEmpty(state.Notice))
        {
            Round.Text += "  " + state.Notice;
        }

        var playerId = _guess.PlayerId;
        Scores.ItemsSource = state.Players.Select(player => ScoreLabel(player, playerId)).ToArray();
        Guesses.Text = string.Join("  ", state.Guesses.Select(static guess => $"{Tail(guess.Id)}: {guess.Text}"));
        Notice.Text = _guess.Notice ?? (_guess.WasWrong ? "Wrong." : "");
        var text = _guess.State is { } playing
            ? GuessNotice.Text(playing, _guess.PlayerId, AppLockPreferences.IsEnabled)
            : null;
        GuessNotifier.Show(text);
        var token = _guess.State?.Image;
        if (token == _shownImage)
        {
            return;
        }

        _shownImage = token;
        _ = ShowImageAsync(token);
    }

    private async Task ShowImageAsync(string? token)
    {
        _frames?.Stop();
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

        var animationsEnabled = new Windows.UI.ViewManagement.UISettings().AnimationsEnabled;
        try
        {
            var bytes = await Images.GetByteArrayAsync(url);
            if (token != _shownImage)
            {
                return;
            }

            _clearFrames = EmoteFrames.Decode(bytes, animationsEnabled);
            TrackRound(_guess?.State);
        }
        catch (HttpRequestException)
        {
            Notice.Text = "The round image could not be loaded.";
        }
        catch (ApiException)
        {
            Notice.Text = "The round image could not be loaded.";
        }
    }

    private static string ScoreLabel(GameScore player, string playerId) =>
        player.Id == playerId ? $"You  {player.Score}" : $"Player {Tail(player.Id)}  {player.Score}";

    private static string Tail(string id) => id.Length <= 4 ? id : id[^4..];

    private void TrackRound(GameState? state)
    {
        if (_clearFrames is null || _clearFrames.Count == 0)
        {
            return;
        }

        _frames?.Stop();
        if (state is not { Phase: GamePhase.Round })
        {
            _blur?.Stop();
            Play(_clearFrames);
            return;
        }

        _remainingMs = state.RemainingMilliseconds ?? state.RoundMilliseconds;
        _roundMs = state.RoundMilliseconds;
        _roundAt = DateTimeOffset.UtcNow;
        _blur ??= new DispatcherTimer { Interval = TimeSpan.FromMilliseconds(100) };
        _blur.Tick -= BlurTick;
        _blur.Tick += BlurTick;
        _blur.Start();
        ShowFrame(EmoteFrames.Blur(_clearFrames[0], CurrentBlur()));
    }

    private void BlurTick(object? sender, object args)
    {
        if (_clearFrames is not { Count: > 0 } frames)
        {
            return;
        }

        ShowFrame(EmoteFrames.Blur(frames[0], CurrentBlur()));
    }

    private float CurrentBlur()
    {
        var elapsed = (DateTimeOffset.UtcNow - _roundAt).TotalMilliseconds;
        var remainingSeconds = Math.Max(0, _remainingMs - elapsed) / 1000;
        return (float)GameState.Blur(remainingSeconds, _roundMs / 1000.0);
    }

    private void Play(IReadOnlyList<EmoteFrame> frames)
    {
        var index = 0;
        ShowFrame(frames[0]);
        if (!new Windows.UI.ViewManagement.UISettings().AnimationsEnabled || frames.Count < 2)
        {
            return;
        }

        _frames = new DispatcherTimer
        {
            Interval = TimeSpan.FromMilliseconds(Math.Max(frames[0].DurationMilliseconds, 16)),
        };
        _frames.Tick += (_, _) =>
        {
            index = (index + 1) % frames.Count;
            ShowFrame(frames[index]);
            _frames.Interval = TimeSpan.FromMilliseconds(Math.Max(frames[index].DurationMilliseconds, 16));
        };
        _frames.Start();
    }

    private void ShowFrame(EmoteFrame frame)
    {
        var bitmap = new WriteableBitmap(frame.Width, frame.Height);
        using (var stream = bitmap.PixelBuffer.AsStream())
        {
            stream.Write(frame.Bgra, 0, frame.Bgra.Length);
        }

        Picture.Source = bitmap;
    }

    private async Task<bool> ConfirmAsync()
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
}
