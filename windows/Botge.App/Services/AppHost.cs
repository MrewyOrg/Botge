using System.Diagnostics;
using System.Net;
using System.Net.Http.Headers;
using System.Net.WebSockets;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.InteropServices.WindowsRuntime;
using Microsoft.UI.Windowing;
using Microsoft.UI.Xaml;
using Microsoft.UI.Xaml.Controls;
using Microsoft.UI.Xaml.Media;
using Microsoft.UI.Xaml.Media.Imaging;
using Windows.ApplicationModel;
using Windows.ApplicationModel.DataTransfer;
using Windows.UI.ViewManagement;

namespace Botge.Services;

/// <summary>Wires the window to the core clients.</summary>
public static class AppHost
{
    private static WeakReference<Window>? s_window;
    private static bool s_dialogOpen;

    /// <summary>The cleaned application version string.</summary>
    internal static string AppVersion { get; } = ReadAppVersion();

    /// <summary>Whether this process is running with MSIX package identity.</summary>
    internal static bool IsPackaged { get; } = DetectPackaged();

    /// <summary>Coordinates custom-scheme OAuth callbacks from Windows protocol activation.</summary>
    internal static ProtocolCallbackBroker ProtocolCallbacks { get; } = new();

    internal static void RegisterWindow(Window window) =>
        s_window = new WeakReference<Window>(window);

    internal static void DeliverProtocolCallback(Uri callback)
    {
        _ = ProtocolCallbacks.TryDeliver(callback);
        BringWindowToFront();
    }

    internal static void BringWindowToFront()
    {
        if (s_window?.TryGetTarget(out var window) == true)
        {
            _ = window.DispatcherQueue?.TryEnqueue(() =>
            {
                if (window.AppWindow.Presenter is OverlappedPresenter presenter
                    && presenter.State == OverlappedPresenterState.Minimized)
                {
                    presenter.Restore();
                }

                window.AppWindow.MoveInZOrderAtTop();
                window.Activate();
            });
        }
    }

    private static bool DetectPackaged()
    {
        try
        {
            _ = Package.Current.Id;
            return true;
        }
        catch (Exception exception) when (exception is InvalidOperationException or COMException)
        {
            return false;
        }
    }
    /// <summary>Opens the configuration screen, or the shell when <c>botge.local.json</c> is valid.</summary>
    /// <returns>The first window.</returns>
    public static Window Open()
    {
#if DEBUG
        const bool allowsLocalHttp = true;
#else
        const bool allowsLocalHttp = false;
#endif
        try
        {
            var configuration = LocalConfiguration.Load(AppContext.BaseDirectory, allowsLocalHttp);
            return new MainWindow(configuration);
        }
        catch (ConfigurationException exception)
        {
            return new ConfigurationWindow(exception.Message);
        }
    }

    internal static ElementTheme ToElementTheme(AppearancePreference preference) => preference switch
    {
        AppearancePreference.Light => ElementTheme.Light,
        AppearancePreference.Dark => ElementTheme.Dark,
        AppearancePreference.System => ElementTheme.Default,
        _ => ElementTheme.Default,
    };

    internal static void ApplyAppearance(Window window, FrameworkElement root, AppearancePreference preference)
    {
        root.RequestedTheme = ToElementTheme(preference);
        if (AppWindowTitleBar.IsCustomizationSupported())
        {
            window.AppWindow.TitleBar.PreferredTheme = preference switch
            {
                AppearancePreference.Light => TitleBarTheme.Light,
                AppearancePreference.Dark => TitleBarTheme.Dark,
                AppearancePreference.System => TitleBarTheme.UseDefaultAppMode,
                _ => TitleBarTheme.UseDefaultAppMode,
            };
        }
    }

    internal static void ApplyWindowIcon(Window window)
    {
        var iconPath = Path.Join(AppContext.BaseDirectory, "Assets", "Botge.ico");
        if (File.Exists(iconPath))
        {
            window.AppWindow.SetIcon(iconPath);
        }
    }

    internal static void CopyText(string text)
    {
        var package = new DataPackage();
        package.SetText(text);
        Clipboard.SetContent(package);
    }

    internal static async Task<bool> ConfirmAsync(
        XamlRoot? xamlRoot,
        string title,
        string? content,
        string primaryButtonText,
        string closeButtonText = "Cancel")
    {
        if (s_dialogOpen || xamlRoot is null)
        {
            return false;
        }

        s_dialogOpen = true;
        try
        {
            var dialog = new ContentDialog
            {
                Title = title,
                Content = content,
                PrimaryButtonText = primaryButtonText,
                CloseButtonText = closeButtonText,
                XamlRoot = xamlRoot,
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
            s_dialogOpen = false;
        }
    }

    internal static async void Observe(Task task, [CallerMemberName] string? caller = null)
    {
        try
        {
            await task;
        }
        catch (Exception exception) when (exception is OperationCanceledException
            or ObjectDisposedException
            or ApiException
            or HttpRequestException
            or IOException
            or WebSocketException
            or COMException)
        {
            System.Diagnostics.Debug.WriteLine($"Ignored background exception in {caller}: {exception.GetType().Name}");
        }
    }

    private static string ReadAppVersion()
    {
        var rawVersion = typeof(AppHost).Assembly
            .GetCustomAttribute<AssemblyInformationalVersionAttribute>()
            ?.InformationalVersion
            ?? "7.2.1";
        return rawVersion.Split('+', 2)[0];
    }

    internal static void WriteFrame(Image image, EmoteFrame frame)
    {
        if (frame.Width <= 0 || frame.Height <= 0 || frame.Bgra.IsEmpty)
        {
            return;
        }

        if (image.Source is WriteableBitmap existing
            && existing.PixelWidth == frame.Width
            && existing.PixelHeight == frame.Height)
        {
            using (var existingStream = existing.PixelBuffer.AsStream())
            {
                existingStream.Write(frame.Bgra.Span);
            }

            existing.Invalidate();
            return;
        }

        var bitmap = new WriteableBitmap(frame.Width, frame.Height);
        using (var stream = bitmap.PixelBuffer.AsStream())
        {
            stream.Write(frame.Bgra.Span);
        }

        image.Source = bitmap;
    }
}

/// <summary>The signed-in app's clients and caches.</summary>
public sealed class AppRuntime : IDisposable
{
    private readonly SocketsHttpHandler _handler;

    /// <summary>Creates the runtime clients and caches for <paramref name="configuration"/>.</summary>
    /// <param name="configuration">The deployment this build talks to.</param>
    public AppRuntime(AppConfiguration configuration)
    {
        Configuration = configuration;
        _handler = new SocketsHttpHandler
        {
            AutomaticDecompression = DecompressionMethods.All,
            PooledConnectionIdleTimeout = TimeSpan.FromMinutes(2),
            ConnectTimeout = TimeSpan.FromSeconds(10),
        };
        Http = new HttpClient(_handler, disposeHandler: false)
        {
            Timeout = TimeSpan.FromSeconds(30),
        };
        Http.DefaultRequestHeaders.UserAgent.Add(new ProductInfoHeaderValue("Botge-Windows", AppHost.AppVersion));

        var oauth = new DiscordOAuth(configuration.DiscordApplicationId, new Uri("http://127.0.0.1/callback"));
        Session = new AuthSession(oauth, Http, new DpapiSecretStore());
        Api = new BotgeApi(configuration.ApiBaseUrl, Session, Http);
        Discovery = new SevenTvDiscovery(Http);
        Browser = new SystemBrowser();
        ImageCache = new EmoteImageCache();
        FrameLoader = new EmoteFrameLoader(Http, ImageCache);
        Snapshots = new SnapshotCache();
    }

    /// <summary>The deployment this build talks to.</summary>
    public AppConfiguration Configuration { get; }

    /// <summary>Discord tokens.</summary>
    public AuthSession Session { get; }

    /// <summary>The bearer API.</summary>
    public BotgeApi Api { get; }

    /// <summary>7TV search.</summary>
    public SevenTvDiscovery Discovery { get; }

    /// <summary>Opens Discord.</summary>
    public IBrowser Browser { get; }

    /// <summary>Shared HTTP client.</summary>
    public HttpClient Http { get; }

    /// <summary>Bounded decoded emote frame cache.</summary>
    public EmoteImageCache ImageCache { get; }

    /// <summary>Shared emote image downloader, decoder, and cache loader.</summary>
    public EmoteFrameLoader FrameLoader { get; }

    /// <summary>On-disk guild and catalog snapshot cache.</summary>
    public SnapshotCache Snapshots { get; }

    /// <summary>Disposes owned HTTP and auth resources.</summary>
    public void Dispose()
    {
        FrameLoader.Dispose();
        Session.Dispose();
        Http.Dispose();
        _handler.Dispose();
    }
}

internal sealed class EmoteAnimator(UISettings uiSettings)
{
    private readonly Dictionary<Image, AnimatedTarget> _targets = [];
    private readonly List<Image> _stale = [];
    private bool _active = true;
    private bool _loaded = true;
    private bool _hooked;

    public void SetLoaded(bool loaded)
    {
        _loaded = loaded;
        SyncLoop();
    }

    public void SetActive(bool active)
    {
        _active = active;
        SyncLoop();
    }

    public void Start(Image image, IReadOnlyList<EmoteFrame> frames)
    {
        if (frames.Count < 2)
        {
            Stop(image);
            return;
        }

        var clock = new EmoteFrameClock();
        clock.Reset(Stopwatch.GetTimestamp(), frames[0].DurationMilliseconds, Stopwatch.Frequency);
        _targets[image] = new AnimatedTarget(frames, clock);
        SyncLoop();
    }

    public void Stop(Image image)
    {
        _ = _targets.Remove(image);
        if (_targets.Count == 0)
        {
            Unhook();
        }
    }

    public void Clear()
    {
        _targets.Clear();
        _stale.Clear();
        Unhook();
    }

    private void SyncLoop()
    {
        if (_active && _loaded && uiSettings.AnimationsEnabled && _targets.Count > 0)
        {
            if (!_hooked)
            {
                var now = Stopwatch.GetTimestamp();
                foreach (var target in _targets.Values)
                {
                    target.Clock.Reschedule(now, target.Frames, Stopwatch.Frequency);
                }

                CompositionTarget.Rendering += OnRendering;
                _hooked = true;
            }
        }
        else
        {
            Unhook();
        }
    }

    private void Unhook()
    {
        if (_hooked)
        {
            CompositionTarget.Rendering -= OnRendering;
            _hooked = false;
        }
    }

    private void OnRendering(object? sender, object args)
    {
        if (!_active || !_loaded || !uiSettings.AnimationsEnabled || _targets.Count == 0)
        {
            Unhook();
            return;
        }

        var now = Stopwatch.GetTimestamp();
        _stale.Clear();
        foreach (var (image, target) in _targets)
        {
            if (!image.IsLoaded)
            {
                _stale.Add(image);
                continue;
            }

            if (target.Clock.Advance(now, target.Frames, Stopwatch.Frequency))
            {
                AppHost.WriteFrame(image, target.Frames[target.Clock.Index]);
            }
        }

        foreach (var stale in _stale)
        {
            _ = _targets.Remove(stale);
        }

        _stale.Clear();
        if (_targets.Count == 0)
        {
            Unhook();
        }
    }

    private sealed record AnimatedTarget(IReadOnlyList<EmoteFrame> Frames, EmoteFrameClock Clock);
}
