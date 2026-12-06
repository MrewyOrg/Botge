using System.Net;
using System.Net.Http.Headers;
using System.Reflection;
using System.Runtime.InteropServices.WindowsRuntime;
using Microsoft.UI.Xaml;
using Microsoft.UI.Xaml.Controls;
using Microsoft.UI.Xaml.Media.Imaging;
using Windows.ApplicationModel.DataTransfer;

namespace Botge.Services;

/// <summary>Wires the window to the core clients.</summary>
public static class AppHost
{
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
            return new MainWindow(CreateRuntime(configuration));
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
        _ => ElementTheme.Default,
    };

    internal static void ApplyWindowIcon(Window window)
    {
        var iconPath = Path.Combine(AppContext.BaseDirectory, "Assets", "Botge.ico");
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

    internal static void WriteFrame(Image image, EmoteFrame frame)
    {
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

    private static AppRuntime CreateRuntime(AppConfiguration configuration)
    {
        SocketsHttpHandler? handler = null;
        HttpClient? http = null;
        AuthSession? session = null;
        try
        {
            handler = new SocketsHttpHandler { AutomaticDecompression = DecompressionMethods.All };
            http = new HttpClient(handler, disposeHandler: true)
            {
                Timeout = TimeSpan.FromSeconds(30),
            };
            handler = null;
            var rawVersion = typeof(AppHost).Assembly
                .GetCustomAttribute<AssemblyInformationalVersionAttribute>()
                ?.InformationalVersion
                ?? "0.1.0";
            var cleanVersion = rawVersion.Split('+', 2)[0];
            http.DefaultRequestHeaders.UserAgent.Add(new ProductInfoHeaderValue("Botge-Windows", cleanVersion));

            var oauth = new DiscordOAuth(configuration.DiscordApplicationId, new Uri("http://127.0.0.1/callback"));
            session = new AuthSession(oauth, http, new DpapiSecretStore());
            var api = new BotgeApi(configuration.ApiBaseUrl, session, http);
            var runtime = new AppRuntime(
                configuration,
                session,
                api,
                new SevenTvDiscovery(http),
                new SystemBrowser(),
                http,
                new EmoteImageCache(),
                new SnapshotCache());
            session = null;
            http = null;
            return runtime;
        }
        finally
        {
            session?.Dispose();
            http?.Dispose();
            handler?.Dispose();
        }
    }
}

/// <summary>The signed-in app's clients and caches.</summary>
/// <param name="Configuration">The deployment this build talks to.</param>
/// <param name="Session">Discord tokens.</param>
/// <param name="Api">The bearer API.</param>
/// <param name="Discovery">7TV search.</param>
/// <param name="Browser">Opens Discord.</param>
/// <param name="Http">Shared HTTP client.</param>
/// <param name="ImageCache">Bounded decoded emote frame cache.</param>
/// <param name="Snapshots">On-disk guild and catalog snapshot cache.</param>
public sealed record AppRuntime(
    AppConfiguration Configuration,
    AuthSession Session,
    BotgeApi Api,
    SevenTvDiscovery Discovery,
    IBrowser Browser,
    HttpClient Http,
    EmoteImageCache ImageCache,
    SnapshotCache Snapshots) : IDisposable
{
    /// <summary>Disposes owned HTTP and auth resources.</summary>
    public void Dispose()
    {
        Session.Dispose();
        Http.Dispose();
    }
}
