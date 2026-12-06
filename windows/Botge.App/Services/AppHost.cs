using System.Net;
using Microsoft.UI.Xaml;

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

    private static AppRuntime CreateRuntime(AppConfiguration configuration)
    {
        var http = new HttpClient(new SocketsHttpHandler { AutomaticDecompression = DecompressionMethods.All });
        var oauth = new DiscordOAuth(configuration.DiscordApplicationId, new Uri("http://127.0.0.1/callback"));
        var session = new AuthSession(oauth, http, new PasswordVaultStore());
        var api = new BotgeApi(configuration.ApiBaseUrl, session, http);
        return new AppRuntime(configuration, session, api, new SevenTvDiscovery(http), new SystemBrowser());
    }
}

/// <summary>The signed-in app's clients.</summary>
/// <param name="Configuration">The deployment this build talks to.</param>
/// <param name="Session">Discord tokens.</param>
/// <param name="Api">The bearer API.</param>
/// <param name="Discovery">7TV search.</param>
/// <param name="Browser">Opens Discord.</param>
public sealed record AppRuntime(
    AppConfiguration Configuration,
    AuthSession Session,
    BotgeApi Api,
    SevenTvDiscovery Discovery,
    IBrowser Browser);
