using System.Net;
using Xunit;

namespace Botge.Core.Tests;

public sealed class LoginTests
{
    [Fact]
    public async Task BrowserLoginStoresTokens()
    {
        var browser = new RecordingBrowser();
        var handler = new ScriptedHandler();
        handler.Enqueue(200, """{"access_token":"a","expires_in":3600,"token_type":"Bearer","scope":"identify","refresh_token":"r"}""");
        using var session = Session(handler);
        var signing = LoginCoordinator.SignInAsync(session, "12345678901234567", null, browser);
        var authorize = await browser.Opened.WaitAsync(TimeSpan.FromSeconds(5));
        var redirect = Query(authorize, "redirect_uri");
        var state = Query(authorize, "state");
        using var client = new HttpClient();
        using var ignored = await client.GetAsync(new Uri(new Uri(redirect), "/nope"));
        Assert.Equal(HttpStatusCode.NotFound, ignored.StatusCode);
        using var wrong = await client.GetAsync(new Uri(redirect + "?code=nope&state=wrong"));
        Assert.Equal(HttpStatusCode.BadRequest, wrong.StatusCode);
        using var response = await client.GetAsync(new Uri(redirect + "?code=abc&state=" + Uri.EscapeDataString(state)));
        Assert.Equal("no-store", response.Headers.CacheControl?.ToString());
        Assert.Equal(HttpStatusCode.OK, response.StatusCode);
        Assert.Contains("close this window", await response.Content.ReadAsStringAsync(), StringComparison.Ordinal);
        await signing;
        Assert.Equal("a", await session.AccessTokenAsync());
    }

    [Fact]
    public async Task CancellingTheWaitSignsNobodyIn()
    {
        using var cancellation = new CancellationTokenSource();
        await cancellation.CancelAsync();
        using var session = Session(new ScriptedHandler());
        var error = await Assert.ThrowsAsync<LoginException>(() =>
            LoginCoordinator.SignInAsync(session, "12345678901234567", null, new RecordingBrowser(), cancellation.Token));
        Assert.Equal(LoginFailure.Cancelled, error.Failure);
        Assert.False(session.IsSignedIn);
    }

    [Fact]
    public void LocalFileNamesTheMissingValue()
    {
        var directory = Directory.CreateTempSubdirectory("botge-windows-");
        try
        {
            var missing = Assert.Throws<ConfigurationException>(() => LocalConfiguration.Load(directory.FullName, false));
            Assert.Equal(ConfigurationFailure.MissingApiBaseUrl, missing.Failure);
            File.WriteAllText(
                Path.Join(directory.FullName, LocalConfiguration.FileName),
                """{"apiBaseUrl":"https://botge.example.com/app/v1","discordApplicationId":"123456789012345678","redirectPort":4317}""");
            var configuration = LocalConfiguration.Load(directory.FullName, false);
            Assert.Equal(4317, configuration.RedirectPort);
            Assert.Equal("123456789012345678", configuration.DiscordApplicationId);
            File.WriteAllText(Path.Join(directory.FullName, LocalConfiguration.FileName), "{");
            Assert.Equal(
                ConfigurationFailure.InvalidApiBaseUrl,
                Assert.Throws<ConfigurationException>(() => LocalConfiguration.Load(directory.FullName, false)).Failure);
            File.WriteAllText(
                Path.Join(directory.FullName, LocalConfiguration.FileName),
                """{"apiBaseUrl":"https://botge.example.com/app/v1","discordApplicationId":"123456789012345678","redirectPort":"4317"}""");
            Assert.Equal(4317, LocalConfiguration.Load(directory.FullName, false).RedirectPort);
            File.WriteAllText(
                Path.Join(directory.FullName, LocalConfiguration.FileName),
                """{"apiBaseUrl":"https://botge.example.com/app/v1","discordApplicationId":"123456789012345678","redirectPort":null}""");
            Assert.Null(LocalConfiguration.Load(directory.FullName, false).RedirectPort);
        }
        finally
        {
            directory.Delete(recursive: true);
        }
    }

    [Fact]
    public async Task ProtocolLoginStoresTokensAndHandlesCancellationAndMismatches()
    {
        var redirect = DiscordOAuth.ProtocolRedirectUri("1501941589944172684");
        Assert.Equal("discord-1501941589944172684:/authorize/callback", redirect.AbsoluteUri);

        var broker = new ProtocolCallbackBroker();
        Assert.False(broker.TryDeliver(new Uri("discord-1501941589944172684:/authorize/callback?code=x&state=idle")));

        var staleWait = broker.WaitAsync("first-state");
        var freshWait = broker.WaitAsync("second-state");
        _ = await Assert.ThrowsAnyAsync<OperationCanceledException>(() => staleWait);
        Assert.False(broker.TryDeliver(new Uri("discord-1501941589944172684:/authorize/callback?code=x&state=wrong")));
        Assert.True(broker.TryDeliver(new Uri("discord-1501941589944172684:/authorize/callback?code=ok&state=second-state")));
        Assert.Equal("ok", Query(await freshWait, "code"));

        var browser = new RecordingBrowser();
        var handler = new ScriptedHandler();
        handler.Enqueue(200, """{"access_token":"proto-token","expires_in":3600,"token_type":"Bearer","scope":"identify","refresh_token":"proto-refresh"}""");
        using var session = Session(handler);
        var signing = LoginCoordinator.SignInWithProtocolAsync(session, "1501941589944172684", broker, browser);
        var authorize = await browser.Opened.WaitAsync(TimeSpan.FromSeconds(5));
        Assert.Equal("discord-1501941589944172684:/authorize/callback", Query(authorize, "redirect_uri"));
        var state = Query(authorize, "state");
        Assert.True(broker.TryDeliver(new Uri($"discord-1501941589944172684:/authorize/callback?code=abc&state={Uri.EscapeDataString(state)}")));
        await signing;
        Assert.Equal("proto-token", await session.AccessTokenAsync());

        using var cancellation = new CancellationTokenSource();
        await cancellation.CancelAsync();
        using var cancelledSession = Session(new ScriptedHandler());
        var error = await Assert.ThrowsAsync<LoginException>(() =>
            LoginCoordinator.SignInWithProtocolAsync(cancelledSession, "1501941589944172684", broker, new RecordingBrowser(), cancellation.Token));
        Assert.Equal(LoginFailure.Cancelled, error.Failure);
        Assert.False(cancelledSession.IsSignedIn);
    }

    private static AuthSession Session(ScriptedHandler handler) =>
        new(
            new DiscordOAuth("12345678901234567", new Uri("http://127.0.0.1:1/callback")),
            new HttpClient(handler),
            new MemorySecretStore());

    private static string Query(Uri url, string name)
    {
        foreach (var split in url.Query.TrimStart('?')
            .Split('&', StringSplitOptions.RemoveEmptyEntries)
            .Select(static part => part.Split('=', 2)))
        {
            if (Uri.UnescapeDataString(split[0]) == name)
            {
                return Uri.UnescapeDataString(split.Length == 2 ? split[1] : "");
            }
        }

        throw new InvalidOperationException(name);
    }

    private sealed class RecordingBrowser : IBrowser
    {
        private readonly TaskCompletionSource<Uri> _opened = new(TaskCreationOptions.RunContinuationsAsynchronously);

        public Task<Uri> Opened => _opened.Task;

        public void Open(Uri url) => _opened.TrySetResult(url);
    }
}
