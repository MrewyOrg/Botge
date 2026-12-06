using System.Net;
using System.Net.Sockets;

namespace Botge.Auth;

/// <summary>Opens a URL in the operator's browser.</summary>
public interface IBrowser
{
    /// <summary>Opens <paramref name="url"/>.</summary>
    /// <param name="url">The Discord authorization page.</param>
    void Open(Uri url);
}

/// <summary>Accepts one Discord redirect on <c>127.0.0.1</c>.</summary>
public sealed class LoopbackListener : IAsyncDisposable
{
    private readonly HttpListener _listener = new();

    private LoopbackListener(Uri redirectUri)
    {
        RedirectUri = redirectUri;
    }

    /// <summary>The redirect Discord must call, including the bound port.</summary>
    public Uri RedirectUri { get; }

    /// <summary>Binds <c>http://127.0.0.1</c> on <paramref name="port"/>, or on a free port.</summary>
    /// <param name="port">A pinned port, or <see langword="null"/> to ask the system for one.</param>
    /// <returns>A listener waiting for <c>/callback</c>.</returns>
    public static LoopbackListener Start(int? port)
    {
        var bound = port ?? FreePort();
        var redirect = new Uri($"http://127.0.0.1:{bound}/callback");
        var listener = new LoopbackListener(redirect);
        listener._listener.Prefixes.Add($"http://127.0.0.1:{bound}/");
        listener._listener.Start();
        return listener;
    }

    /// <summary>Returns the loopback <c>/callback</c> that carries <paramref name="expectedState"/>.</summary>
    /// <param name="expectedState">The state sent to Discord. Other requests stay ignored.</param>
    /// <param name="cancellationToken">Cancels the wait. The browser can then be closed.</param>
    /// <returns>The callback URL, including the query Discord sent.</returns>
    public async Task<Uri> WaitAsync(string expectedState, CancellationToken cancellationToken = default)
    {
        while (true)
        {
            var context = await _listener.GetContextAsync().WaitAsync(cancellationToken).ConfigureAwait(false);
            var url = context.Request.Url;
            var page = "<!doctype html><title>Botge</title><p>You can close this window.</p>"u8.ToArray();
            context.Response.Headers.Add("Cache-Control", "no-store");
            context.Response.ContentType = "text/html; charset=utf-8";
            context.Response.ContentLength64 = page.Length;
            await context.Response.OutputStream.WriteAsync(page, cancellationToken).ConfigureAwait(false);
            context.Response.Close();
            if (context.Request.IsLocal
                && url is not null
                && url.AbsolutePath.Equals("/callback", StringComparison.OrdinalIgnoreCase)
                && HasState(url, expectedState))
            {
                return url;
            }
        }
    }

    /// <summary>Stops listening.</summary>
    /// <returns>A task that completes when the listener is closed.</returns>
    public ValueTask DisposeAsync()
    {
        _listener.Close();
        return ValueTask.CompletedTask;
    }

    private static bool HasState(Uri url, string expectedState)
    {
        var query = url.Query.TrimStart('?');
        foreach (var part in query.Split('&', StringSplitOptions.RemoveEmptyEntries))
        {
            var split = part.Split('=', 2);
            if (split.Length == 2
                && split[0] == "state"
                && Uri.UnescapeDataString(split[1]) == expectedState)
            {
                return true;
            }
        }

        return false;
    }

    private static int FreePort()
    {
        using var tcp = new TcpListener(IPAddress.Loopback, 0);
        tcp.Start();
        var port = ((IPEndPoint)tcp.LocalEndpoint).Port;
        tcp.Stop();
        return port;
    }
}

/// <summary>Signs in through the system browser and a loopback redirect.</summary>
public static class LoginCoordinator
{
    /// <summary>Opens Discord, waits for the redirect, and stores the tokens.</summary>
    /// <param name="session">The session that stores the tokens.</param>
    /// <param name="applicationId">The Discord application ID.</param>
    /// <param name="redirectPort">A pinned port, or <see langword="null"/> for an ephemeral one.</param>
    /// <param name="browser">Opens the authorization page.</param>
    /// <param name="cancellationToken">Cancels the login. Closing the wait signs nobody in.</param>
    /// <returns>A task that completes when the tokens are saved.</returns>
    /// <exception cref="LoginException">Discord or the redirect failed, or the wait was cancelled.</exception>
    public static async Task SignInAsync(
        AuthSession session,
        string applicationId,
        int? redirectPort,
        IBrowser browser,
        CancellationToken cancellationToken = default)
    {
        LoopbackListener listener;
        try
        {
            listener = LoopbackListener.Start(redirectPort);
        }
        catch (HttpListenerException)
        {
            throw new LoginException(LoginFailure.Network);
        }

        await using (listener.ConfigureAwait(false))
        {
            var oauth = new DiscordOAuth(applicationId, listener.RedirectUri);
            var pkce = Pkce.Create();
            var state = Pkce.Create().Verifier;
            browser.Open(oauth.AuthorizationUrl(pkce, state));
            Uri callback;
            try
            {
                callback = await listener.WaitAsync(state, cancellationToken).ConfigureAwait(false);
            }
            catch (OperationCanceledException)
            {
                throw new LoginException(LoginFailure.Cancelled);
            }

            await session.SignInAsync(oauth, oauth.AuthorizationCode(callback, state), pkce, cancellationToken)
                .ConfigureAwait(false);
        }
    }
}
