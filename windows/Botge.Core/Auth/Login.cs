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
    private static readonly byte[] ConfirmationPage =
        "<!doctype html><title>Botge</title><p>Signed in to Botge. You can close this window.</p>"u8.ToArray();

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
            var contextTask = _listener.GetContextAsync();
            _ = contextTask.ContinueWith(
                static task => _ = task.Exception,
                CancellationToken.None,
                TaskContinuationOptions.OnlyOnFaulted | TaskContinuationOptions.ExecuteSynchronously,
                TaskScheduler.Default);
            var context = await contextTask.WaitAsync(cancellationToken).ConfigureAwait(false);
            var url = context.Request.Url;
            var matchesCallback = context.Request.IsLocal
                && url is not null
                && url.AbsolutePath.Equals("/callback", StringComparison.OrdinalIgnoreCase);
            var accepted = matchesCallback && HasState(url!, expectedState);
            try
            {
                if (accepted)
                {
                    context.Response.StatusCode = 200;
                    context.Response.Headers.Add("Cache-Control", "no-store");
                    context.Response.ContentType = "text/html; charset=utf-8";
                    context.Response.ContentLength64 = ConfirmationPage.Length;
                    await context.Response.OutputStream.WriteAsync(ConfirmationPage, cancellationToken).ConfigureAwait(false);
                }
                else
                {
                    context.Response.StatusCode = matchesCallback ? 400 : 404;
                }

                context.Response.Close();
            }
            catch (HttpListenerException)
            {
                // The browser tab may close before reading the reply.
            }

            if (accepted)
            {
                return url!;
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

    internal static bool HasState(Uri url, string expectedState)
    {
        var query = url.Query.TrimStart('?');
        foreach (var rawState in query.Split('&', StringSplitOptions.RemoveEmptyEntries)
            .Select(static part => part.Split('=', 2))
            .Where(static split => split.Length == 2 && split[0] == "state")
            .Select(static split => split[1]))
        {
            try
            {
                if (DiscordOAuth.FixedTimeEquals(Uri.UnescapeDataString(rawState), expectedState))
                {
                    return true;
                }
            }
            catch (UriFormatException)
            {
                return false;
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

/// <summary>Coordinates a single in-flight custom-scheme OAuth callback from protocol activation.</summary>
public sealed class ProtocolCallbackBroker
{
    private readonly Lock _gate = new();
    private PendingWait? _pending;

    /// <summary>Waits for a protocol callback carrying <paramref name="expectedState"/>.</summary>
    /// <param name="expectedState">The state sent to Discord.</param>
    /// <param name="cancellationToken">Cancels the wait.</param>
    /// <returns>The delivered callback URI.</returns>
    public Task<Uri> WaitAsync(string expectedState, CancellationToken cancellationToken = default)
    {
        var completion = new TaskCompletionSource<Uri>(TaskCreationOptions.RunContinuationsAsynchronously);
        var pending = new PendingWait(expectedState, completion);
        PendingWait? replaced;
        lock (_gate)
        {
            replaced = _pending;
            _pending = pending;
        }

        if (replaced is not null)
        {
            DisposeRegistration(replaced.Registration);
            replaced.Completion.TrySetCanceled(CancellationToken.None);
        }

        if (cancellationToken.CanBeCanceled)
        {
            var registration = cancellationToken.Register(static state =>
            {
                var (broker, target, token) = ((ProtocolCallbackBroker, PendingWait, CancellationToken))state!;
                var removed = false;
                lock (broker._gate)
                {
                    if (ReferenceEquals(broker._pending, target))
                    {
                        broker._pending = null;
                        removed = true;
                    }
                }

                if (removed)
                {
                    _ = target.Completion.TrySetCanceled(token);
                }
            }, (this, pending, cancellationToken));

            var cancelImmediately = false;
            lock (_gate)
            {
                if (ReferenceEquals(_pending, pending))
                {
                    pending.Registration = registration;
                }
                else
                {
                    cancelImmediately = true;
                }
            }

            if (cancelImmediately)
            {
                DisposeRegistration(registration);
            }
        }

        return completion.Task;
    }

    /// <summary>Delivers <paramref name="callback"/> if a waiter with a matching state is active.</summary>
    /// <param name="callback">The protocol URI passed to the app.</param>
    /// <returns><see langword="true"/> when the callback matched the active waiter; otherwise <see langword="false"/>.</returns>
    public bool TryDeliver(Uri callback)
    {
        PendingWait target;
        lock (_gate)
        {
            if (_pending is { State: var expectedState } current
                && LoopbackListener.HasState(callback, expectedState))
            {
                _pending = null;
                target = current;
            }
            else
            {
                return false;
            }
        }

        DisposeRegistration(target.Registration);
        return target.Completion.TrySetResult(callback);
    }

    private static void DisposeRegistration(CancellationTokenRegistration registration) =>
        registration.Dispose();

    private sealed class PendingWait(string state, TaskCompletionSource<Uri> completion)
    {
        public string State { get; } = state;
        public TaskCompletionSource<Uri> Completion { get; } = completion;
        public CancellationTokenRegistration Registration { get; set; }
    }
}

/// <summary>Signs in through the system browser and a loopback or protocol redirect.</summary>
public static class LoginCoordinator
{
    /// <summary>Default wait before an interactive sign-in times out.</summary>
    public static readonly TimeSpan DefaultTimeout = TimeSpan.FromMinutes(5);

    /// <summary>Opens Discord, waits for the redirect, and stores the tokens.</summary>
    /// <param name="session">The session that stores the tokens.</param>
    /// <param name="applicationId">The Discord application ID.</param>
    /// <param name="redirectPort">A pinned port, or <see langword="null"/> for an ephemeral one.</param>
    /// <param name="browser">Opens the authorization page.</param>
    /// <param name="cancellationToken">Cancels the login. Closing the wait signs nobody in.</param>
    /// <returns>A task that completes when the tokens are saved.</returns>
    /// <exception cref="LoginException">Discord or the redirect failed, or the wait was cancelled.</exception>
    public static Task SignInAsync(
        AuthSession session,
        string applicationId,
        int? redirectPort,
        IBrowser browser,
        CancellationToken cancellationToken = default) =>
        SignInAsync(session, applicationId, redirectPort, browser, DefaultTimeout, cancellationToken);

    /// <summary>Opens Discord, waits for the redirect up to <paramref name="timeout"/>, and stores the tokens.</summary>
    /// <param name="session">The session that stores the tokens.</param>
    /// <param name="applicationId">The Discord application ID.</param>
    /// <param name="redirectPort">A pinned port, or <see langword="null"/> for an ephemeral one.</param>
    /// <param name="browser">Opens the authorization page.</param>
    /// <param name="timeout">Maximum duration to wait for the callback before cancelling.</param>
    /// <param name="cancellationToken">Cancels the login. Closing the wait signs nobody in.</param>
    /// <returns>A task that completes when the tokens are saved.</returns>
    /// <exception cref="LoginException">Discord or the redirect failed, or the wait was cancelled or timed out.</exception>
    public static async Task SignInAsync(
        AuthSession session,
        string applicationId,
        int? redirectPort,
        IBrowser browser,
        TimeSpan timeout,
        CancellationToken cancellationToken = default)
    {
        LoopbackListener listener;
        try
        {
            listener = LoopbackListener.Start(redirectPort);
        }
        catch (Exception exception) when (exception is HttpListenerException or SocketException)
        {
            throw new LoginException(LoginFailure.Network);
        }

        await using (listener.ConfigureAwait(false))
        {
            var oauth = new DiscordOAuth(applicationId, listener.RedirectUri);
            var pkce = Pkce.Create();
            var state = Pkce.Token();
            browser.Open(oauth.AuthorizationUrl(pkce, state));
            using var timeoutCts = CancellationTokenSource.CreateLinkedTokenSource(cancellationToken);
            timeoutCts.CancelAfter(timeout);
            try
            {
                var callback = await listener.WaitAsync(state, timeoutCts.Token).ConfigureAwait(false);
                await session.SignInAsync(oauth, oauth.AuthorizationCode(callback, state), pkce, timeoutCts.Token)
                    .ConfigureAwait(false);
            }
            catch (OperationCanceledException)
            {
                throw new LoginException(LoginFailure.Cancelled);
            }
        }
    }

    /// <summary>Opens Discord, waits for a protocol callback via <paramref name="broker"/>, and stores the tokens.</summary>
    /// <param name="session">The session that stores the tokens.</param>
    /// <param name="applicationId">The Discord application ID.</param>
    /// <param name="broker">Receives the <c>discord-&lt;id&gt;:/authorize/callback</c> URI from Windows.</param>
    /// <param name="browser">Opens the authorization page.</param>
    /// <param name="cancellationToken">Cancels the login.</param>
    /// <returns>A task that completes when the tokens are saved.</returns>
    /// <exception cref="LoginException">Discord or the redirect failed, or the wait was cancelled.</exception>
    public static Task SignInWithProtocolAsync(
        AuthSession session,
        string applicationId,
        ProtocolCallbackBroker broker,
        IBrowser browser,
        CancellationToken cancellationToken = default) =>
        SignInWithProtocolAsync(session, applicationId, broker, browser, DefaultTimeout, cancellationToken);

    /// <summary>Opens Discord, waits up to <paramref name="timeout"/> for a protocol callback via <paramref name="broker"/>, and stores the tokens.</summary>
    /// <param name="session">The session that stores the tokens.</param>
    /// <param name="applicationId">The Discord application ID.</param>
    /// <param name="broker">Receives the <c>discord-&lt;id&gt;:/authorize/callback</c> URI from Windows.</param>
    /// <param name="browser">Opens the authorization page.</param>
    /// <param name="timeout">Maximum duration to wait for the callback before cancelling.</param>
    /// <param name="cancellationToken">Cancels the login.</param>
    /// <returns>A task that completes when the tokens are saved.</returns>
    /// <exception cref="LoginException">Discord or the redirect failed, or the wait was cancelled or timed out.</exception>
    public static async Task SignInWithProtocolAsync(
        AuthSession session,
        string applicationId,
        ProtocolCallbackBroker broker,
        IBrowser browser,
        TimeSpan timeout,
        CancellationToken cancellationToken = default)
    {
        var oauth = new DiscordOAuth(applicationId, DiscordOAuth.ProtocolRedirectUri(applicationId));
        var pkce = Pkce.Create();
        var state = Pkce.Token();
        using var timeoutCts = CancellationTokenSource.CreateLinkedTokenSource(cancellationToken);
        timeoutCts.CancelAfter(timeout);
        var waiting = broker.WaitAsync(state, timeoutCts.Token);
        browser.Open(oauth.AuthorizationUrl(pkce, state));
        try
        {
            var callback = await waiting.ConfigureAwait(false);
            await session.SignInAsync(oauth, oauth.AuthorizationCode(callback, state), pkce, timeoutCts.Token)
                .ConfigureAwait(false);
        }
        catch (OperationCanceledException)
        {
            throw new LoginException(LoginFailure.Cancelled);
        }
    }
}
