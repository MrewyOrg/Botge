using System.Net.Http.Headers;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;
using Ffi = uniffi.botge_client_uniffi;

namespace Botge.Auth;

/// <summary>Stores Discord tokens between runs.</summary>
public interface ISecretStore
{
    /// <summary>Reads the saved secret, or <see langword="null"/> when none is stored.</summary>
    /// <param name="key">The secret name.</param>
    /// <returns>The secret bytes.</returns>
    public byte[]? Read(string key);

    /// <summary>Replaces the saved secret.</summary>
    /// <param name="key">The secret name.</param>
    /// <param name="value">The secret bytes.</param>
    public void Write(string key, byte[] value);

    /// <summary>Removes the saved secret; removing a missing secret succeeds.</summary>
    /// <param name="key">The secret name.</param>
    /// <exception cref="IOException">The saved secret could not be removed.</exception>
    public void Delete(string key);
}

/// <summary>An in-memory secret store for tests.</summary>
public sealed class MemorySecretStore : ISecretStore
{
    private readonly Dictionary<string, byte[]> _values = [];

    /// <inheritdoc />
    public byte[]? Read(string key) => _values.TryGetValue(key, out var value) ? value : null;

    /// <inheritdoc />
    public void Write(string key, byte[] value) => _values[key] = value;

    /// <inheritdoc />
    public void Delete(string key) => _values.Remove(key);
}

/// <summary>The session cannot provide a token without a new login.</summary>
public sealed class SignedOutException : Exception
{
    /// <summary>Creates the exception.</summary>
    public SignedOutException()
        : base("Sign in again.")
    {
    }
}

/// <summary>Owns the signed-in user's Discord tokens.</summary>
public sealed class AuthSession : IDisposable
{
    /// <summary>The secret-store key holding the tokens.</summary>
    public const string TokenKey = "discord.tokens";

    private readonly DiscordOAuth _oauth;
    private readonly HttpClient _http;
    private readonly ISecretStore _store;
    private readonly TimeProvider _clock;
    private readonly SemaphoreSlim _gate = new(1, 1);
    private readonly Lock _disposeGate = new();
    private readonly Ffi.AuthSessionHandle _reducer = new(30);
    private volatile OAuthTokens? _tokens;
    private Task<OAuthTokens>? _renewal;
    private bool _disposed;
    private bool _renewing;

    /// <summary>Creates a session and restores tokens saved by an earlier run.</summary>
    /// <param name="oauth">Builds Discord token requests.</param>
    /// <param name="http">Sends requests to Discord. The token URL is absolute on each request.</param>
    /// <param name="store">Persists tokens.</param>
    /// <param name="clock">The clock. Tests fix it.</param>
    public AuthSession(DiscordOAuth oauth, HttpClient http, ISecretStore store, TimeProvider? clock = null)
    {
        _oauth = oauth;
        _http = http;
        _store = store;
        _clock = clock ?? TimeProvider.System;
        _tokens = ReadStored();
        if (_tokens is not null)
        {
            _reducer.SignIn(CoreBridge.ToFfi(_tokens));
        }
    }

    /// <summary>Whether tokens are available.</summary>
    public bool IsSignedIn => _reducer.IsSignedIn();

    /// <summary>Releases the renewal gate.</summary>
    public void Dispose()
    {
        bool disposeNow;
        lock (_disposeGate)
        {
            if (_disposed)
            {
                return;
            }

            _disposed = true;
            disposeNow = !_renewing;
        }

        if (disposeNow)
        {
            _gate.Dispose();
            _reducer.Dispose();
        }
    }

    /// <summary>Exchanges an authorization code and saves the tokens.</summary>
    /// <param name="code">The authorization code.</param>
    /// <param name="pkce">The pair whose challenge started the login.</param>
    /// <param name="cancellationToken">Cancels the exchange.</param>
    /// <returns>A task that completes when the tokens are saved.</returns>
    public Task SignInAsync(string code, Pkce pkce, CancellationToken cancellationToken = default) =>
        SignInAsync(_oauth, code, pkce, cancellationToken);

    /// <summary>Exchanges an authorization code from a redirect this session was not constructed with.</summary>
    /// <param name="oauth">The client whose redirect received the code.</param>
    /// <param name="code">The authorization code.</param>
    /// <param name="pkce">The pair whose challenge started the login.</param>
    /// <param name="cancellationToken">Cancels the exchange.</param>
    /// <returns>A task that completes when the tokens are saved.</returns>
    public async Task SignInAsync(DiscordOAuth oauth, string code, Pkce pkce, CancellationToken cancellationToken = default)
    {
        var tokens = await ExchangeAsync(DiscordOAuth.TokenUrl, oauth.TokenBody(code, pkce), cancellationToken)
            .ConfigureAwait(false);
        await _gate.WaitAsync(CancellationToken.None).ConfigureAwait(false);
        try
        {
            _reducer.SignIn(CoreBridge.ToFfi(tokens));
            Save(tokens);
        }
        finally
        {
            _ = _gate.Release();
        }
    }

    /// <summary>Returns an access token that is valid for at least 30 more seconds.</summary>
    /// <param name="cancellationToken">Cancels the renewal.</param>
    /// <returns>The access token.</returns>
    /// <exception cref="SignedOutException">No usable token remains.</exception>
    public async Task<string> AccessTokenAsync(CancellationToken cancellationToken = default)
    {
        var current = _tokens ?? throw new SignedOutException();
        if (!current.IsExpiring(_clock.GetUtcNow()))
        {
            return current.AccessToken;
        }

        var renewed = await RenewAsync(current.AccessToken, cancellationToken).ConfigureAwait(false);
        return renewed.AccessToken;
    }

    /// <summary>Renews the tokens even when they look valid.</summary>
    /// <param name="cancellationToken">Cancels the renewal.</param>
    /// <returns>The renewed tokens.</returns>
    /// <exception cref="SignedOutException">Discord rejected the refresh token.</exception>
    public Task<OAuthTokens> RenewAsync(CancellationToken cancellationToken = default) =>
        RenewAsync(failedAccessToken: null, cancellationToken);

    /// <summary>Renews the tokens when the current access token still matches <paramref name="failedAccessToken"/>.</summary>
    /// <param name="failedAccessToken">The rejected access token, or <see langword="null"/> to force renewal.</param>
    /// <param name="cancellationToken">Cancels waiting for the renewal.</param>
    /// <returns>The current or renewed tokens.</returns>
    /// <exception cref="SignedOutException">Discord rejected the refresh token.</exception>
    public async Task<OAuthTokens> RenewAsync(
        string? failedAccessToken,
        CancellationToken cancellationToken = default)
    {
        Task<OAuthTokens> task;
        await _gate.WaitAsync(cancellationToken).ConfigureAwait(false);
        try
        {
            if (_tokens is { } existing
                && failedAccessToken is not null
                && existing.AccessToken != failedAccessToken
                && !existing.IsExpiring(_clock.GetUtcNow()))
            {
                return existing;
            }

            if (_renewal is not null)
            {
                task = _renewal;
            }
            else if (_reducer.ForceRefresh() is Ffi.EnsureTokenOutcome.StartRefresh start)
            {
                lock (_disposeGate)
                {
                    ObjectDisposedException.ThrowIf(_disposed, this);
                    _renewing = true;
                }

                task = CompleteRenewalAsync(start.RefreshToken, start.Epoch);
                _renewal = task;
            }
            else
            {
                Discard();
                throw new SignedOutException();
            }
        }
        finally
        {
            _ = _gate.Release();
        }

        return await task.WaitAsync(cancellationToken).ConfigureAwait(false);
    }

    private async Task<OAuthTokens> CompleteRenewalAsync(string refresh, ulong epoch)
    {
        try
        {
            OAuthTokens renewed;
            try
            {
                renewed = await ExchangeAsync(DiscordOAuth.TokenUrl, _oauth.RefreshBody(refresh), CancellationToken.None)
                    .ConfigureAwait(false);
            }
            catch (LoginException exception) when (exception.Failure == LoginFailure.Rejected)
            {
                await _gate.WaitAsync(CancellationToken.None).ConfigureAwait(false);
                try
                {
                    if (_reducer.FailRefresh(epoch, rejected: true))
                    {
                        Discard();
                    }
                }
                finally
                {
                    _ = _gate.Release();
                }

                throw new SignedOutException();
            }
            catch
            {
                await _gate.WaitAsync(CancellationToken.None).ConfigureAwait(false);
                try
                {
                    _ = _reducer.FailRefresh(epoch, rejected: false);
                }
                finally
                {
                    _ = _gate.Release();
                }

                throw;
            }

            await _gate.WaitAsync(CancellationToken.None).ConfigureAwait(false);
            try
            {
                if (_reducer.CompleteRefresh(epoch, CoreBridge.ToFfi(renewed)) is null)
                {
                    throw new SignedOutException();
                }

                // Discord may rotate the refresh token, so the renewed pair is used even when saving
                // it fails: the next call then sends it instead of the spent refresh token.
                _tokens = renewed;
                Save(renewed);
                return renewed;
            }
            finally
            {
                _ = _gate.Release();
            }
        }
        finally
        {
            await FinishRenewalAsync().ConfigureAwait(false);
        }
    }

    private async Task FinishRenewalAsync()
    {
        await _gate.WaitAsync(CancellationToken.None).ConfigureAwait(false);
        try
        {
            _renewal = null;
        }
        finally
        {
            _ = _gate.Release();
        }

        bool disposeNow;
        lock (_disposeGate)
        {
            _renewing = false;
            disposeNow = _disposed;
        }

        if (disposeNow)
        {
            _gate.Dispose();
            _reducer.Dispose();
        }
    }

    /// <summary>Deletes the saved tokens, then revokes the access token when possible.</summary>
    /// <remarks>
    /// The saved tokens are deleted before the session forgets them, so a failed delete leaves the
    /// user signed in, now and on the next launch, instead of signing them back in later.
    /// </remarks>
    /// <param name="cancellationToken">Cancels the revocation.</param>
    /// <returns>A task that completes after the local tokens are gone.</returns>
    /// <exception cref="IOException">The saved tokens could not be deleted; nothing is revoked.</exception>
    public async Task SignOutAsync(CancellationToken cancellationToken = default)
    {
        await _gate.WaitAsync(CancellationToken.None).ConfigureAwait(false);
        string? access;
        try
        {
            access = _tokens?.AccessToken;
            SignOutLocally();
        }
        finally
        {
            _ = _gate.Release();
        }

        if (access is null)
        {
            return;
        }

        try
        {
            using var request = Form(DiscordOAuth.RevokeUrl, _oauth.RevokeBody(access));
            using var response = await _http.SendAsync(request, cancellationToken).ConfigureAwait(false);
        }
        catch (HttpRequestException)
        {
            // Logout still clears the device. A failed revocation expires on its own.
        }
        catch (OperationCanceledException) when (!cancellationToken.IsCancellationRequested)
        {
            // Logout still clears the device if revocation timed out.
        }
    }

    private async Task<OAuthTokens> ExchangeAsync(Uri url, string body, CancellationToken cancellationToken)
    {
        try
        {
            using var request = Form(url, body);
            using var response = await _http.SendAsync(request, HttpCompletionOption.ResponseHeadersRead, cancellationToken)
                .ConfigureAwait(false);
            var text = await BoundedHttp.ReadStringAsync(response.Content, BoundedHttp.AuthMaxBytes, cancellationToken)
                .ConfigureAwait(false);
            return DiscordOAuth.Tokens((int)response.StatusCode, text, _clock.GetUtcNow());
        }
        catch (InvalidDataException)
        {
            throw new LoginException(LoginFailure.Malformed);
        }
        catch (HttpRequestException)
        {
            throw new LoginException(LoginFailure.Network);
        }
        catch (IOException)
        {
            throw new LoginException(LoginFailure.Network);
        }
        catch (OperationCanceledException) when (!cancellationToken.IsCancellationRequested)
        {
            throw new LoginException(LoginFailure.Network);
        }
    }

    private void Save(OAuthTokens tokens)
    {
        var jsonBytes = JsonSerializer.SerializeToUtf8Bytes(
            new StoredTokens(tokens.AccessToken, tokens.RefreshToken, tokens.ExpiresAt, tokens.Scope));
        try
        {
            _store.Write(TokenKey, jsonBytes);
        }
        finally
        {
            CryptographicOperations.ZeroMemory(jsonBytes);
        }

        _tokens = tokens;
    }

    private OAuthTokens? ReadStored()
    {
        byte[]? bytes;
        try
        {
            bytes = _store.Read(TokenKey);
        }
        catch (InvalidOperationException)
        {
            return null;
        }

        if (bytes is null)
        {
            return null;
        }

        try
        {
            var stored = JsonSerializer.Deserialize<StoredTokens>(bytes);
            if (stored is null || string.IsNullOrEmpty(stored.AccessToken) || stored.Scope is null)
            {
                DeleteBestEffort();
                return null;
            }

            return new OAuthTokens(stored.AccessToken, stored.RefreshToken, stored.ExpiresAt, stored.Scope);
        }
        catch (JsonException)
        {
            DeleteBestEffort();
            return null;
        }
        finally
        {
            CryptographicOperations.ZeroMemory(bytes);
        }
    }

    /// <summary>Deletes the saved tokens, then forgets them; a failed delete keeps them.</summary>
    private void SignOutLocally()
    {
        _store.Delete(TokenKey);
        _ = _reducer.SignOut();
        _tokens = null;
    }

    /// <summary>Signs out after Discord refused the tokens; tokens left behind are refused again.</summary>
    private void Discard()
    {
        DeleteBestEffort();
        _ = _reducer.SignOut();
        _tokens = null;
    }

    private void DeleteBestEffort()
    {
        try
        {
            _store.Delete(TokenKey);
        }
        catch (IOException)
        {
            // Unusable tokens left in the store are refused again when they are next read or renewed.
        }
    }

    private static HttpRequestMessage Form(Uri url, string body)
    {
        var request = new HttpRequestMessage(HttpMethod.Post, url)
        {
            Content = new StringContent(body, Encoding.UTF8, "application/x-www-form-urlencoded"),
        };
        request.Headers.Accept.Add(new MediaTypeWithQualityHeaderValue("application/json"));
        return request;
    }

    private sealed record StoredTokens(string AccessToken, string? RefreshToken, DateTimeOffset ExpiresAt, string Scope);
}
