/**
 * Discord OAuth2 PKCE (S256) helpers for Chrome MV3 public-client authentication.
 */

import { BotgeApiError } from './api.ts';
import type { OAuthTokens } from './types.ts';

/** Discord OAuth2 authorization endpoint URL. */
const DISCORD_AUTHORIZE_URL = 'https://discord.com/oauth2/authorize' as const;
/** Discord OAuth2 token exchange and refresh endpoint URL. */
const DISCORD_TOKEN_URL = 'https://discord.com/api/v10/oauth2/token' as const;
/** Discord OAuth2 token revocation endpoint URL. */
const DISCORD_REVOKE_URL = 'https://discord.com/api/v10/oauth2/token/revoke' as const;
/** Minimum Discord OAuth2 scope requested by Botge companion clients. */
const DISCORD_OAUTH_SCOPE = 'identify' as const;
/** Early renewal window (seconds) before access token expiration. */
const TOKEN_REFRESH_MARGIN_SECS = 30 as const;

const MAX_EXPIRES_IN_SECS = 365 * 24 * 60 * 60;
const OAUTH_TIMEOUT_MS = 20_000 as const;

/** PKCE S256 verifier, challenge, and CSRF `state` values for a single authorization flow. */
export type PkcePair = Readonly<{ verifier: string; challenge: string; state: string }>;

/** Subset of Web Crypto API used for PKCE generation (injectable for unit tests). */
export type CryptoLike = Readonly<{
  getRandomValues: (array: Readonly<Uint8Array<ArrayBuffer>>) => Uint8Array<ArrayBuffer>;
  subtle: Readonly<{
    digest: (algorithm: string, data: Readonly<BufferSource>) => Promise<ArrayBuffer>;
  }>;
}>;

/** Fetch init options used by OAuth and Botge API calls. */
type FetchInit = Readonly<{
  method?: string;
  headers?: Readonly<Record<string, string>>;
  body?: string;
  redirect?: RequestRedirect;
  signal?: Readonly<AbortSignal>;
}>;

/** Fetch function signature used by OAuth HTTP calls. */
export type FetchLike = (input: string, init?: FetchInit) => Promise<Response>;

/**
 * Encodes arbitrary bytes into unpadded base64url (RFC 4648 Section 5).
 *
 * @param bytes - Raw bytes to encode.
 * @returns URL-safe base64 string without trailing `=` padding.
 */
export function toBase64Url(bytes: ArrayLike<number>): string {
  let binary = '';
  for (const byte of Array.from(bytes)) {
    binary += String.fromCharCode(byte);
  }
  return btoa(binary).replaceAll('+', '-').replaceAll('/', '_').replace(/=+$/u, '');
}

/**
 * Computes the RFC 7636 S256 code challenge for a PKCE verifier.
 *
 * @param verifier - High-entropy code verifier string.
 * @param cryptoApi - Web Crypto implementation.
 * @returns Base64url-encoded SHA-256 digest of the verifier.
 */
export async function computeS256Challenge(
  verifier: string,
  cryptoApi: CryptoLike = globalThis.crypto
): Promise<string> {
  const encoded = new TextEncoder().encode(verifier);
  const digest = await cryptoApi.subtle.digest('SHA-256', encoded);
  return toBase64Url(new Uint8Array(digest));
}

/**
 * Generates a fresh PKCE verifier, S256 challenge, and random OAuth `state` token.
 *
 * @param cryptoApi - Web Crypto implementation.
 * @returns Cryptographically random PKCE pair.
 */
export async function generatePkcePair(
  cryptoApi: CryptoLike = globalThis.crypto
): Promise<PkcePair> {
  const verifierBytes = new Uint8Array(new ArrayBuffer(32));
  const stateBytes = new Uint8Array(new ArrayBuffer(16));
  cryptoApi.getRandomValues(verifierBytes);
  cryptoApi.getRandomValues(stateBytes);
  const verifier = toBase64Url(verifierBytes);
  const state = toBase64Url(stateBytes);
  const challenge = await computeS256Challenge(verifier, cryptoApi);
  return { verifier, challenge, state };
}

/**
 * Compares two strings without short-circuiting on character mismatch.
 *
 * @param left - First string.
 * @param right - Second string.
 * @returns `true` when both strings have identical length and code units.
 */
export function constantTimeEqual(left: string, right: string): boolean {
  if (left.length !== right.length) {
    return false;
  }
  let mismatch = false;
  for (let index = 0; index < left.length; index += 1) {
    if (left.charCodeAt(index) !== right.charCodeAt(index)) {
      mismatch = true;
    }
  }
  return !mismatch;
}

/**
 * Returns `true` when the access token is expired or within `marginSecs` of expiring.
 *
 * @param tokens - Stored OAuth token payload.
 * @param nowSecs - Current Unix timestamp in seconds.
 * @param marginSecs - Renewal lead window in seconds.
 * @returns Whether callers should refresh the token before making a request.
 */
export function isTokenExpiring(
  tokens: OAuthTokens,
  nowSecs: number,
  marginSecs: number = TOKEN_REFRESH_MARGIN_SECS
): boolean {
  return tokens.expiresAt - nowSecs <= marginSecs;
}

/**
 * Builds the Discord OAuth2 PKCE authorization URL.
 *
 * @param clientId - Discord application ID.
 * @param redirectUri - Extension callback URL from `chrome.identity.getRedirectURL`.
 * @param pkce - Generated PKCE challenge and `state`.
 * @param authorizeEndpoint - Optional override for testing.
 * @returns Complete authorization URL string.
 */
export function buildDiscordAuthorizeUrl(
  clientId: string,
  redirectUri: string,
  pkce: PkcePair,
  authorizeEndpoint: string = DISCORD_AUTHORIZE_URL
): string {
  const url = new URL(authorizeEndpoint);
  url.searchParams.set('response_type', 'code');
  url.searchParams.set('client_id', clientId);
  url.searchParams.set('scope', DISCORD_OAUTH_SCOPE);
  url.searchParams.set('redirect_uri', redirectUri);
  url.searchParams.set('code_challenge', pkce.challenge);
  url.searchParams.set('code_challenge_method', 'S256');
  url.searchParams.set('state', pkce.state);
  return url.toString();
}

/**
 * Extracts and validates the authorization code and `state` from Discord's redirect URL.
 *
 * @param redirectUrl - Final URL returned by `chrome.identity.launchWebAuthFlow`.
 * @param expectedState - Random `state` generated before launching the flow.
 * @returns Extracted authorization code.
 */
export function parseOAuthCallbackUrl(redirectUrl: string, expectedState: string): string {
  let parsed: URL;
  try {
    parsed = new URL(redirectUrl);
  } catch (error) {
    throw new Error('Discord returned an invalid redirect URL.', { cause: error });
  }
  const errorParam = parsed.searchParams.get('error');
  if (errorParam !== null && errorParam.length > 0) {
    const description = parsed.searchParams.get('error_description');
    const detail = description !== null && description.length > 0 ? `: ${description}` : '';
    throw new Error(`Discord authorization was denied (${errorParam}${detail}).`);
  }
  const returnedState = parsed.searchParams.get('state');
  if (returnedState === null || !constantTimeEqual(returnedState, expectedState)) {
    throw new Error('OAuth state mismatch. Please retry signing in with Discord.');
  }
  const code = parsed.searchParams.get('code');
  if (code === null || code.length === 0 || code.length > 512) {
    throw new Error('Discord redirect URL did not include a valid authorization code.');
  }
  return code;
}

function parseTokenPayload(raw: unknown, nowSecs: number): OAuthTokens {
  if (typeof raw !== 'object' || raw === null) {
    throw new BotgeApiError('malformed', 'Discord token response was malformed.');
  }
  const record: Readonly<Record<string, unknown>> = Object.fromEntries(Object.entries(raw));
  const accessToken = record['access_token'];
  const refreshToken = record['refresh_token'];
  const expiresIn = record['expires_in'];
  const { scope } = record;
  if (typeof accessToken !== 'string' || accessToken.length === 0) {
    throw new BotgeApiError('malformed', 'Discord token response omitted access_token.');
  }
  if (typeof expiresIn !== 'number' || !Number.isFinite(expiresIn) || expiresIn <= 0) {
    throw new BotgeApiError('malformed', 'Discord token response omitted a valid expires_in.');
  }
  if (refreshToken !== undefined && refreshToken !== null && typeof refreshToken !== 'string') {
    throw new BotgeApiError(
      'malformed',
      'Discord token response included an invalid refresh_token.'
    );
  }
  const clampedLifetime = Math.min(Math.floor(expiresIn), MAX_EXPIRES_IN_SECS);
  const parsedScope = typeof scope === 'string' && scope.length > 0 ? scope : DISCORD_OAUTH_SCOPE;
  return {
    accessToken,
    refreshToken: typeof refreshToken === 'string' && refreshToken.length > 0 ? refreshToken : null,
    expiresAt: nowSecs + clampedLifetime,
    scope: parsedScope
  };
}

async function requestDiscordTokens(
  params: Readonly<Record<string, string>>,
  nowSecs: number,
  fetchFn: FetchLike,
  tokenEndpoint: string
): Promise<OAuthTokens> {
  const body = new URLSearchParams(Object.entries(params));
  let response: Response;
  try {
    response = await fetchFn(tokenEndpoint, {
      method: 'POST',
      headers: {
        'Content-Type': 'application/x-www-form-urlencoded',
        'Accept': 'application/json'
      },
      body: body.toString(),
      redirect: 'error',
      signal: AbortSignal.timeout(OAUTH_TIMEOUT_MS)
    });
  } catch (error) {
    throw new BotgeApiError('network', 'Could not reach Discord OAuth.', { cause: error });
  }
  if (!response.ok) {
    const kind =
      response.status >= 500 ? 'unavailable'
      : response.status === 429 ? 'rate_limited'
      : 'oauth_expired';
    throw new BotgeApiError(kind, `Discord token request failed (HTTP ${response.status}).`);
  }
  let json: unknown;
  try {
    json = await response.json();
  } catch (error) {
    throw new BotgeApiError('malformed', 'Discord returned malformed JSON.', { cause: error });
  }
  return parseTokenPayload(json, nowSecs);
}

/**
 * Exchanges a one-use Discord OAuth2 authorization code using the PKCE verifier.
 *
 * @param options - Exchange parameters and optional test overrides.
 * @returns Issued OAuth2 token bundle.
 */
export async function exchangeAuthorizationCode(
  options: Readonly<{
    clientId: string;
    code: string;
    redirectUri: string;
    verifier: string;
    nowSecs: number;
    fetchFn?: FetchLike;
    tokenEndpoint?: string;
  }>
): Promise<OAuthTokens> {
  return requestDiscordTokens(
    {
      client_id: options.clientId,
      grant_type: 'authorization_code',
      code: options.code,
      redirect_uri: options.redirectUri,
      code_verifier: options.verifier
    },
    options.nowSecs,
    options.fetchFn ?? globalThis.fetch,
    options.tokenEndpoint ?? DISCORD_TOKEN_URL
  );
}

/**
 * Refreshes an expired or expiring Discord OAuth2 access token.
 *
 * @param options - Refresh parameters and optional test overrides.
 * @returns Renewed OAuth2 token bundle.
 */
export async function refreshAccessToken(
  options: Readonly<{
    clientId: string;
    refreshToken: string;
    nowSecs: number;
    fetchFn?: FetchLike;
    tokenEndpoint?: string;
  }>
): Promise<OAuthTokens> {
  return requestDiscordTokens(
    {
      client_id: options.clientId,
      grant_type: 'refresh_token',
      refresh_token: options.refreshToken
    },
    options.nowSecs,
    options.fetchFn ?? globalThis.fetch,
    options.tokenEndpoint ?? DISCORD_TOKEN_URL
  );
}

/**
 * Performs best-effort revocation of a Discord OAuth2 token on sign-out.
 *
 * @param options - Revocation parameters and optional test overrides.
 */
export async function revokeAccessToken(
  options: Readonly<{
    clientId: string;
    token: string;
    fetchFn?: FetchLike;
    revokeEndpoint?: string;
  }>
): Promise<void> {
  const fetchFn = options.fetchFn ?? globalThis.fetch;
  const body = new URLSearchParams([
    ['client_id', options.clientId],
    ['token', options.token]
  ]);
  await fetchFn(options.revokeEndpoint ?? DISCORD_REVOKE_URL, {
    method: 'POST',
    headers: { 'Content-Type': 'application/x-www-form-urlencoded' },
    body: body.toString(),
    redirect: 'error',
    signal: AbortSignal.timeout(OAUTH_TIMEOUT_MS)
  });
}
