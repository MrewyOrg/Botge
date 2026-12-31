/**
 * Discord OAuth2 PKCE (S256) helpers for Chrome MV3 public-client authentication.
 */

import { BotgeApiError } from './api.ts';
import type { OAuthTokens } from './types.ts';
import {
  buildDiscordAuthorizeUrlWasm,
  buildRefreshFormWasm,
  buildRevokeFormWasm,
  buildTokenExchangeFormWasm,
  constantTimeEqualWasm,
  isTokenExpiringWasm,
  parseDiscordTokenResponseWasm,
  toBase64UrlWasm,
  validateOAuthCallbackWasm
} from './wasm-core.ts';

/** Discord OAuth2 authorization endpoint URL. */
const DISCORD_AUTHORIZE_URL = 'https://discord.com/oauth2/authorize' as const;
/** Discord OAuth2 token exchange and refresh endpoint URL. */
const DISCORD_TOKEN_URL = 'https://discord.com/api/v10/oauth2/token' as const;
/** Discord OAuth2 token revocation endpoint URL. */
const DISCORD_REVOKE_URL = 'https://discord.com/api/v10/oauth2/token/revoke' as const;
/** Minimum Discord OAuth2 scope requested by Botge companion clients. */
/** Early renewal window (seconds) before access token expiration. */
const TOKEN_REFRESH_MARGIN_SECS = 30 as const;

const OAUTH_TIMEOUT_MS = 20_000 as const;

/** PKCE S256 verifier, challenge, and CSRF `state` values for a single authorization flow. */
export type PkcePair = Readonly<{ verifier: string; challenge: string; state: string }>;

/** Subset of Web Crypto API used for PKCE generation (injectable for unit tests). */
export type CryptoLike = Readonly<Pick<Crypto, 'getRandomValues'>>
  & Readonly<{ subtle: Readonly<Pick<SubtleCrypto, 'digest'>> }>;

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
  return toBase64UrlWasm(bytes);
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
  return constantTimeEqualWasm(left, right);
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
  return isTokenExpiringWasm(tokens.expiresAt, nowSecs, marginSecs);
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
  return buildDiscordAuthorizeUrlWasm(
    authorizeEndpoint,
    clientId,
    redirectUri,
    pkce.challenge,
    pkce.state
  );
}

/**
 * Extracts and validates the authorization code and `state` from Discord's redirect URL.
 *
 * @param redirectUrl - Final URL returned by `chrome.identity.launchWebAuthFlow`.
 * @param expectedState - Random `state` generated before launching the flow.
 * @returns Extracted authorization code.
 */
export function parseOAuthCallbackUrl(redirectUrl: string, expectedState: string): string {
  return validateOAuthCallbackWasm(redirectUrl, expectedState);
}

async function requestDiscordTokens(
  pairs: readonly (readonly [string, string])[],
  nowSecs: number,
  fetchFn: FetchLike,
  tokenEndpoint: string
): Promise<OAuthTokens> {
  const body = new URLSearchParams(pairs.map(([k, v]): [string, string] => [k, v]));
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
  const bodyText = await response.text();
  const parsed = parseDiscordTokenResponseWasm(response.status, bodyText, nowSecs);
  if (!parsed.ok) {
    throw new BotgeApiError(parsed.kind, parsed.message);
  }
  return parsed.tokens;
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
    buildTokenExchangeFormWasm(
      options.clientId,
      options.code,
      options.redirectUri,
      options.verifier
    ),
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
    buildRefreshFormWasm(options.clientId, options.refreshToken),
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
  const pairs = buildRevokeFormWasm(options.clientId, options.token);
  const body = new URLSearchParams(pairs.map(([k, v]): [string, string] => [k, v]));
  await fetchFn(options.revokeEndpoint ?? DISCORD_REVOKE_URL, {
    method: 'POST',
    headers: { 'Content-Type': 'application/x-www-form-urlencoded' },
    body: body.toString(),
    redirect: 'error',
    signal: AbortSignal.timeout(OAUTH_TIMEOUT_MS)
  });
}
