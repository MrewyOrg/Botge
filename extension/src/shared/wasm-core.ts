/**
 * Typed adapter around the compiled `botge-client-wasm` WebAssembly core for the Chrome extension.
 */

import init, {
  base64url_no_pad,
  build_authorize_url,
  build_discovery_request,
  build_refresh_form,
  build_revoke_form,
  build_token_exchange_form,
  constant_time_eq,
  filter_catalog_emotes,
  initSync,
  is_token_expiring,
  is_valid_bearer_token,
  is_valid_discord_id,
  is_valid_seventv_id,
  map_http_error,
  normalize_api_base_url,
  parse_add_emote_response,
  parse_catalog_page,
  parse_discord_token_response,
  parse_guilds_response,
  parse_remove_emote_response,
  parse_seventv_emote_url,
  parse_seventv_page,
  resolve_cdn_image_url,
  validate_oauth_callback,
  WasmAuthSession,
  WasmCatalogSyncState
} from '../../../crates/botge-client-wasm/pkg/botge_client_wasm.js';
import type {
  AddEmoteResponse,
  ApiErrorKind,
  CatalogEmote,
  CatalogPage,
  DiscoveryEmote,
  DiscoveryMode,
  DiscoveryPage,
  EmoteFilter,
  GuildsResponse,
  OAuthTokens,
  RemoveEmoteResponse,
  SharedGuild
} from './types.ts';

export { WasmAuthSession, WasmCatalogSyncState };

const SERVER_URL_POLICY = 'extension' as const;
const CDN_POLICY = 'preserve_extension' as const;
const CDN_ORIGIN = 'relative_proxy' as const;
const DEFAULT_WASM_FILENAME = 'botge_client_wasm_bg.wasm' as const;

let initialized = false;
let readyPromise: Promise<void> | undefined;

function isRecord(value: unknown): value is Readonly<Record<string, unknown>> {
  return typeof value === 'object' && value !== null && !Array.isArray(value);
}

function asObj(value: unknown): Readonly<Record<string, unknown>> {
  return isRecord(value) ? value : {};
}

function asList(value: unknown): readonly unknown[] {
  return Array.isArray(value) ? value : ([] as const);
}

function readStringArray(
  record: Readonly<Record<string, unknown>>,
  key: string
): readonly string[] {
  return asList(record[key]).filter((item): item is string => typeof item === 'string');
}

function tryInitPrecompiled(): boolean {
  const precompiled: unknown = Reflect.get(globalThis, '__botgeWasmModule');
  if (precompiled instanceof WebAssembly.Module) {
    initSync({ module: precompiled });
    initialized = true;
    return true;
  }
  return false;
}

tryInitPrecompiled();

/**
 * Marks the WebAssembly module as initialized after `initSync` runs in test setup.
 */
export function markWasmInitialized(): void {
  initialized = true;
}

/**
 * Initializes the compiled `botge-client-wasm` module once in extension pages and workers.
 *
 * @param loader - Optional custom initializer override for tests.
 * @returns Promise resolving when the WASM module is ready.
 */
export async function ensureWasmReady(
  loader: (url: string) => Promise<unknown> = async (url): Promise<unknown> =>
    init({ module_or_path: url })
): Promise<void> {
  if (initialized || tryInitPrecompiled()) {
    return;
  }
  readyPromise ??= (async (): Promise<void> => {
    try {
      const url = chrome.runtime.getURL(DEFAULT_WASM_FILENAME);
      await loader(url);
      initialized = true;
    } catch (err: unknown) {
      readyPromise = undefined;
      throw err;
    }
  })();
  await readyPromise;
}

/**
 * Invokes `callback` immediately when WASM is already initialized, or once {@link ensureWasmReady} finishes.
 *
 * @param callback - Startup callback to run after WASM initialization.
 */
export function whenWasmReady(callback: () => void): void {
  if (initialized || tryInitPrecompiled()) {
    callback();
    return;
  }
  void ensureWasmReady().then(callback);
}

/**
 * Resets initialization tracking in unit tests.
 */
export function resetWasmReadyForTest(): void {
  initialized = false;
  readyPromise = undefined;
}

type WasmOutcomeError = Readonly<{ message: string; kind: string | null }>;

function parseOutcomeRaw(
  raw: string
): Readonly<{ ok: true; data: unknown } | { ok: false; error: WasmOutcomeError }> {
  const parsed: unknown = JSON.parse(raw);
  if (isRecord(parsed) && parsed['ok'] === true) {
    return { ok: true, data: parsed['data'] };
  }
  const message =
    isRecord(parsed) && typeof parsed['message'] === 'string' ?
      parsed['message']
    : 'Unexpected WASM core error.';
  const kind = isRecord(parsed) && typeof parsed['kind'] === 'string' ? parsed['kind'] : null;
  return { ok: false, error: { message, kind } };
}

function unwrapOutcome(raw: string): unknown {
  const outcome = parseOutcomeRaw(raw);
  if (outcome.ok) {
    return outcome.data;
  }
  throw new Error(outcome.error.message);
}

/**
 * Validates a 7TV emote or set ID via `botge-client-wasm`.
 *
 * @param id - Candidate 7TV identifier.
 * @returns `true` if `id` is 24 hex chars or 26 alphanumeric chars.
 */
export function isValidSevenTvIdWasm(id: string): boolean {
  return is_valid_seventv_id(id);
}

/**
 * Extracts a validated 7TV emote ID from a `https://7tv.app/emotes/<id>` URL.
 *
 * @param rawUrl - Candidate browser tab URL.
 * @returns Emote ID or `null`.
 */
export function parseSevenTvEmoteUrlWasm(rawUrl: string): string | null {
  return parse_seventv_emote_url(rawUrl) ?? null;
}

/**
 * Validates and normalizes a Botge server URL via `botge-client-wasm`.
 *
 * @param raw - User-entered server URL.
 * @returns Normalized base URL and Chrome host permission origin pattern.
 */
export function normalizeServerUrlWasm(
  raw: string
): Readonly<{ baseUrl: string; originPattern: string }> {
  const outcome = parseOutcomeRaw(normalize_api_base_url(raw, SERVER_URL_POLICY));
  if (!outcome.ok) {
    const msg = outcome.error.message;
    if (msg.includes('required')) {
      throw new Error('Enter your Botge server URL.');
    }
    if (msg.includes('credentials')) {
      throw new Error('Botge server URL must not include embedded credentials.');
    }
    if (msg.includes('query string') || msg.includes('fragment')) {
      throw new Error('Botge server URL must not include query parameters or fragments.');
    }
    if (msg.includes('https://')) {
      throw new Error('Botge server URL must use HTTPS (or HTTP on localhost / 127.0.0.1).');
    }
    throw new Error('Enter a valid Botge server URL (for example https://botge.example.com).');
  }
  const obj = asObj(outcome.data);
  return { baseUrl: String(obj['baseUrl']), originPattern: String(obj['originPattern']) };
}

/**
 * Validates a Discord numeric application snowflake ID via `botge-client-wasm`.
 *
 * @param raw - Candidate application ID.
 * @returns `true` if valid.
 */
export function isValidDiscordClientIdWasm(raw: string): boolean {
  return is_valid_discord_id(raw.trim());
}

/**
 * Validates a bearer token via `botge-client-wasm`.
 *
 * @param raw - Candidate bearer token.
 * @returns `true` if valid.
 */
export function isValidBearerTokenWasm(raw: string): boolean {
  return is_valid_bearer_token(raw);
}

/**
 * Resolves a relative `/7tv-cdn/...` path to an absolute `https://cdn.7tv.app/...` URL.
 *
 * @param path - Relative CDN path.
 * @returns Validated URL or `null`.
 */
export function resolveCdnImageUrlWasm(path: string): string | null {
  const resolved = unwrapOutcome(resolve_cdn_image_url(path, CDN_POLICY, false));
  return typeof resolved === 'string' ? resolved : null;
}

function decodeCatalogEmote(raw: unknown): CatalogEmote {
  const rec = asObj(raw);
  return {
    name: String(rec['name']),
    source: String(rec['source']),
    image: String(rec['image']),
    ...(typeof rec['preview'] === 'string' ? { preview: rec['preview'] } : {}),
    animated: rec['animated'] === true,
    overlaying: rec['overlaying'] === true,
    tags: [...readStringArray(rec, 'tags')],
    added: rec['added'] === true,
    ...(typeof rec['sevenTVId'] === 'string' ? { sevenTVId: rec['sevenTVId'] } : {}),
    ...(typeof rec['composeToken'] === 'string' ? { composeToken: rec['composeToken'] } : {})
  };
}

/**
 * Filters a guild catalog list via `botge-client-wasm`.
 *
 * @param emotes - Full catalog entries.
 * @param filter - Active filter settings.
 * @returns Filtered catalog entries.
 */
export function filterCatalogEmotesWasm(
  emotes: readonly CatalogEmote[],
  filter: EmoteFilter
): readonly CatalogEmote[] {
  const matched = asList(
    unwrapOutcome(
      filter_catalog_emotes(
        JSON.stringify(emotes),
        JSON.stringify({
          query: filter.query,
          tagsInput: filter.tagsInput,
          motion: filter.motion,
          overlay: filter.overlay,
          includeSyntheticTags: false,
          maxTagTerms: null
        })
      )
    )
  );
  return matched.map(decodeCatalogEmote);
}

/**
 * Builds the 7TV v4 GraphQL discovery request payload via `botge-client-wasm`.
 *
 * @param mode - Trending or top ranking.
 * @param page - 1-based page number.
 * @param filter - Search and facet filters.
 * @returns JSON-serializable GraphQL request object.
 */
export function buildSevenTvDiscoveryRequestWasm(
  mode: DiscoveryMode,
  page: number,
  filter: EmoteFilter
): Readonly<Record<string, unknown>> {
  const built = unwrapOutcome(
    build_discovery_request(
      mode,
      page,
      JSON.stringify({
        query: filter.query,
        tagsInput: filter.tagsInput,
        motion: filter.motion,
        overlay: filter.overlay,
        includeSyntheticTags: false,
        maxTagTerms: null
      })
    )
  );
  return asObj(built);
}

function decodeDiscoveryEmote(raw: unknown): DiscoveryEmote {
  const rec = asObj(raw);
  return {
    id: String(rec['id']),
    name: String(rec['name']),
    image: String(rec['image']),
    preview: typeof rec['preview'] === 'string' ? rec['preview'] : null,
    animated: rec['animated'] === true,
    overlay: rec['overlay'] === true,
    tags: [...readStringArray(rec, 'tags')]
  };
}

/**
 * Parses a 7TV v4 GraphQL discovery response via `botge-client-wasm`.
 *
 * @param raw - Parsed JSON response.
 * @returns Validated {@link DiscoveryPage}.
 */
export function parseSevenTvPageWasm(raw: unknown): DiscoveryPage {
  const obj = asObj(unwrapOutcome(parse_seventv_page(JSON.stringify(raw), CDN_ORIGIN)));
  return {
    pageCount: Number(obj['pageCount']),
    emotes: asList(obj['emotes']).map(decodeDiscoveryEmote)
  };
}

function decodeSharedGuild(raw: unknown): SharedGuild {
  const rec = asObj(raw);
  return {
    id: String(rec['id']),
    name: String(rec['name']),
    icon: typeof rec['icon'] === 'string' ? rec['icon'] : null,
    administrator: rec['administrator'] === true
  };
}

/**
 * Parses a `POST /app/v1/guilds` payload via `botge-client-wasm`.
 *
 * @param raw - Parsed JSON payload.
 * @returns Validated {@link GuildsResponse}.
 */
export function parseGuildsResponseWasm(raw: unknown): GuildsResponse {
  const outcome = parseOutcomeRaw(parse_guilds_response(JSON.stringify(raw)));
  if (!outcome.ok) {
    const rec = isRecord(raw) ? raw : null;
    const guilds = rec?.['guilds'];
    if (!Array.isArray(guilds)) {
      throw new Error('Malformed Botge guilds response.');
    }
    for (const entry of guilds) {
      if (!isRecord(entry)) {
        throw new Error('Malformed guild entry in Botge response.');
      }
    }
    throw new Error('Malformed guild fields in Botge response.');
  }
  const obj = asObj(outcome.data);
  return { guilds: asList(obj['guilds']).map(decodeSharedGuild) };
}

/**
 * Parses a `POST /app/v1/catalog` payload via `botge-client-wasm`.
 *
 * @param raw - Parsed JSON payload.
 * @returns Validated {@link CatalogPage}.
 */
export function parseCatalogPageWasm(raw: unknown): CatalogPage {
  const rec = isRecord(raw) ? raw : null;
  if (
    rec === null
    || typeof rec['message'] !== 'string'
    || !Array.isArray(rec['emotes'])
    || typeof rec['canManageEmotes'] !== 'boolean'
    || typeof rec['canComposeDiscovery'] !== 'boolean'
  ) {
    if (rec === null) {
      throw new Error('Malformed Botge catalog response.');
    }
    throw new Error('Malformed Botge catalog fields.');
  }
  const outcome = parseOutcomeRaw(parse_catalog_page(JSON.stringify(raw)));
  if (!outcome.ok) {
    for (const entry of rec['emotes']) {
      if (!isRecord(entry)) {
        throw new Error('Malformed emote entry in Botge catalog.');
      }
    }
    throw new Error('Malformed emote fields in Botge catalog.');
  }
  const obj = asObj(outcome.data);
  return {
    message: String(obj['message']),
    emotes: asList(obj['emotes']).map(decodeCatalogEmote),
    canManageEmotes: obj['canManageEmotes'] === true,
    canComposeDiscovery: obj['canComposeDiscovery'] === true
  };
}

/**
 * Parses a `POST /app/v1/emotes` response via `botge-client-wasm`.
 *
 * @param raw - Parsed JSON payload.
 * @returns Validated {@link AddEmoteResponse}.
 */
export function parseAddEmoteResponseWasm(raw: unknown): AddEmoteResponse {
  const obj = asObj(unwrapOutcome(parse_add_emote_response(JSON.stringify(raw))));
  return { message: String(obj['message']), added: obj['added'] === true };
}

/**
 * Parses a `POST /app/v1/emotes/remove` response via `botge-client-wasm`.
 *
 * @param raw - Parsed JSON payload.
 * @returns Validated {@link RemoveEmoteResponse}.
 */
export function parseRemoveEmoteResponseWasm(raw: unknown): RemoveEmoteResponse {
  const obj = asObj(unwrapOutcome(parse_remove_emote_response(JSON.stringify(raw))));
  return { message: String(obj['message']), removed: obj['removed'] === true };
}

function toApiErrorKind(value: unknown): ApiErrorKind {
  switch (value) {
    case 'oauth_expired':
    case 'invalid_input':
    case 'forbidden':
    case 'not_found':
    case 'conflict':
    case 'rate_limited':
    case 'unavailable':
    case 'network':
    case 'malformed':
      return value;
    default:
      return 'malformed';
  }
}

/**
 * Maps an HTTP status and optional JSON error body via `botge-client-wasm`.
 *
 * @param status - HTTP status code.
 * @param body - Parsed JSON body or `null`.
 * @returns Categorized {@link ApiErrorKind} and user-facing message.
 */
export function mapHttpErrorWasm(
  status: number,
  body: unknown
): Readonly<{ kind: ApiErrorKind; message: string }> {
  const serialized = body === null || body === undefined ? '' : JSON.stringify(body);
  const parsed: unknown = JSON.parse(map_http_error(status, serialized));
  const rec = asObj(parsed);
  return {
    kind: toApiErrorKind(rec['kind']),
    message: typeof rec['message'] === 'string' ? rec['message'] : `Botge returned HTTP ${status}.`
  };
}

/**
 * Encodes raw bytes as unpadded base64url via `botge-client-wasm`.
 *
 * @param bytes - Bytes to encode.
 * @returns Unpadded base64url string.
 */
export function toBase64UrlWasm(bytes: ArrayLike<number>): string {
  return base64url_no_pad(bytes instanceof Uint8Array ? bytes : Uint8Array.from(bytes));
}

/**
 * Constant-time string comparison via `botge-client-wasm`.
 *
 * @param left - First string.
 * @param right - Second string.
 * @returns `true` if strings match.
 */
export function constantTimeEqualWasm(left: string, right: string): boolean {
  return constant_time_eq(left, right);
}

/**
 * Checks whether an OAuth access token is expired or within `marginSecs` via `botge-client-wasm`.
 *
 * @param expiresAt - Token expiration Unix timestamp in seconds.
 * @param nowSecs - Current Unix timestamp in seconds.
 * @param marginSecs - Renewal lead margin in seconds.
 * @returns `true` if refresh is due.
 */
export function isTokenExpiringWasm(
  expiresAt: number,
  nowSecs: number,
  marginSecs: number
): boolean {
  const clamp = (value: number): bigint =>
    BigInt(Math.max(0, Math.min(Number.MAX_SAFE_INTEGER, Math.trunc(value))));
  return is_token_expiring(clamp(expiresAt), clamp(nowSecs), clamp(marginSecs));
}

/**
 * Builds the Discord OAuth2 PKCE authorization URL via `botge-client-wasm`.
 *
 * @param authorizeEndpoint - Authorization endpoint URL.
 * @param clientId - Discord application ID.
 * @param redirectUri - Extension callback URI.
 * @param codeChallenge - S256 PKCE challenge.
 * @param state - CSRF `state` token.
 * @returns Complete authorization URL string.
 */
export function buildDiscordAuthorizeUrlWasm(
  authorizeEndpoint: string,
  clientId: string,
  redirectUri: string,
  codeChallenge: string,
  state: string
): string {
  return String(
    unwrapOutcome(
      build_authorize_url(authorizeEndpoint, clientId, redirectUri, codeChallenge, state)
    )
  );
}

/**
 * Validates a Discord OAuth2 callback URL and extracts the authorization code via `botge-client-wasm`.
 *
 * @param redirectUrl - Callback URL returned by `launchWebAuthFlow`.
 * @param expectedState - Expected CSRF `state`.
 * @returns Authorization code.
 */
export function validateOAuthCallbackWasm(redirectUrl: string, expectedState: string): string {
  const outcome = parseOutcomeRaw(validate_oauth_callback(redirectUrl, expectedState));
  if (outcome.ok) {
    return String(outcome.data);
  }
  switch (outcome.error.kind) {
    case 'invalid_url':
      throw new Error('Discord returned an invalid redirect URL.');
    case 'denied': {
      const detail = outcome.error.message.replace(/^Discord authorization denied:\s*/u, '');
      throw new Error(`Discord authorization was denied (${detail}).`);
    }
    case 'state_mismatch':
      throw new Error('OAuth state mismatch. Please retry signing in with Discord.');
    case 'missing_code':
      throw new Error('Discord redirect URL did not include a valid authorization code.');
    case null:
    default:
      throw new Error(outcome.error.message);
  }
}

function describeMalformedTokenBody(bodyText: string): string {
  try {
    const parsed: unknown = JSON.parse(bodyText);
    if (isRecord(parsed)) {
      const refresh = parsed['refresh_token'];
      if (refresh !== undefined && refresh !== null && typeof refresh !== 'string') {
        return 'Discord token response included an invalid refresh_token.';
      }
    }
  } catch {
    // Non-JSON payload uses the generic malformed message below.
  }
  return 'Discord token response was malformed.';
}

/**
 * Parses a Discord `/oauth2/token` HTTP response via `botge-client-wasm`.
 *
 * @param status - HTTP status code.
 * @param bodyText - Raw response body text.
 * @param nowSecs - Current Unix timestamp in seconds.
 * @returns Parsed {@link OAuthTokens} or typed failure result.
 */
export function parseDiscordTokenResponseWasm(
  status: number,
  bodyText: string,
  nowSecs: number
):
  | Readonly<{ ok: true; tokens: OAuthTokens }>
  | Readonly<{ ok: false; kind: ApiErrorKind; message: string }> {
  const clampedNow = BigInt(Math.max(0, Math.min(Number.MAX_SAFE_INTEGER, Math.trunc(nowSecs))));
  const outcome = parseOutcomeRaw(parse_discord_token_response(status, bodyText, clampedNow));
  if (!outcome.ok) {
    const kind: ApiErrorKind =
      outcome.error.kind === 'rejected' ? 'oauth_expired'
      : outcome.error.kind === 'rate_limited' ? 'rate_limited'
      : outcome.error.kind === 'unavailable' ? 'unavailable'
      : 'malformed';
    const message =
      outcome.error.message === 'Malformed Discord OAuth token response.' ?
        describeMalformedTokenBody(bodyText)
      : outcome.error.message;
    return { ok: false, kind, message };
  }
  const obj = asObj(outcome.data);
  return {
    ok: true,
    tokens: {
      accessToken: String(obj['accessToken']),
      refreshToken: typeof obj['refreshToken'] === 'string' ? obj['refreshToken'] : null,
      expiresAt: Number(obj['expiresAt']),
      scope: String(obj['scope'])
    }
  };
}

function decodeFormPairs(rawJson: string): readonly (readonly [string, string])[] {
  const parsed: unknown = JSON.parse(rawJson);
  const out: [string, string][] = [];
  for (const item of asList(parsed)) {
    if (Array.isArray(item) && typeof item[0] === 'string' && typeof item[1] === 'string') {
      out.push([item[0], item[1]]);
    }
  }
  return out;
}

/**
 * Builds authorization-code exchange form pairs via `botge-client-wasm`.
 *
 * @param clientId - Discord application ID.
 * @param code - Authorization code.
 * @param redirectUri - Extension callback URI.
 * @param codeVerifier - PKCE code verifier.
 * @returns Encoded `[key, value]` pairs.
 */
export function buildTokenExchangeFormWasm(
  clientId: string,
  code: string,
  redirectUri: string,
  codeVerifier: string
): readonly (readonly [string, string])[] {
  return decodeFormPairs(build_token_exchange_form(clientId, code, redirectUri, codeVerifier));
}

/**
 * Builds refresh-token renewal form pairs via `botge-client-wasm`.
 *
 * @param clientId - Discord application ID.
 * @param refreshToken - Stored refresh token.
 * @returns Encoded `[key, value]` pairs.
 */
export function buildRefreshFormWasm(
  clientId: string,
  refreshToken: string
): readonly (readonly [string, string])[] {
  return decodeFormPairs(build_refresh_form(clientId, refreshToken));
}

/**
 * Builds token revocation form pairs via `botge-client-wasm`.
 *
 * @param clientId - Discord application ID.
 * @param accessToken - Access token to revoke.
 * @returns Encoded `[key, value]` pairs.
 */
export function buildRevokeFormWasm(
  clientId: string,
  accessToken: string
): readonly (readonly [string, string])[] {
  return decodeFormPairs(build_revoke_form(clientId, accessToken));
}
