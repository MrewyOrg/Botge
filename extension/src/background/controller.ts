/**
 * Background service-worker state machine and message handler for the Botge Chrome extension.
 *
 * Keeps Discord OAuth2 bearer tokens strictly inside the service worker and `chrome.storage.local`.
 * Content scripts only ever receive non-secret guild/catalog status flags.
 */

import { BotgeApiClient, BotgeApiError, SevenTvApiClient } from '../shared/api.ts';
import {
  buildDiscordAuthorizeUrl,
  exchangeAuthorizationCode,
  generatePkcePair,
  isTokenExpiring,
  parseOAuthCallbackUrl,
  refreshAccessToken,
  revokeAccessToken
} from '../shared/oauth.ts';
import type {
  AuthMode,
  CatalogPage,
  ContentEmoteStatus,
  ExtensionPublicState,
  ExtensionRequest,
  ExtensionResponse,
  ExtensionSettings,
  OAuthTokens,
  SharedGuild
} from '../shared/types.ts';
import {
  isValidBearerToken,
  isValidDiscordClientId,
  isValidSevenTvId,
  normalizeServerUrl
} from '../shared/validation.ts';
import { ensureWasmReady, WasmAuthSession, WasmCatalogSyncState } from '../shared/wasm-core.ts';
import type { BackgroundPorts } from './ports.ts';

const MANUAL_TOKEN_EXPIRY = Number.MAX_SAFE_INTEGER;
const MANUAL_TOKEN_SCOPE = 'manual' as const;
type AuthorizedApiClient = Readonly<
  Pick<BotgeApiClient, 'listGuilds' | 'readCatalog' | 'addEmote' | 'removeEmote'>
>;

const CATALOG_CACHE_TTL_SECS = 60 as const;

type CachedCatalog = Readonly<{
  canManageEmotes: boolean;
  emoteIds: ReadonlySet<string>;
  fetchedAtSecs: number;
}>;

function toErrorResponse(error: unknown): ExtensionResponse {
  if (error instanceof BotgeApiError) {
    return { ok: false, kind: error.kind, message: error.message };
  }
  const message = error instanceof Error ? error.message : 'Unexpected extension error.';
  return { ok: false, kind: 'invalid_input', message };
}

function classifyAuthMode(tokens: OAuthTokens | null): AuthMode {
  if (tokens === null) {
    return 'signed_out';
  }
  return tokens.scope === MANUAL_TOKEN_SCOPE ? 'manual_token' : 'oauth';
}

function collectCatalogEmoteIds(catalog: CatalogPage): ReadonlySet<string> {
  const ids = new Set<string>();
  for (const emote of catalog.emotes) {
    if (emote.sevenTVId !== undefined && emote.sevenTVId.length > 0) {
      ids.add(emote.sevenTVId);
    }
  }
  return ids;
}

/** Coordinates extension settings, OAuth PKCE sessions, `/app/v1` calls, and catalog caching. */
export class BackgroundController {
  private readonly ports: BackgroundPorts;
  private readonly sevenTv: SevenTvApiClient;
  private readonly catalogCache = new Map<string, CachedCatalog>();
  private guilds: readonly SharedGuild[] = [];
  private lastError: string | null = null;
  private activeRefresh: Promise<OAuthTokens> | null = null;
  private activeSignIn: Promise<ExtensionResponse> | null = null;
  private authSession: WasmAuthSession | null = null;
  private catalogSync: WasmCatalogSyncState | null = null;

  /**
   * Creates a controller bound to injectable extension ports.
   *
   * @param ports - Storage, identity, fetch, clock, and crypto dependencies.
   */
  public constructor(ports: BackgroundPorts) {
    this.ports = ports;
    this.sevenTv = new SevenTvApiClient(ports.sevenTvEndpoint, ports.fetchFn);
  }

  /**
   * Dispatches a typed runtime message and returns a typed response envelope.
   *
   * @param request - Request sent by popup, options page, or content script.
   * @returns Serialized response payload (never contains raw bearer tokens).
   */
  public async handleMessage(request: ExtensionRequest): Promise<ExtensionResponse> {
    try {
      await ensureWasmReady();
      switch (request.type) {
        case 'getState': {
          return { ok: true, type: 'getState', state: await this.buildPublicState(true) };
        }
        case 'saveSettings': {
          return await this.handleSaveSettings(request.serverUrl, request.clientId);
        }
        case 'signIn': {
          return await this.handleSignIn();
        }
        case 'signOut': {
          return await this.handleSignOut();
        }
        case 'setManualToken': {
          return await this.handleSetManualToken(request.token);
        }
        case 'listGuilds': {
          const guilds = await this.fetchAndCacheGuilds();
          return { ok: true, type: 'listGuilds', guilds };
        }
        case 'selectGuild': {
          return await this.handleSelectGuild(request.guildId);
        }
        case 'readCatalog': {
          return await this.handleReadCatalog(request.guildId);
        }
        case 'searchSevenTv': {
          const page = await this.sevenTv.fetchDiscoveryPage(
            request.mode,
            request.page,
            request.filter
          );
          return { ok: true, type: 'searchSevenTv', page };
        }
        case 'addEmote': {
          return await this.handleAddEmote(request.emoteId, request.guildId);
        }
        case 'removeEmote': {
          return await this.handleRemoveEmote(request.emoteId, request.guildId);
        }
        case 'getContentStatus': {
          return {
            ok: true,
            type: 'getContentStatus',
            status: await this.handleGetContentStatus(request.emoteId)
          };
        }
        default: {
          const exhaustive: never = request;
          return {
            ok: false,
            kind: 'invalid_input',
            message: `Unsupported request: ${String(exhaustive)}`
          };
        }
      }
    } catch (error) {
      return toErrorResponse(error);
    }
  }

  private getAuthSession(): WasmAuthSession {
    this.authSession ??= new WasmAuthSession(30n);
    return this.authSession;
  }

  private getCatalogSync(): WasmCatalogSyncState {
    this.catalogSync ??= new WasmCatalogSyncState();
    return this.catalogSync;
  }

  private async hydrateGuildsIfEmpty(): Promise<void> {
    if (this.guilds.length === 0) {
      this.guilds = await this.ports.storage.loadCachedGuilds();
    }
  }

  private async clearGuildCache(): Promise<void> {
    this.guilds = [];
    this.catalogCache.clear();
    this.getCatalogSync().begin_catalog_load();
    await this.ports.storage.saveCachedGuilds([]);
  }

  private async handleSaveSettings(
    serverUrlRaw: string,
    clientIdRaw: string
  ): Promise<ExtensionResponse> {
    const normalized = normalizeServerUrl(serverUrlRaw);
    const clientId = clientIdRaw.trim();
    if (clientId.length > 0 && !isValidDiscordClientId(clientId)) {
      throw new BotgeApiError('invalid_input', 'Discord Application ID must be 17 to 20 digits.');
    }
    const existing = await this.ports.storage.loadSettings();
    const serverChanged = existing.serverUrl !== normalized.baseUrl;
    const next: ExtensionSettings = {
      serverUrl: normalized.baseUrl,
      clientId,
      selectedGuildId: serverChanged ? '' : existing.selectedGuildId
    };
    await this.ports.storage.saveSettings(next);
    if (serverChanged) {
      await this.clearGuildCache();
    }
    this.lastError = null;
    return { ok: true, type: 'saveSettings', state: await this.buildPublicState(false) };
  }

  private async handleSignIn(): Promise<ExtensionResponse> {
    if (this.activeSignIn !== null) {
      return this.activeSignIn;
    }
    const run = (async (): Promise<ExtensionResponse> => {
      try {
        const settings = await this.ports.storage.loadSettings();
        if (settings.serverUrl.length === 0) {
          throw new BotgeApiError(
            'invalid_input',
            'Configure your Botge server URL in Options first.'
          );
        }
        if (!isValidDiscordClientId(settings.clientId)) {
          throw new BotgeApiError(
            'invalid_input',
            'Configure your Discord Application ID in Options first.'
          );
        }
        const redirectUri = this.ports.identity.getRedirectUri();
        const pkce = await generatePkcePair(this.ports.cryptoApi);
        const authUrl = buildDiscordAuthorizeUrl(
          settings.clientId,
          redirectUri,
          pkce,
          this.ports.discordAuthorizeEndpoint
        );
        const callbackUrl = await this.ports.identity.launchAuthFlow(authUrl);
        const code = parseOAuthCallbackUrl(callbackUrl, pkce.state);
        const tokens = await exchangeAuthorizationCode({
          clientId: settings.clientId,
          code,
          redirectUri,
          verifier: pkce.verifier,
          nowSecs: this.ports.clock.nowSeconds(),
          fetchFn: this.ports.fetchFn,
          ...(this.ports.discordTokenEndpoint === undefined ?
            {}
          : { tokenEndpoint: this.ports.discordTokenEndpoint })
        });
        this.getAuthSession().sign_in(
          JSON.stringify({
            accessToken: tokens.accessToken,
            refreshToken: tokens.refreshToken,
            expiresAt: tokens.expiresAt,
            scope: tokens.scope
          })
        );
        await this.ports.storage.saveTokens(tokens);
        await this.clearGuildCache();
        this.lastError = null;
        return { ok: true, type: 'signIn', state: await this.buildPublicState(true) };
      } catch (error) {
        const failure = toErrorResponse(error);
        this.lastError = failure.ok ? null : failure.message;
        return failure;
      } finally {
        this.activeSignIn = null;
      }
    })();
    this.activeSignIn = run;
    return run;
  }

  private async handleSignOut(): Promise<ExtensionResponse> {
    this.getAuthSession().sign_out();
    const settings = await this.ports.storage.loadSettings();
    const tokens = await this.ports.storage.loadTokens();
    if (tokens !== null && tokens.scope !== MANUAL_TOKEN_SCOPE && settings.clientId.length > 0) {
      try {
        await revokeAccessToken({
          clientId: settings.clientId,
          token: tokens.accessToken,
          fetchFn: this.ports.fetchFn,
          ...(this.ports.discordRevokeEndpoint === undefined ?
            {}
          : { revokeEndpoint: this.ports.discordRevokeEndpoint })
        });
      } catch {
        // Best-effort revocation must not prevent clearing local credentials.
      }
    }
    await this.ports.storage.clearTokens();
    await this.clearGuildCache();
    this.lastError = null;
    return { ok: true, type: 'signOut', state: await this.buildPublicState(false) };
  }

  private async handleSetManualToken(rawToken: string): Promise<ExtensionResponse> {
    const trimmed = rawToken.trim();
    if (!isValidBearerToken(trimmed)) {
      throw new BotgeApiError('invalid_input', 'Enter a valid bearer access token.');
    }
    const manualTokens: OAuthTokens = {
      accessToken: trimmed,
      refreshToken: null,
      expiresAt: MANUAL_TOKEN_EXPIRY,
      scope: MANUAL_TOKEN_SCOPE
    };
    this.getAuthSession().sign_in(JSON.stringify(manualTokens));
    await this.ports.storage.saveTokens(manualTokens);
    await this.clearGuildCache();
    this.lastError = null;
    return { ok: true, type: 'setManualToken', state: await this.buildPublicState(true) };
  }

  private async handleSelectGuild(guildId: string): Promise<ExtensionResponse> {
    if (guildId.trim().length === 0) {
      throw new BotgeApiError('invalid_input', 'Select a Discord server.');
    }
    const settings = await this.ports.storage.loadSettings();
    await this.ports.storage.saveSettings({ ...settings, selectedGuildId: guildId.trim() });
    await this.hydrateGuildsIfEmpty();
    return { ok: true, type: 'selectGuild', state: await this.buildPublicState(false) };
  }

  private async handleReadCatalog(requestedGuildId?: string): Promise<ExtensionResponse> {
    const guildId = await this.requireGuildId(requestedGuildId);
    const loadEpoch = this.getCatalogSync().begin_catalog_load();
    const catalog = await this.withAuthorizedApi(async (client, token): Promise<CatalogPage> =>
      client.readCatalog(token, guildId)
    );
    this.getCatalogSync().mark_catalog_loaded(loadEpoch);
    this.catalogCache.set(guildId, {
      canManageEmotes: catalog.canManageEmotes,
      emoteIds: collectCatalogEmoteIds(catalog),
      fetchedAtSecs: this.ports.clock.nowSeconds()
    });
    return { ok: true, type: 'readCatalog', catalog, guildId };
  }

  private async handleAddEmote(
    emoteId: string,
    requestedGuildId?: string
  ): Promise<ExtensionResponse> {
    if (!isValidSevenTvId(emoteId)) {
      throw new BotgeApiError('invalid_input', 'Invalid 7TV emote ID.');
    }
    const guildId = await this.requireGuildId(requestedGuildId);
    const result = await this.withAuthorizedApi(async (client, token) =>
      client.addEmote(token, guildId, emoteId)
    );
    const cached = this.catalogCache.get(guildId);
    if (cached !== undefined) {
      const nextIds = new Set(cached.emoteIds);
      nextIds.add(emoteId);
      this.catalogCache.set(guildId, { ...cached, emoteIds: nextIds });
    }
    return { ok: true, type: 'addEmote', result, guildId };
  }

  private async handleRemoveEmote(
    emoteId: string,
    requestedGuildId?: string
  ): Promise<ExtensionResponse> {
    if (!isValidSevenTvId(emoteId)) {
      throw new BotgeApiError('invalid_input', 'Invalid 7TV emote ID.');
    }
    const guildId = await this.requireGuildId(requestedGuildId);
    const result = await this.withAuthorizedApi(async (client, token) =>
      client.removeEmote(token, guildId, emoteId)
    );
    const cached = this.catalogCache.get(guildId);
    if (cached !== undefined) {
      const nextIds = new Set(cached.emoteIds);
      nextIds.delete(emoteId);
      this.catalogCache.set(guildId, { ...cached, emoteIds: nextIds });
    }
    return { ok: true, type: 'removeEmote', result, guildId };
  }

  private async handleGetContentStatus(emoteId: string): Promise<ContentEmoteStatus> {
    if (!isValidSevenTvId(emoteId)) {
      return {
        emoteId,
        configured: false,
        signedIn: false,
        guildId: null,
        guildName: null,
        inCatalog: false,
        canManageEmotes: false,
        error: 'Unrecognized 7TV emote ID.'
      };
    }
    const settings = await this.ports.storage.loadSettings();
    const tokens = await this.ports.storage.loadTokens();
    const configured = settings.serverUrl.length > 0;
    const signedIn = tokens !== null;
    if (!configured || !signedIn) {
      return {
        emoteId,
        configured,
        signedIn,
        guildId: null,
        guildName: null,
        inCatalog: false,
        canManageEmotes: false,
        error: null
      };
    }
    await this.hydrateGuildsIfEmpty();
    if (this.guilds.length === 0) {
      try {
        await this.fetchAndCacheGuilds();
      } catch (error) {
        const failure = toErrorResponse(error);
        return {
          emoteId,
          configured,
          signedIn,
          guildId: null,
          guildName: null,
          inCatalog: false,
          canManageEmotes: false,
          error: failure.ok ? null : failure.message
        };
      }
    }
    const refreshedSettings = await this.ports.storage.loadSettings();
    const activeGuild = this.findSelectedGuild(refreshedSettings.selectedGuildId);
    if (activeGuild === null) {
      return {
        emoteId,
        configured,
        signedIn,
        guildId: null,
        guildName: null,
        inCatalog: false,
        canManageEmotes: false,
        error: 'No shared Botge server found.'
      };
    }
    const nowSecs = this.ports.clock.nowSeconds();
    let cached = this.catalogCache.get(activeGuild.id);
    if (cached === undefined || nowSecs - cached.fetchedAtSecs >= CATALOG_CACHE_TTL_SECS) {
      try {
        const catalog = await this.withAuthorizedApi(async (client, token): Promise<CatalogPage> =>
          client.readCatalog(token, activeGuild.id)
        );
        cached = {
          canManageEmotes: catalog.canManageEmotes,
          emoteIds: collectCatalogEmoteIds(catalog),
          fetchedAtSecs: this.ports.clock.nowSeconds()
        };
        this.catalogCache.set(activeGuild.id, cached);
      } catch (error) {
        const failure = toErrorResponse(error);
        return {
          emoteId,
          configured,
          signedIn,
          guildId: activeGuild.id,
          guildName: activeGuild.name,
          inCatalog: false,
          canManageEmotes: false,
          error: failure.ok ? null : failure.message
        };
      }
    }
    return {
      emoteId,
      configured,
      signedIn,
      guildId: activeGuild.id,
      guildName: activeGuild.name,
      inCatalog: cached.emoteIds.has(emoteId),
      canManageEmotes: cached.canManageEmotes,
      error: null
    };
  }

  private async fetchAndCacheGuilds(): Promise<readonly SharedGuild[]> {
    const response = await this.withAuthorizedApi(async (client, token) =>
      client.listGuilds(token)
    );
    this.guilds = response.guilds;
    await this.ports.storage.saveCachedGuilds(this.guilds);
    const settings = await this.ports.storage.loadSettings();
    const selectedExists = this.guilds.some(
      (guild: SharedGuild): boolean => guild.id === settings.selectedGuildId
    );
    if (!selectedExists) {
      const fallbackGuildId = this.guilds[0]?.id ?? '';
      await this.ports.storage.saveSettings({ ...settings, selectedGuildId: fallbackGuildId });
    }
    this.lastError = null;
    return this.guilds;
  }

  private findSelectedGuild(selectedGuildId: string): SharedGuild | null {
    const exact = this.guilds.find((guild: SharedGuild): boolean => guild.id === selectedGuildId);
    if (exact !== undefined) {
      return exact;
    }
    return this.guilds[0] ?? null;
  }

  private async requireGuildId(requestedGuildId?: string): Promise<string> {
    if (requestedGuildId !== undefined && requestedGuildId.trim().length > 0) {
      return requestedGuildId.trim();
    }
    const settings = await this.ports.storage.loadSettings();
    if (settings.selectedGuildId.length > 0) {
      return settings.selectedGuildId;
    }
    const guilds = await this.fetchAndCacheGuilds();
    const [first] = guilds;
    if (first === undefined) {
      throw new BotgeApiError('not_found', 'No shared Botge servers are available.');
    }
    return first.id;
  }

  private async buildPublicState(refreshGuilds: boolean): Promise<ExtensionPublicState> {
    const settings = await this.ports.storage.loadSettings();
    const tokens = await this.ports.storage.loadTokens();
    if (tokens !== null) {
      await this.hydrateGuildsIfEmpty();
    }
    if (refreshGuilds && settings.serverUrl.length > 0 && tokens !== null) {
      try {
        await this.fetchAndCacheGuilds();
      } catch (error) {
        const failure = toErrorResponse(error);
        this.lastError = failure.ok ? null : failure.message;
      }
    }
    const latestSettings = await this.ports.storage.loadSettings();
    const latestTokens = await this.ports.storage.loadTokens();
    const selectedGuild = this.findSelectedGuild(latestSettings.selectedGuildId);
    return {
      settings: latestSettings,
      authMode: classifyAuthMode(latestTokens),
      expiresAt:
        latestTokens === null || latestTokens.scope === MANUAL_TOKEN_SCOPE ?
          null
        : latestTokens.expiresAt,
      guilds: [...this.guilds],
      selectedGuild,
      redirectUri: this.ports.identity.getRedirectUri(),
      lastError: this.lastError
    };
  }

  private async withAuthorizedApi<T>(
    operation: (client: AuthorizedApiClient, token: string) => Promise<T>
  ): Promise<T> {
    const settings = await this.ports.storage.loadSettings();
    if (settings.serverUrl.length === 0) {
      throw new BotgeApiError('invalid_input', 'Set your Botge server URL in Options first.');
    }
    const normalized = normalizeServerUrl(settings.serverUrl);
    if (this.ports.hasHostPermission !== undefined) {
      const granted = await this.ports.hasHostPermission(normalized.originPattern);
      if (!granted) {
        throw new BotgeApiError(
          'forbidden',
          'Host permission for your Botge server is missing. Open Settings and save your server URL to grant access.'
        );
      }
    }
    const client = new BotgeApiClient(normalized.baseUrl, this.ports.fetchFn);
    let tokens = await this.ports.storage.loadTokens();
    if (tokens === null) {
      throw new BotgeApiError('oauth_expired', 'Sign in with Discord to continue.');
    }
    const nowSecs = this.ports.clock.nowSeconds();
    if (tokens.scope !== MANUAL_TOKEN_SCOPE && isTokenExpiring(tokens, nowSecs)) {
      tokens = await this.refreshOrClear(settings, tokens);
    }
    try {
      return await operation(client, tokens.accessToken);
    } catch (error) {
      if (!(error instanceof BotgeApiError) || error.kind !== 'oauth_expired') {
        throw error;
      }
      if (tokens.scope === MANUAL_TOKEN_SCOPE || tokens.refreshToken === null) {
        await this.ports.storage.clearTokens();
        await this.clearGuildCache();
        throw error;
      }
      const renewed = await this.refreshOrClear(settings, tokens);
      return operation(client, renewed.accessToken);
    }
  }

  private async refreshOrClear(
    settings: ExtensionSettings,
    tokens: OAuthTokens
  ): Promise<OAuthTokens> {
    const { refreshToken } = tokens;
    if (refreshToken === null || settings.clientId.length === 0) {
      await this.ports.storage.clearTokens();
      await this.clearGuildCache();
      throw new BotgeApiError('oauth_expired', 'Session expired. Please sign in again.');
    }
    if (this.activeRefresh !== null) {
      return this.activeRefresh;
    }
    const session = this.getAuthSession();
    const { epoch } = session;
    const refreshPromise = (async (): Promise<OAuthTokens> => {
      try {
        const renewed = await refreshAccessToken({
          clientId: settings.clientId,
          refreshToken,
          nowSecs: this.ports.clock.nowSeconds(),
          fetchFn: this.ports.fetchFn,
          ...(this.ports.discordTokenEndpoint === undefined ?
            {}
          : { tokenEndpoint: this.ports.discordTokenEndpoint })
        });
        if (epoch !== session.epoch) {
          throw new BotgeApiError('oauth_expired', 'Signed out while refreshing session.');
        }
        session.sign_in(JSON.stringify(renewed));
        await this.ports.storage.saveTokens(renewed);
        return renewed;
      } catch (error) {
        if (epoch === session.epoch) {
          session.sign_out();
          await this.ports.storage.clearTokens();
          await this.clearGuildCache();
          this.lastError = 'Session expired. Please sign in again.';
        }
        throw new BotgeApiError('oauth_expired', 'Session expired. Please sign in again.', {
          cause: error
        });
      } finally {
        this.activeRefresh = null;
      }
    })();
    this.activeRefresh = refreshPromise;
    return refreshPromise;
  }
}

/**
 * Runtime guard validating incoming messages from extension pages and content scripts.
 *
 * @param raw - Untrusted runtime message payload.
 * @returns Typed request object, or `null` if malformed.
 */
export function parseExtensionRequest(raw: unknown): ExtensionRequest | null {
  if (typeof raw !== 'object' || raw === null) {
    return null;
  }
  const record: Readonly<Record<string, unknown>> = Object.fromEntries(Object.entries(raw));
  const { type } = record;
  if (type === 'getState' || type === 'signIn' || type === 'signOut' || type === 'listGuilds') {
    return { type };
  }
  if (type === 'saveSettings') {
    const { serverUrl, clientId } = record;
    if (typeof serverUrl === 'string' && typeof clientId === 'string') {
      return { type, serverUrl, clientId };
    }
    return null;
  }
  if (type === 'setManualToken') {
    const { token } = record;
    return typeof token === 'string' ? { type, token } : null;
  }
  if (type === 'selectGuild') {
    const { guildId } = record;
    return typeof guildId === 'string' ? { type, guildId } : null;
  }
  if (type === 'readCatalog') {
    const { guildId } = record;
    return guildId === undefined || typeof guildId === 'string' ?
        { type, ...(guildId === undefined ? {} : { guildId }) }
      : null;
  }
  if (type === 'addEmote' || type === 'removeEmote') {
    const { emoteId, guildId } = record;
    if (typeof emoteId === 'string' && (guildId === undefined || typeof guildId === 'string')) {
      return { type, emoteId, ...(guildId === undefined ? {} : { guildId }) };
    }
    return null;
  }
  if (type === 'getContentStatus') {
    const { emoteId } = record;
    return typeof emoteId === 'string' ? { type, emoteId } : null;
  }
  if (type === 'searchSevenTv') {
    const { mode, page, filter: filterRaw } = record;
    if (
      (mode !== 'trending' && mode !== 'top')
      || typeof page !== 'number'
      || !Number.isInteger(page)
      || page < 1
      || typeof filterRaw !== 'object'
      || filterRaw === null
    ) {
      return null;
    }
    const filterRec: Readonly<Record<string, unknown>> = Object.fromEntries(
      Object.entries(filterRaw)
    );
    const { query, tagsInput, motion, overlay } = filterRec;
    if (
      typeof query === 'string'
      && typeof tagsInput === 'string'
      && (motion === 'any' || motion === 'animated' || motion === 'static')
      && (overlay === 'any' || overlay === 'overlaying' || overlay === 'regular')
    ) {
      return { type, mode, page, filter: { query, tagsInput, motion, overlay } };
    }
    return null;
  }
  return null;
}

/**
 * Type guard verifying an error code is safe to log or propagate.
 */
export { isApiErrorKind } from '../shared/runtime.ts';
