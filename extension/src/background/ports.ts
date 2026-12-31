/**
 * Injectable Chrome extension API ports so the background controller stays 100% unit-testable.
 */

import type { CryptoLike, FetchLike } from '../shared/oauth.ts';
import type { ExtensionSettings, OAuthTokens, SharedGuild } from '../shared/types.ts';

/** Persistent storage port backing extension settings, OAuth credentials, and guild summary cache. */
type StoragePort = Readonly<{
  loadSettings: () => Promise<ExtensionSettings>;
  saveSettings: (settings: ExtensionSettings) => Promise<void>;
  loadTokens: () => Promise<OAuthTokens | null>;
  saveTokens: (tokens: OAuthTokens) => Promise<void>;
  clearTokens: () => Promise<void>;
  loadCachedGuilds: () => Promise<readonly SharedGuild[]>;
  saveCachedGuilds: (guilds: readonly SharedGuild[]) => Promise<void>;
}>;

/** Chrome identity port for Discord OAuth2 PKCE flow. */
type IdentityPort = Readonly<{
  getRedirectUri: () => string;
  launchAuthFlow: (url: string) => Promise<string>;
}>;

/** Clock port returning current Unix epoch seconds. */
type ClockPort = Readonly<{ nowSeconds: () => number }>;

/** Complete dependency bundle injected into {@link BackgroundController}. */
export type BackgroundPorts = Readonly<{
  storage: StoragePort;
  identity: IdentityPort;
  fetchFn: FetchLike;
  clock: ClockPort;
  cryptoApi: CryptoLike;
  hasHostPermission?: (originPattern: string) => Promise<boolean>;
  discordAuthorizeEndpoint?: string;
  discordTokenEndpoint?: string;
  discordRevokeEndpoint?: string;
  sevenTvEndpoint?: string;
}>;

const SETTINGS_STORAGE_KEY = 'botge_settings' as const;
const TOKENS_STORAGE_KEY = 'botge_tokens' as const;
const GUILDS_STORAGE_KEY = 'botge_guilds' as const;

const DEFAULT_SETTINGS: ExtensionSettings = { serverUrl: '', clientId: '', selectedGuildId: '' };

function readSettingsRecord(raw: unknown): ExtensionSettings {
  if (typeof raw !== 'object' || raw === null) {
    return DEFAULT_SETTINGS;
  }
  const record: Readonly<Record<string, unknown>> = Object.fromEntries(Object.entries(raw));
  return {
    serverUrl: typeof record['serverUrl'] === 'string' ? record['serverUrl'] : '',
    clientId: typeof record['clientId'] === 'string' ? record['clientId'] : '',
    selectedGuildId: typeof record['selectedGuildId'] === 'string' ? record['selectedGuildId'] : ''
  };
}

function readTokensRecord(raw: unknown): OAuthTokens | null {
  if (typeof raw !== 'object' || raw === null) {
    return null;
  }
  const record: Readonly<Record<string, unknown>> = Object.fromEntries(Object.entries(raw));
  const { accessToken, refreshToken, expiresAt, scope } = record;
  if (
    typeof accessToken !== 'string'
    || accessToken.length === 0
    || typeof expiresAt !== 'number'
    || !Number.isFinite(expiresAt)
  ) {
    return null;
  }
  return {
    accessToken,
    refreshToken: typeof refreshToken === 'string' && refreshToken.length > 0 ? refreshToken : null,
    expiresAt,
    scope: typeof scope === 'string' ? scope : 'identify'
  };
}

function readGuildsRecord(raw: unknown): readonly SharedGuild[] {
  if (!Array.isArray(raw)) {
    return [];
  }
  const guilds: SharedGuild[] = [];
  for (const entry of raw) {
    const value: unknown = entry;
    if (typeof value !== 'object' || value === null) {
      continue;
    }
    const record: Readonly<Record<string, unknown>> = Object.fromEntries(Object.entries(value));
    const { id, name, icon, administrator } = record;
    if (
      typeof id === 'string'
      && typeof name === 'string'
      && (icon === null || typeof icon === 'string')
      && typeof administrator === 'boolean'
    ) {
      guilds.push({ id, name, icon, administrator });
    }
  }
  return guilds;
}

/**
 * Creates production ports bound to `chrome.storage.local`, `chrome.identity`, and global Web APIs.
 *
 * @returns Port bundle for the MV3 service worker.
 */
export function createChromePorts(): BackgroundPorts {
  const storage: StoragePort = {
    async loadSettings(): Promise<ExtensionSettings> {
      const result = await chrome.storage.local.get(SETTINGS_STORAGE_KEY);
      return readSettingsRecord(result[SETTINGS_STORAGE_KEY]);
    },
    async saveSettings(settings: ExtensionSettings): Promise<void> {
      await chrome.storage.local.set({ [SETTINGS_STORAGE_KEY]: settings });
    },
    async loadTokens(): Promise<OAuthTokens | null> {
      const result = await chrome.storage.local.get(TOKENS_STORAGE_KEY);
      return readTokensRecord(result[TOKENS_STORAGE_KEY]);
    },
    async saveTokens(tokens: OAuthTokens): Promise<void> {
      await chrome.storage.local.set({ [TOKENS_STORAGE_KEY]: tokens });
    },
    async clearTokens(): Promise<void> {
      await chrome.storage.local.remove(TOKENS_STORAGE_KEY);
    },
    async loadCachedGuilds(): Promise<readonly SharedGuild[]> {
      const result = await chrome.storage.local.get(GUILDS_STORAGE_KEY);
      return readGuildsRecord(result[GUILDS_STORAGE_KEY]);
    },
    async saveCachedGuilds(guilds: readonly SharedGuild[]): Promise<void> {
      await chrome.storage.local.set({ [GUILDS_STORAGE_KEY]: guilds });
    }
  };

  const identity: IdentityPort = {
    getRedirectUri: (): string => chrome.identity.getRedirectURL('callback'),
    async launchAuthFlow(url: string): Promise<string> {
      const redirectUrl = await chrome.identity.launchWebAuthFlow({ url, interactive: true });
      if (typeof redirectUrl !== 'string' || redirectUrl.length === 0) {
        throw new Error('Discord sign-in was cancelled.');
      }
      return redirectUrl;
    }
  };

  return {
    storage,
    identity,
    fetchFn: globalThis.fetch.bind(globalThis),
    clock: { nowSeconds: (): number => Math.floor(Date.now() / 1000) },
    cryptoApi: globalThis.crypto,
    hasHostPermission: async (originPattern: string): Promise<boolean> =>
      chrome.permissions.contains({ origins: [originPattern] })
  };
}
