/**
 * Shared wire, configuration, OAuth, and runtime messaging types for the Botge Chrome extension.
 */

import type { DeepReadonly } from 'ts-essentials';

/** Shared Discord guild returned by `POST /app/v1/guilds`. */
export type SharedGuild = DeepReadonly<{
  id: string;
  name: string;
  icon: string | null;
  administrator: boolean;
}>;

/** Response payload from `POST /app/v1/guilds`. */
export type GuildsResponse = DeepReadonly<{ guilds: SharedGuild[] }>;

/** Emote entry returned by `POST /app/v1/catalog`. */
export type CatalogEmote = DeepReadonly<{
  name: string;
  source: string;
  image: string;
  preview?: string;
  animated: boolean;
  overlaying: boolean;
  tags: string[];
  added: boolean;
  sevenTVId?: string;
  composeToken?: string;
}>;

/** Response payload from `POST /app/v1/catalog`. */
export type CatalogPage = DeepReadonly<{
  message: string;
  emotes: CatalogEmote[];
  canManageEmotes: boolean;
  canComposeDiscovery: boolean;
}>;

/** Response payload from `POST /app/v1/emotes`. */
export type AddEmoteResponse = DeepReadonly<{ message: string; added: boolean }>;

/** Response payload from `POST /app/v1/emotes/remove`. */
export type RemoveEmoteResponse = DeepReadonly<{ message: string; removed: boolean }>;

/** Public 7TV discovery ranking mode. */
export type DiscoveryMode = 'trending' | 'top';

/** Motion filter for catalog and discovery views. */
export type MotionFilter = 'any' | 'animated' | 'static';

/** Overlay (zero-width) filter for catalog and discovery views. */
export type OverlayFilter = 'any' | 'overlaying' | 'regular';

/** Search and facet filters shared by catalog filtering and 7TV discovery queries. */
export type EmoteFilter = Readonly<{
  query: string;
  tagsInput: string;
  motion: MotionFilter;
  overlay: OverlayFilter;
}>;

/** Validated public emote item parsed from 7TV v4 GraphQL discovery. */
export type DiscoveryEmote = DeepReadonly<{
  id: string;
  name: string;
  image: string;
  preview: string | null;
  animated: boolean;
  overlay: boolean;
  tags: string[];
}>;

/** Parsed page from 7TV v4 GraphQL discovery. */
export type DiscoveryPage = DeepReadonly<{ pageCount: number; emotes: DiscoveryEmote[] }>;

/** Normalized error categories matching Botge's `/app/v1` companion clients. */
export type ApiErrorKind =
  | 'oauth_expired'
  | 'invalid_input'
  | 'forbidden'
  | 'not_found'
  | 'conflict'
  | 'rate_limited'
  | 'unavailable'
  | 'network'
  | 'malformed';

/** Persisted non-secret extension configuration stored in `chrome.storage.local`. */
export type ExtensionSettings = Readonly<{
  serverUrl: string;
  clientId: string;
  selectedGuildId: string;
}>;

/** Persisted Discord OAuth2 bearer token record kept strictly inside the background worker. */
export type OAuthTokens = Readonly<{
  accessToken: string;
  refreshToken: string | null;
  expiresAt: number;
  scope: string;
}>;

/** Public authentication summary exposed to extension pages (never contains raw tokens). */
export type AuthMode = 'signed_out' | 'oauth' | 'manual_token';

/** Non-secret extension state returned by `getState`. */
export type ExtensionPublicState = DeepReadonly<{
  settings: ExtensionSettings;
  authMode: AuthMode;
  expiresAt: number | null;
  guilds: SharedGuild[];
  selectedGuild: SharedGuild | null;
  redirectUri: string;
  lastError: string | null;
}>;

/** Content-script status snapshot for a single 7TV emote page (never contains tokens). */
export type ContentEmoteStatus = Readonly<{
  emoteId: string;
  configured: boolean;
  signedIn: boolean;
  guildId: string | null;
  guildName: string | null;
  inCatalog: boolean;
  canManageEmotes: boolean;
  error: string | null;
}>;

/** Discriminated-union request messages sent to the background service worker. */
export type ExtensionRequest =
  | Readonly<{ type: 'getState' }>
  | Readonly<{ type: 'saveSettings'; serverUrl: string; clientId: string }>
  | Readonly<{ type: 'signIn' }>
  | Readonly<{ type: 'signOut' }>
  | Readonly<{ type: 'setManualToken'; token: string }>
  | Readonly<{ type: 'listGuilds' }>
  | Readonly<{ type: 'selectGuild'; guildId: string }>
  | Readonly<{ type: 'readCatalog'; guildId?: string }>
  | Readonly<{ type: 'searchSevenTv'; mode: DiscoveryMode; page: number; filter: EmoteFilter }>
  | Readonly<{ type: 'addEmote'; emoteId: string; guildId?: string }>
  | Readonly<{ type: 'removeEmote'; emoteId: string; guildId?: string }>
  | Readonly<{ type: 'getContentStatus'; emoteId: string }>;

/** Structured error payload returned by the background service worker. */
type ExtensionErrorPayload = Readonly<{ ok: false; kind: ApiErrorKind; message: string }>;

/** Discriminated-union response envelope returned by the background service worker. */
export type ExtensionResponse =
  | ExtensionErrorPayload
  | Readonly<{ ok: true; type: 'getState'; state: ExtensionPublicState }>
  | Readonly<{ ok: true; type: 'saveSettings'; state: ExtensionPublicState }>
  | Readonly<{ ok: true; type: 'signIn'; state: ExtensionPublicState }>
  | Readonly<{ ok: true; type: 'signOut'; state: ExtensionPublicState }>
  | Readonly<{ ok: true; type: 'setManualToken'; state: ExtensionPublicState }>
  | Readonly<{ ok: true; type: 'listGuilds'; guilds: readonly SharedGuild[] }>
  | Readonly<{ ok: true; type: 'selectGuild'; state: ExtensionPublicState }>
  | Readonly<{ ok: true; type: 'readCatalog'; catalog: CatalogPage; guildId: string }>
  | Readonly<{ ok: true; type: 'searchSevenTv'; page: DiscoveryPage }>
  | Readonly<{ ok: true; type: 'addEmote'; result: AddEmoteResponse; guildId: string }>
  | Readonly<{ ok: true; type: 'removeEmote'; result: RemoveEmoteResponse; guildId: string }>
  | Readonly<{ ok: true; type: 'getContentStatus'; status: ContentEmoteStatus }>;
