/**
 * Shared Chrome runtime messaging helper with strict response validation (zero unsafe casts).
 */

import type {
  AddEmoteResponse,
  ApiErrorKind,
  AuthMode,
  CatalogEmote,
  CatalogPage,
  ContentEmoteStatus,
  DiscoveryPage,
  ExtensionPublicState,
  ExtensionRequest,
  ExtensionResponse,
  GuildsResponse,
  RemoveEmoteResponse,
  SharedGuild
} from './types.ts';

/**
 * Type guard verifying an error code is safe to log or propagate.
 *
 * @param value - Candidate error kind string.
 * @returns `true` if `value` is a recognized {@link ApiErrorKind}.
 */
export function isApiErrorKind(value: string): value is ApiErrorKind {
  return (
    value === 'oauth_expired'
    || value === 'invalid_input'
    || value === 'forbidden'
    || value === 'not_found'
    || value === 'conflict'
    || value === 'rate_limited'
    || value === 'unavailable'
    || value === 'network'
    || value === 'malformed'
  );
}

function asRecord(value: unknown): Readonly<Record<string, unknown>> | null {
  if (typeof value !== 'object' || value === null || Array.isArray(value)) {
    return null;
  }
  return Object.fromEntries(Object.entries(value));
}

function parseSharedGuildOrNull(raw: unknown): SharedGuild | null {
  const record = asRecord(raw);
  if (record === null) {
    return null;
  }
  const { id, name, icon, administrator } = record;
  if (
    typeof id !== 'string'
    || typeof name !== 'string'
    || (icon !== null && icon !== undefined && typeof icon !== 'string')
    || typeof administrator !== 'boolean'
  ) {
    return null;
  }
  return { id, name, icon: typeof icon === 'string' ? icon : null, administrator };
}

function parseGuildList(raw: unknown): GuildsResponse {
  const record = asRecord(raw);
  const guildsRaw = record?.['guilds'];
  if (!Array.isArray(guildsRaw)) {
    throw new Error('Malformed Botge guilds response.');
  }
  const guilds: SharedGuild[] = [];
  for (const item of guildsRaw) {
    const guild = parseSharedGuildOrNull(item);
    if (guild === null) {
      throw new Error('Malformed guild entry.');
    }
    guilds.push(guild);
  }
  return { guilds };
}

function parseStringList(raw: unknown): readonly string[] | null {
  if (!Array.isArray(raw)) {
    return null;
  }
  const out: string[] = [];
  for (const item of raw) {
    if (typeof item !== 'string') {
      return null;
    }
    out.push(item);
  }
  return out;
}

function parseCatalogEntry(raw: unknown): CatalogEmote {
  const record = asRecord(raw);
  if (record === null) {
    throw new Error('Malformed emote entry.');
  }
  const { name, source, image, animated, overlaying, added, preview, sevenTVId, composeToken } =
    record;
  const tags = parseStringList(record['tags']) ?? ([] as const);
  if (
    typeof name !== 'string'
    || typeof source !== 'string'
    || typeof image !== 'string'
    || typeof animated !== 'boolean'
    || typeof overlaying !== 'boolean'
  ) {
    throw new Error('Malformed emote fields.');
  }
  return {
    name,
    source,
    image,
    ...(typeof preview === 'string' ? { preview } : {}),
    animated,
    overlaying,
    tags: [...tags],
    added: typeof added === 'boolean' ? added : false,
    ...(typeof sevenTVId === 'string' ? { sevenTVId } : {}),
    ...(typeof composeToken === 'string' ? { composeToken } : {})
  };
}

function parseCatalogPayload(raw: unknown): CatalogPage {
  const record = asRecord(raw);
  if (record === null) {
    throw new Error('Malformed catalog response.');
  }
  const { message, emotes, canManageEmotes, canComposeDiscovery } = record;
  if (
    typeof message !== 'string'
    || !Array.isArray(emotes)
    || typeof canManageEmotes !== 'boolean'
    || typeof canComposeDiscovery !== 'boolean'
  ) {
    throw new Error('Malformed catalog fields.');
  }
  return { message, emotes: emotes.map(parseCatalogEntry), canManageEmotes, canComposeDiscovery };
}

function parseAddPayload(raw: unknown): AddEmoteResponse {
  const record = asRecord(raw);
  const message = record?.['message'];
  const added = record?.['added'];
  if (typeof message !== 'string' || typeof added !== 'boolean') {
    throw new Error('Malformed add-emote response.');
  }
  return { message, added };
}

function parseRemovePayload(raw: unknown): RemoveEmoteResponse {
  const record = asRecord(raw);
  const message = record?.['message'];
  const removed = record?.['removed'];
  if (typeof message !== 'string' || typeof removed !== 'boolean') {
    throw new Error('Malformed remove-emote response.');
  }
  return { message, removed };
}

function parseAuthMode(value: unknown): AuthMode | null {
  return value === 'signed_out' || value === 'oauth' || value === 'manual_token' ? value : null;
}

function parsePublicState(raw: unknown): ExtensionPublicState | null {
  const record = asRecord(raw);
  const settings = record === null ? null : asRecord(record['settings']);
  const authMode = record === null ? null : parseAuthMode(record['authMode']);
  const guildsRaw = record?.['guilds'];
  if (record === null || settings === null || authMode === null || !Array.isArray(guildsRaw)) {
    return null;
  }
  const { serverUrl, clientId, selectedGuildId } = settings;
  const { expiresAt, redirectUri, lastError } = record;
  if (
    typeof serverUrl !== 'string'
    || typeof clientId !== 'string'
    || typeof selectedGuildId !== 'string'
    || (expiresAt !== null && typeof expiresAt !== 'number')
    || typeof redirectUri !== 'string'
    || (lastError !== null && typeof lastError !== 'string')
  ) {
    return null;
  }
  const guilds: SharedGuild[] = [];
  for (const item of guildsRaw) {
    const guild = parseSharedGuildOrNull(item);
    if (guild === null) {
      return null;
    }
    guilds.push(guild);
  }
  const selectedRaw = record['selectedGuild'];
  const selectedGuild = selectedRaw === null ? null : parseSharedGuildOrNull(selectedRaw);
  if (selectedRaw !== null && selectedGuild === null) {
    return null;
  }
  return {
    settings: { serverUrl, clientId, selectedGuildId },
    authMode,
    expiresAt,
    guilds,
    selectedGuild,
    redirectUri,
    lastError
  };
}

function parseContentStatus(raw: unknown): ContentEmoteStatus | null {
  const record = asRecord(raw);
  if (record === null) {
    return null;
  }
  const { emoteId, configured, signedIn, guildId, guildName, inCatalog, canManageEmotes, error } =
    record;
  if (
    typeof emoteId !== 'string'
    || typeof configured !== 'boolean'
    || typeof signedIn !== 'boolean'
    || (guildId !== null && typeof guildId !== 'string')
    || (guildName !== null && typeof guildName !== 'string')
    || typeof inCatalog !== 'boolean'
    || typeof canManageEmotes !== 'boolean'
    || (error !== null && typeof error !== 'string')
  ) {
    return null;
  }
  return { emoteId, configured, signedIn, guildId, guildName, inCatalog, canManageEmotes, error };
}

type MutableDiscoveryEmote = {
  id: string;
  name: string;
  image: string;
  preview: string | null;
  animated: boolean;
  overlay: boolean;
  tags: string[];
};

function parseDiscoveryList(rawItems: readonly unknown[]): MutableDiscoveryEmote[] {
  const result: MutableDiscoveryEmote[] = [];
  for (const item of rawItems) {
    const record = asRecord(item);
    if (record === null) {
      throw new Error('Malformed discovery item.');
    }
    const { id, name, image, preview, animated, overlay, tags: tagsRaw } = record;
    if (
      typeof id !== 'string'
      || typeof name !== 'string'
      || typeof image !== 'string'
      || (preview !== null && typeof preview !== 'string')
      || typeof animated !== 'boolean'
      || typeof overlay !== 'boolean'
      || !Array.isArray(tagsRaw)
    ) {
      throw new Error('Malformed discovery item fields.');
    }
    const tags: string[] = [];
    for (const tag of tagsRaw) {
      if (typeof tag !== 'string') {
        throw new Error('Malformed discovery tag.');
      }
      tags.push(tag);
    }
    result.push({ id, name, image, preview, animated, overlay, tags });
  }
  return result;
}

function parseSevenTvFallback(raw: unknown): DiscoveryPage {
  const root = asRecord(raw);
  const data = root === null ? null : asRecord(root['data']);
  const emotesObj = data === null ? null : asRecord(data['emotes']);
  const search = emotesObj === null ? null : asRecord(emotesObj['search']);
  if (
    search === null
    || typeof search['pageCount'] !== 'number'
    || !Number.isInteger(search['pageCount'])
    || search['pageCount'] < 0
    || !Array.isArray(search['items'])
  ) {
    throw new Error('Malformed 7TV response.');
  }
  return { pageCount: search['pageCount'], emotes: parseDiscoveryList(search['items']) };
}

/**
 * Validates an untrusted response returned by `chrome.runtime.sendMessage`.
 *
 * @param raw - Unknown deserialized payload from the background worker.
 * @returns Validated {@link ExtensionResponse}.
 */
export function parseExtensionResponse(raw: unknown): ExtensionResponse {
  const record = asRecord(raw);
  if (record === null) {
    return { ok: false, kind: 'malformed', message: 'Unexpected extension response.' };
  }
  if (record['ok'] === false) {
    const kindRaw = record['kind'];
    const messageRaw = record['message'];
    const kind = typeof kindRaw === 'string' && isApiErrorKind(kindRaw) ? kindRaw : 'malformed';
    const message =
      typeof messageRaw === 'string' && messageRaw.length > 0 ?
        messageRaw
      : 'Extension request failed.';
    return { ok: false, kind, message };
  }
  if (record['ok'] !== true) {
    return { ok: false, kind: 'malformed', message: 'Unexpected extension response.' };
  }
  const { type } = record;
  if (
    type === 'getState'
    || type === 'saveSettings'
    || type === 'signIn'
    || type === 'signOut'
    || type === 'setManualToken'
    || type === 'selectGuild'
  ) {
    const state = parsePublicState(record['state']);
    return state === null ?
        { ok: false, kind: 'malformed', message: 'Malformed extension state response.' }
      : { ok: true, type, state };
  }
  try {
    if (type === 'listGuilds') {
      return { ok: true, type, guilds: parseGuildList({ guilds: record['guilds'] }).guilds };
    }
    if (type === 'readCatalog' && typeof record['guildId'] === 'string') {
      return {
        ok: true,
        type,
        catalog: parseCatalogPayload(record['catalog']),
        guildId: record['guildId']
      };
    }
    if (type === 'searchSevenTv') {
      const pageRaw = asRecord(record['page']);
      if (
        pageRaw !== null
        && typeof pageRaw['pageCount'] === 'number'
        && Array.isArray(pageRaw['emotes'])
      ) {
        return {
          ok: true,
          type,
          page: { pageCount: pageRaw['pageCount'], emotes: parseDiscoveryList(pageRaw['emotes']) }
        };
      }
      return { ok: true, type, page: parseSevenTvFallback(record['page']) };
    }
    if (type === 'addEmote' && typeof record['guildId'] === 'string') {
      return {
        ok: true,
        type,
        result: parseAddPayload(record['result']),
        guildId: record['guildId']
      };
    }
    if (type === 'removeEmote' && typeof record['guildId'] === 'string') {
      return {
        ok: true,
        type,
        result: parseRemovePayload(record['result']),
        guildId: record['guildId']
      };
    }
  } catch {
    return { ok: false, kind: 'malformed', message: 'Malformed extension response payload.' };
  }
  if (type === 'getContentStatus') {
    const status = parseContentStatus(record['status']);
    return status === null ?
        { ok: false, kind: 'malformed', message: 'Malformed content status response.' }
      : { ok: true, type, status };
  }
  return { ok: false, kind: 'malformed', message: 'Unknown extension response type.' };
}

/**
 * Sends a typed request to the background service worker via `chrome.runtime.sendMessage`.
 *
 * @param request - Typed request message.
 * @returns Validated response envelope.
 */
export async function sendExtensionMessage(request: ExtensionRequest): Promise<ExtensionResponse> {
  let raw: unknown;
  try {
    raw = await chrome.runtime.sendMessage(request);
  } catch {
    return {
      ok: false,
      kind: 'network',
      message: 'Could not reach the Botge extension background worker. Reload and try again.'
    };
  }
  return parseExtensionResponse(raw);
}
