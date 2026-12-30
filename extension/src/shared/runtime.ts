/**
 * Shared Chrome runtime messaging helper with strict response validation (zero unsafe casts).
 */

import { isApiErrorKind } from '../background/controller.ts';
import type {
  AuthMode,
  ContentEmoteStatus,
  ExtensionPublicState,
  ExtensionRequest,
  ExtensionResponse,
  SharedGuild
} from './types.ts';
import {
  parseAddEmoteResponse,
  parseCatalogPage,
  parseGuildsResponse,
  parseRemoveEmoteResponse,
  parseSevenTvPage
} from './validation.ts';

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
    || (icon !== null && typeof icon !== 'string')
    || typeof administrator !== 'boolean'
  ) {
    return null;
  }
  return { id, name, icon, administrator };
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
      return { ok: true, type, guilds: parseGuildsResponse({ guilds: record['guilds'] }).guilds };
    }
    if (type === 'readCatalog' && typeof record['guildId'] === 'string') {
      return {
        ok: true,
        type,
        catalog: parseCatalogPage(record['catalog']),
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
      return { ok: true, type, page: parseSevenTvPage(record['page']) };
    }
    if (type === 'addEmote' && typeof record['guildId'] === 'string') {
      return {
        ok: true,
        type,
        result: parseAddEmoteResponse(record['result']),
        guildId: record['guildId']
      };
    }
    if (type === 'removeEmote' && typeof record['guildId'] === 'string') {
      return {
        ok: true,
        type,
        result: parseRemoveEmoteResponse(record['result']),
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
