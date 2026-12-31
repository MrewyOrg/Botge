/**
 * Strict runtime validators, URL normalizers, and wire JSON parsers backed by `botge-client-wasm`.
 */

import type {
  AddEmoteResponse,
  CatalogEmote,
  CatalogPage,
  DiscoveryMode,
  DiscoveryPage,
  EmoteFilter,
  GuildsResponse,
  RemoveEmoteResponse
} from './types.ts';
import {
  buildSevenTvDiscoveryRequestWasm,
  filterCatalogEmotesWasm,
  isValidBearerTokenWasm,
  isValidDiscordClientIdWasm,
  isValidSevenTvIdWasm,
  normalizeServerUrlWasm,
  parseAddEmoteResponseWasm,
  parseCatalogPageWasm,
  parseGuildsResponseWasm,
  parseRemoveEmoteResponseWasm,
  parseSevenTvEmoteUrlWasm,
  parseSevenTvPageWasm,
  resolveCdnImageUrlWasm
} from './wasm-core.ts';

/** Normalized Botge server URL and matching Chrome host-permission origin pattern. */
export type NormalizedServerUrl = Readonly<{ baseUrl: string; originPattern: string }>;

/** Parsed error body returned by `/app/v1` endpoints. */
export type ParsedApiErrorBody = Readonly<{ message: string; code: string | null }>;

/**
 * Checks whether a string is a valid 7TV emote or set identifier (24 hex or 26 alphanumeric).
 *
 * @param id - Candidate identifier.
 * @returns `true` when the identifier matches Botge's accepted 7TV ID grammar.
 */
export function isValidSevenTvId(id: string): boolean {
  return isValidSevenTvIdWasm(id);
}

/**
 * Extracts a validated 7TV emote ID from a `https://7tv.app/emotes/<id>` page URL.
 *
 * @param rawUrl - Candidate browser tab URL.
 * @returns Validated emote ID, or `null` when the URL is not a 7TV emote page.
 */
export function parseSevenTvEmoteUrl(rawUrl: string): string | null {
  return parseSevenTvEmoteUrlWasm(rawUrl);
}

/**
 * Validates and normalizes a Botge server base URL (`https://...` or loopback `http://`).
 *
 * @param raw - User-entered server URL.
 * @returns Normalized base URL (no trailing slash) and Chrome `origins` match pattern.
 */
export function normalizeServerUrl(raw: string): NormalizedServerUrl {
  return normalizeServerUrlWasm(raw);
}

/**
 * Checks whether a Discord application ID is a 17-20 digit snowflake string.
 *
 * @param raw - Candidate application ID.
 * @returns `true` if valid.
 */
export function isValidDiscordClientId(raw: string): boolean {
  return isValidDiscordClientIdWasm(raw);
}

/**
 * Validates a bearer token against the exact rules enforced by `botge-activity`.
 *
 * @param raw - Candidate token string.
 * @returns `true` if the token is 1-2048 permitted ASCII characters.
 */
export function isValidBearerToken(raw: string): boolean {
  return isValidBearerTokenWasm(raw);
}

/**
 * Converts a relative `/7tv-cdn/...` image path into a validated `https://cdn.7tv.app/...` URL.
 *
 * @param path - Relative path returned by Botge or 7TV discovery.
 * @returns Absolute CDN URL string, or `null` if the path is unsafe or invalid.
 */
export function resolveCdnImageUrl(path: string): string | null {
  return resolveCdnImageUrlWasm(path);
}

/**
 * Splits a comma-separated tag input string into trimmed, non-empty terms.
 *
 * @param tagsInput - Raw tag filter input.
 * @returns Trimmed non-empty tag terms.
 */
export function splitTagTerms(tagsInput: string): readonly string[] {
  return tagsInput
    .split(',')
    .map((term): string => term.trim())
    .filter((term): boolean => term.length > 0);
}

/**
 * Filters a guild catalog list according to query, tags, motion, and overlay criteria.
 *
 * @param emotes - Full catalog entries returned by `/app/v1/catalog`.
 * @param filter - Active filter settings.
 * @returns Filtered subset preserving original order.
 */
export function filterCatalogEmotes(
  emotes: readonly CatalogEmote[],
  filter: EmoteFilter
): readonly CatalogEmote[] {
  return filterCatalogEmotesWasm(emotes, filter);
}

/**
 * Parses and validates a `POST /app/v1/guilds` JSON response.
 *
 * @param raw - Parsed JSON value.
 * @returns Validated guild list response.
 */
export function parseGuildsResponse(raw: unknown): GuildsResponse {
  return parseGuildsResponseWasm(raw);
}

/**
 * Parses and validates a `POST /app/v1/catalog` JSON response.
 *
 * @param raw - Parsed JSON value.
 * @returns Validated catalog page.
 */
export function parseCatalogPage(raw: unknown): CatalogPage {
  return parseCatalogPageWasm(raw);
}

/**
 * Parses and validates a `POST /app/v1/emotes` JSON response.
 *
 * @param raw - Parsed JSON value.
 * @returns Validated add-emote response.
 */
export function parseAddEmoteResponse(raw: unknown): AddEmoteResponse {
  return parseAddEmoteResponseWasm(raw);
}

/**
 * Parses and validates a `POST /app/v1/emotes/remove` JSON response.
 *
 * @param raw - Parsed JSON value.
 * @returns Validated remove-emote response.
 */
export function parseRemoveEmoteResponse(raw: unknown): RemoveEmoteResponse {
  return parseRemoveEmoteResponseWasm(raw);
}

/**
 * Parses an optional JSON error body from `/app/v1`.
 *
 * @param raw - Parsed JSON value.
 * @returns Extracted message and optional error code, or `null` when absent.
 */
export function parseApiErrorBody(raw: unknown): ParsedApiErrorBody | null {
  if (typeof raw !== 'object' || raw === null || Array.isArray(raw)) {
    return null;
  }
  const record: Readonly<Record<string, unknown>> = Object.fromEntries(Object.entries(raw));
  const { message, code } = record;
  if (typeof message !== 'string' || message.trim().length === 0) {
    return null;
  }
  return { message, code: typeof code === 'string' ? code : null };
}

/**
 * Builds the 7TV v4 GraphQL request body for public emote discovery.
 *
 * @param mode - Trending weekly or top all time ranking.
 * @param page - 1-based page number.
 * @param filter - Search query, tags, motion, and overlay filters.
 * @returns JSON-serializable GraphQL request object.
 */
export function buildSevenTvDiscoveryRequest(
  mode: DiscoveryMode,
  page: number,
  filter: EmoteFilter
): Readonly<Record<string, unknown>> {
  return buildSevenTvDiscoveryRequestWasm(mode, page, filter);
}

/**
 * Parses a 7TV v4 GraphQL discovery JSON payload and filters out unsafe or unlisted emotes.
 *
 * @param raw - Parsed JSON response from `https://7tv.io/v4/gql`.
 * @returns Validated page count and filtered discovery emotes.
 */
export function parseSevenTvPage(raw: unknown): DiscoveryPage {
  return parseSevenTvPageWasm(raw);
}
