/**
 * Strict runtime validators, URL normalizers, and wire JSON parsers for `/app/v1` and 7TV v4.
 */

import type {
  AddEmoteResponse,
  CatalogEmote,
  CatalogPage,
  DiscoveryEmote,
  DiscoveryMode,
  DiscoveryPage,
  EmoteFilter,
  GuildsResponse,
  RemoveEmoteResponse,
  SharedGuild
} from './types.ts';

const SEVENTV_HEX_ID_PATTERN = /^[0-9a-fA-F]{24}$/u;
const SEVENTV_ALNUM_ID_PATTERN = /^[0-9a-zA-Z]{26}$/u;
const SEVENTV_EMOTE_PATH_PATTERN = /^\/emotes\/(?<emoteId>[0-9a-zA-Z]{24,26})(?:\/.*)?$/u;
const DISCORD_CLIENT_ID_PATTERN = /^[0-9]{17,20}$/u;
const BEARER_TOKEN_PATTERN = /^[A-Za-z0-9_.\-~+/=]{1,2048}$/u;
const CONTROL_CHAR_PATTERN = /\p{Cc}/u;

const DISCOVERY_PAGE_SIZE = 24 as const;
const MAX_EMOTE_NAME_CODEPOINTS = 80 as const;
const MAX_EMOTE_TAGS = 32 as const;
const DISCOVERY_FORMATS = ['webp', 'avif', 'png', 'gif'] as const;
const TILE_SIZES = ['2x', '1x', '3x', '4x'] as const;
const PREVIEW_SIZES = ['4x', '3x', '2x', '1x'] as const;
const DISCOVERY_QUERY =
  'query Discover($query: String, $page: Int!, $perPage: Int!, $sort: Sort!, $filters: Filters, $tags: Tags) { emotes { search(query: $query, page: $page, perPage: $perPage, sort: $sort, filters: $filters, tags: $tags) { pageCount items { id defaultName tags flags { animated nsfw private publicListed defaultZeroWidth } images { url } } } } }' as const;

/** Normalized Botge server URL and matching Chrome host-permission origin pattern. */
export type NormalizedServerUrl = Readonly<{ baseUrl: string; originPattern: string }>;

/** Parsed error body returned by `/app/v1` endpoints. */
export type ParsedApiErrorBody = Readonly<{ message: string; code: string | null }>;

function asRecord(value: unknown): Readonly<Record<string, unknown>> | null {
  if (typeof value !== 'object' || value === null || Array.isArray(value)) {
    return null;
  }
  return Object.fromEntries(Object.entries(value));
}

function getString(record: Readonly<Record<string, unknown>>, key: string): string | null {
  const value = record[key];
  return typeof value === 'string' ? value : null;
}

function getBoolean(record: Readonly<Record<string, unknown>>, key: string): boolean | null {
  const value = record[key];
  return typeof value === 'boolean' ? value : null;
}

function getStringArray(
  record: Readonly<Record<string, unknown>>,
  key: string
): readonly string[] | null {
  const value = record[key];
  if (!Array.isArray(value)) {
    return null;
  }
  const result: string[] = [];
  for (const item of value) {
    if (typeof item !== 'string') {
      return null;
    }
    result.push(item);
  }
  return result;
}

/**
 * Checks whether a string is a valid 7TV emote or set identifier (24 hex or 26 alphanumeric).
 *
 * @param id - Candidate identifier.
 * @returns `true` when the identifier matches Botge's accepted 7TV ID grammar.
 */
export function isValidSevenTvId(id: string): boolean {
  return SEVENTV_HEX_ID_PATTERN.test(id) || SEVENTV_ALNUM_ID_PATTERN.test(id);
}

/**
 * Extracts a validated 7TV emote ID from a `https://7tv.app/emotes/<id>` page URL.
 *
 * @param rawUrl - Candidate browser tab URL.
 * @returns Validated emote ID, or `null` when the URL is not a 7TV emote page.
 */
export function parseSevenTvEmoteUrl(rawUrl: string): string | null {
  let parsed: URL;
  try {
    parsed = new URL(rawUrl);
  } catch {
    return null;
  }
  if (parsed.protocol !== 'https:' || parsed.hostname !== '7tv.app') {
    return null;
  }
  const match = SEVENTV_EMOTE_PATH_PATTERN.exec(parsed.pathname);
  const emoteId = match?.groups?.['emoteId'];
  if (emoteId === undefined || !isValidSevenTvId(emoteId)) {
    return null;
  }
  return emoteId;
}

/**
 * Validates and normalizes a Botge server base URL (`https://...` or loopback `http://`).
 *
 * @param raw - User-entered server URL.
 * @returns Normalized base URL (no trailing slash) and Chrome `origins` match pattern.
 */
export function normalizeServerUrl(raw: string): NormalizedServerUrl {
  const trimmed = raw.trim();
  if (trimmed.length === 0) {
    throw new Error('Enter your Botge server URL.');
  }
  const hasScheme = /^[a-zA-Z][a-zA-Z0-9+.-]*:/u.test(trimmed);
  const candidate =
    !hasScheme && trimmed.includes('.') && !/\s/u.test(trimmed) ? `https://${trimmed}` : trimmed;
  let parsed: URL;
  try {
    parsed = new URL(candidate);
  } catch (error) {
    throw new Error('Enter a valid Botge server URL (for example https://botge.example.com).', {
      cause: error
    });
  }
  const isHttps = parsed.protocol === 'https:';
  const isLoopbackHttp =
    parsed.protocol === 'http:'
    && (parsed.hostname === '127.0.0.1' || parsed.hostname === 'localhost');
  if (!isHttps && !isLoopbackHttp) {
    throw new Error('Botge server URL must use HTTPS (or HTTP on localhost / 127.0.0.1).');
  }
  if (parsed.username.length > 0 || parsed.password.length > 0) {
    throw new Error('Botge server URL must not include embedded credentials.');
  }
  if (parsed.search.length > 0 || parsed.hash.length > 0) {
    throw new Error('Botge server URL must not include query parameters or fragments.');
  }
  const normalizedPath = parsed.pathname.replace(/\/+$/u, '').replace(/\/app\/v1$/u, '');
  const baseUrl = `${parsed.origin}${normalizedPath}`;
  const originPattern = `${parsed.protocol}//${parsed.hostname}/*`;
  return { baseUrl, originPattern };
}

/**
 * Checks whether a Discord application ID is a 17-20 digit snowflake string.
 *
 * @param raw - Candidate application ID.
 * @returns `true` if valid.
 */
export function isValidDiscordClientId(raw: string): boolean {
  return DISCORD_CLIENT_ID_PATTERN.test(raw.trim());
}

/**
 * Validates a bearer token against the exact rules enforced by `botge-activity`.
 *
 * @param raw - Candidate token string.
 * @returns `true` if the token is 1-2048 permitted ASCII characters.
 */
export function isValidBearerToken(raw: string): boolean {
  return BEARER_TOKEN_PATTERN.test(raw);
}

/**
 * Converts a relative `/7tv-cdn/...` image path into a validated `https://cdn.7tv.app/...` URL.
 *
 * @param path - Relative path returned by Botge or 7TV discovery.
 * @returns Absolute CDN URL string, or `null` if the path is unsafe or invalid.
 */
export function resolveCdnImageUrl(path: string): string | null {
  if (!path.startsWith('/7tv-cdn/') || path.includes('\\') || path.includes('..')) {
    return null;
  }
  const rest = path.slice('/7tv-cdn/'.length);
  if (rest.length === 0 || /\s/u.test(rest)) {
    return null;
  }
  try {
    const url = new URL(`https://cdn.7tv.app/${rest}`);
    return url.protocol === 'https:' && url.hostname === 'cdn.7tv.app' ? url.toString() : null;
  } catch {
    return null;
  }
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
  const query = filter.query.trim().toLowerCase();
  const terms = splitTagTerms(filter.tagsInput).map((term): string => term.toLowerCase());
  return emotes.filter((emote: CatalogEmote): boolean => {
    if (query.length > 0 && !emote.name.toLowerCase().includes(query)) {
      return false;
    }
    if (filter.motion === 'animated' && !emote.animated) {
      return false;
    }
    if (filter.motion === 'static' && emote.animated) {
      return false;
    }
    if (filter.overlay === 'overlaying' && !emote.overlaying) {
      return false;
    }
    if (filter.overlay === 'regular' && emote.overlaying) {
      return false;
    }
    return terms.every((needle): boolean =>
      emote.tags.some((tag): boolean => tag.toLowerCase().includes(needle))
    );
  });
}

function parseSharedGuild(raw: unknown): SharedGuild {
  const record = asRecord(raw);
  if (record === null) {
    throw new Error('Malformed guild entry in Botge response.');
  }
  const id = getString(record, 'id');
  const name = getString(record, 'name');
  const administrator = getBoolean(record, 'administrator');
  const rawIcon = record['icon'];
  const iconValid = rawIcon === null || rawIcon === undefined || typeof rawIcon === 'string';
  if (id === null || name === null || administrator === null || !iconValid) {
    throw new Error('Malformed guild fields in Botge response.');
  }
  return { id, name, icon: typeof rawIcon === 'string' ? rawIcon : null, administrator };
}

/**
 * Parses and validates a `POST /app/v1/guilds` JSON response.
 *
 * @param raw - Parsed JSON value.
 * @returns Validated guild list response.
 */
export function parseGuildsResponse(raw: unknown): GuildsResponse {
  const record = asRecord(raw);
  const guildsRaw = record?.['guilds'];
  if (!Array.isArray(guildsRaw)) {
    throw new Error('Malformed Botge guilds response.');
  }
  return { guilds: guildsRaw.map(parseSharedGuild) };
}

function parseCatalogEmote(raw: unknown): CatalogEmote {
  const record = asRecord(raw);
  if (record === null) {
    throw new Error('Malformed emote entry in Botge catalog.');
  }
  const name = getString(record, 'name');
  const source = getString(record, 'source');
  const image = getString(record, 'image');
  const animated = getBoolean(record, 'animated');
  const overlaying = getBoolean(record, 'overlaying');
  const added = getBoolean(record, 'added') ?? false;
  const tags = getStringArray(record, 'tags') ?? [];
  if (
    name === null
    || source === null
    || image === null
    || animated === null
    || overlaying === null
  ) {
    throw new Error('Malformed emote fields in Botge catalog.');
  }
  const preview = getString(record, 'preview');
  const sevenTVId = getString(record, 'sevenTVId');
  const composeToken = getString(record, 'composeToken');
  return {
    name,
    source,
    image,
    ...(preview === null ? {} : { preview }),
    animated,
    overlaying,
    tags: [...tags],
    added,
    ...(sevenTVId === null ? {} : { sevenTVId }),
    ...(composeToken === null ? {} : { composeToken })
  };
}

/**
 * Parses and validates a `POST /app/v1/catalog` JSON response.
 *
 * @param raw - Parsed JSON value.
 * @returns Validated catalog page.
 */
export function parseCatalogPage(raw: unknown): CatalogPage {
  const record = asRecord(raw);
  if (record === null) {
    throw new Error('Malformed Botge catalog response.');
  }
  const message = getString(record, 'message');
  const emotesRaw = record['emotes'];
  const canManageEmotes = getBoolean(record, 'canManageEmotes');
  const canComposeDiscovery = getBoolean(record, 'canComposeDiscovery');
  if (
    message === null
    || !Array.isArray(emotesRaw)
    || canManageEmotes === null
    || canComposeDiscovery === null
  ) {
    throw new Error('Malformed Botge catalog fields.');
  }
  return {
    message,
    emotes: emotesRaw.map(parseCatalogEmote),
    canManageEmotes,
    canComposeDiscovery
  };
}

/**
 * Parses and validates a `POST /app/v1/emotes` JSON response.
 *
 * @param raw - Parsed JSON value.
 * @returns Validated add-emote response.
 */
export function parseAddEmoteResponse(raw: unknown): AddEmoteResponse {
  const record = asRecord(raw);
  const message = record === null ? null : getString(record, 'message');
  const added = record === null ? null : getBoolean(record, 'added');
  if (message === null || added === null) {
    throw new Error('Malformed Botge add-emote response.');
  }
  return { message, added };
}

/**
 * Parses and validates a `POST /app/v1/emotes/remove` JSON response.
 *
 * @param raw - Parsed JSON value.
 * @returns Validated remove-emote response.
 */
export function parseRemoveEmoteResponse(raw: unknown): RemoveEmoteResponse {
  const record = asRecord(raw);
  const message = record === null ? null : getString(record, 'message');
  const removed = record === null ? null : getBoolean(record, 'removed');
  if (message === null || removed === null) {
    throw new Error('Malformed Botge remove-emote response.');
  }
  return { message, removed };
}

/**
 * Parses an optional JSON error body from `/app/v1`.
 *
 * @param raw - Parsed JSON value.
 * @returns Extracted message and optional error code, or `null` when absent.
 */
export function parseApiErrorBody(raw: unknown): ParsedApiErrorBody | null {
  const record = asRecord(raw);
  if (record === null) {
    return null;
  }
  const message = getString(record, 'message');
  if (message === null || message.trim().length === 0) {
    return null;
  }
  const code = getString(record, 'code');
  return { message, code };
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
  const sortBy = mode === 'trending' ? 'TRENDING_WEEKLY' : 'TOP_ALL_TIME';
  const animated =
    filter.motion === 'any' ? null
    : filter.motion === 'animated' ? true
    : false;
  const defaultZeroWidth =
    filter.overlay === 'any' ? null
    : filter.overlay === 'overlaying' ? true
    : false;
  const tagTerms = splitTagTerms(filter.tagsInput);
  const tags = tagTerms.length === 0 ? null : { match: 'ALL', tags: [...tagTerms] };
  return {
    query: DISCOVERY_QUERY,
    variables: {
      query: filter.query.trim(),
      page,
      perPage: DISCOVERY_PAGE_SIZE,
      sort: { sortBy, order: 'DESCENDING' },
      filters: { nsfw: false, animated, defaultZeroWidth },
      tags
    }
  };
}

function isAcceptableEmoteName(name: string): boolean {
  if (name.trim().length === 0 || CONTROL_CHAR_PATTERN.test(name)) {
    return false;
  }
  return Array.from(name).length <= MAX_EMOTE_NAME_CODEPOINTS;
}

function readDiscoveryTags(raw: unknown): string[] {
  if (!Array.isArray(raw)) {
    return [];
  }
  const tags: string[] = [];
  for (const entry of raw) {
    if (typeof entry !== 'string') {
      continue;
    }
    const trimmed = entry.trim();
    if (trimmed.length === 0 || tags.length >= MAX_EMOTE_TAGS) {
      continue;
    }
    if (!tags.includes(trimmed)) {
      tags.push(trimmed);
    }
  }
  return tags;
}

function pickImagePath(
  urls: Readonly<Pick<ReadonlySet<string>, 'has'>>,
  id: string,
  sizes: readonly string[]
): string | null {
  for (const size of sizes) {
    for (const format of DISCOVERY_FORMATS) {
      const path = `/emote/${id}/${size}.${format}`;
      if (urls.has(`https://cdn.7tv.app${path}`)) {
        return `/7tv-cdn${path}`;
      }
    }
  }
  return null;
}

function parseDiscoveryItem(raw: unknown): DiscoveryEmote | null {
  const record = asRecord(raw);
  if (record === null) {
    return null;
  }
  const id = getString(record, 'id');
  const name = getString(record, 'defaultName');
  const flags = asRecord(record['flags']);
  if (id === null || !isValidSevenTvId(id) || name === null || !isAcceptableEmoteName(name)) {
    return null;
  }
  if (flags === null) {
    return null;
  }
  const nsfw = getBoolean(flags, 'nsfw');
  const isPrivate = getBoolean(flags, 'private');
  const publicListed = getBoolean(flags, 'publicListed');
  const animated = getBoolean(flags, 'animated');
  if (nsfw !== false || isPrivate !== false || publicListed !== true || animated === null) {
    return null;
  }
  const overlay = getBoolean(flags, 'defaultZeroWidth') ?? false;
  const imagesRaw = record['images'];
  const urls = new Set<string>();
  if (Array.isArray(imagesRaw)) {
    for (const entry of imagesRaw) {
      const imgRecord = asRecord(entry);
      const url = imgRecord === null ? null : getString(imgRecord, 'url');
      if (url !== null) {
        urls.add(url);
      }
    }
  }
  const image = pickImagePath(urls, id, TILE_SIZES);
  if (image === null) {
    return null;
  }
  const candidatePreview = pickImagePath(urls, id, PREVIEW_SIZES);
  const preview = candidatePreview !== null && candidatePreview !== image ? candidatePreview : null;
  return { id, name, image, preview, animated, overlay, tags: readDiscoveryTags(record['tags']) };
}

/**
 * Parses a 7TV v4 GraphQL discovery JSON payload and filters out unsafe or unlisted emotes.
 *
 * @param raw - Parsed JSON response from `https://7tv.io/v4/gql`.
 * @returns Validated page count and filtered discovery emotes.
 */
export function parseSevenTvPage(raw: unknown): DiscoveryPage {
  const root = asRecord(raw);
  if (root === null) {
    throw new Error('Malformed 7TV response.');
  }
  if (Object.hasOwn(root, 'errors')) {
    throw new Error('7TV returned an error response.');
  }
  const data = asRecord(root['data']);
  const emotesObj = data === null ? null : asRecord(data['emotes']);
  const search = emotesObj === null ? null : asRecord(emotesObj['search']);
  if (search === null) {
    throw new Error('Malformed 7TV response.');
  }
  const { pageCount, items } = search;
  if (
    typeof pageCount !== 'number'
    || !Number.isInteger(pageCount)
    || pageCount < 0
    || !Array.isArray(items)
  ) {
    throw new Error('Malformed 7TV response.');
  }
  const emotes: DiscoveryEmote[] = [];
  for (const item of items) {
    const parsed = parseDiscoveryItem(item);
    if (parsed !== null) {
      emotes.push(parsed);
    }
  }
  return { pageCount, emotes };
}
