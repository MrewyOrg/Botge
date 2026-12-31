/**
 * Bounded HTTP clients for Botge's `/app/v1` companion API and 7TV v4 GraphQL discovery.
 */

import type { FetchLike } from './oauth.ts';
import type {
  AddEmoteResponse,
  ApiErrorKind,
  CatalogPage,
  DiscoveryMode,
  DiscoveryPage,
  EmoteFilter,
  GuildsResponse,
  RemoveEmoteResponse
} from './types.ts';
import {
  buildSevenTvDiscoveryRequest,
  parseAddEmoteResponse,
  parseApiErrorBody,
  parseCatalogPage,
  parseGuildsResponse,
  parseRemoveEmoteResponse,
  parseSevenTvPage
} from './validation.ts';

/** Public 7TV v4 GraphQL discovery endpoint. */
const SEVENTV_GQL_ENDPOINT = 'https://7tv.io/v4/gql' as const;

const API_TIMEOUT_MS = 20_000 as const;
const MAX_API_BYTES = 4 * 1024 * 1024;

/** Typed error raised by {@link BotgeApiClient} and {@link SevenTvApiClient}. */
export class BotgeApiError extends Error {
  public readonly kind: ApiErrorKind;

  /**
   * Creates a typed API error.
   *
   * @param kind - Categorized failure reason.
   * @param message - Concise user-facing error text.
   * @param options - Optional underlying cause.
   */
  public constructor(kind: ApiErrorKind, message: string, options?: Readonly<{ cause?: unknown }>) {
    super(message, options);
    this.name = 'BotgeApiError';
    this.kind = kind;
  }
}

type BoundedResponse = Readonly<{
  headers: Readonly<Pick<Headers, 'get'>>;
  body: Readonly<Pick<ReadableStream<Uint8Array>, 'getReader'>> | null;
  text: () => Promise<string>;
}>;

async function readBoundedText(response: BoundedResponse): Promise<string> {
  const lengthHeader = response.headers.get('content-length');
  if (lengthHeader !== null) {
    const declared = Number(lengthHeader);
    if (Number.isFinite(declared) && declared > MAX_API_BYTES) {
      throw new BotgeApiError('malformed', 'Server response exceeded maximum allowed size.');
    }
  }
  if (response.body === null) {
    const text = await response.text();
    if (new TextEncoder().encode(text).byteLength > MAX_API_BYTES) {
      throw new BotgeApiError('malformed', 'Server response exceeded maximum allowed size.');
    }
    return text;
  }
  const reader = response.body.getReader();
  const chunks: Uint8Array[] = [];
  let total = 0;
  try {
    for (;;) {
      const { done, value } = await reader.read();
      if (done) {
        break;
      }
      total += value.byteLength;
      if (total > MAX_API_BYTES) {
        await reader.cancel();
        throw new BotgeApiError('malformed', 'Server response exceeded maximum allowed size.');
      }
      chunks.push(value);
    }
  } finally {
    reader.releaseLock();
  }
  const merged = new Uint8Array(total);
  let offset = 0;
  for (const chunk of chunks) {
    merged.set(chunk, offset);
    offset += chunk.byteLength;
  }
  return new TextDecoder().decode(merged);
}

async function readJsonSafe(response: BoundedResponse): Promise<unknown> {
  const text = await readBoundedText(response);
  if (text.length === 0) {
    return null;
  }
  const value: unknown = JSON.parse(text);
  return value;
}

function mapStatusToError(status: number, body: unknown): BotgeApiError {
  const parsed = parseApiErrorBody(body);
  const message = parsed?.message ?? `Botge returned HTTP ${status}.`;
  if (parsed?.code === 'oauth_expired' || status === 401) {
    return new BotgeApiError('oauth_expired', message);
  }
  if (status === 400) {
    return new BotgeApiError('invalid_input', message);
  }
  if (status === 403) {
    return new BotgeApiError('forbidden', message);
  }
  if (status === 404) {
    return new BotgeApiError('not_found', message);
  }
  if (status === 409) {
    return new BotgeApiError('conflict', message);
  }
  if (status === 429) {
    return new BotgeApiError('rate_limited', message);
  }
  if (status >= 500) {
    return new BotgeApiError('unavailable', message);
  }
  return new BotgeApiError('malformed', message);
}

/** HTTP client for Botge's bearer-authenticated `/app/v1` endpoints. */
export class BotgeApiClient {
  private readonly baseUrl: string;
  private readonly fetchFn: FetchLike;

  /**
   * Constructs a client targeting a normalized Botge server base URL.
   *
   * @param baseUrl - Server base URL without a trailing slash.
   * @param fetchFn - Fetch implementation (injectable for tests).
   */
  public constructor(baseUrl: string, fetchFn: FetchLike = globalThis.fetch) {
    this.baseUrl = baseUrl.replace(/\/+$/u, '');
    this.fetchFn = fetchFn;
  }

  /**
   * Lists Discord servers the authenticated caller shares with Botge (`POST /app/v1/guilds`).
   *
   * @param token - Discord OAuth2 bearer access token.
   * @returns Shared guild list.
   */
  public async listGuilds(token: string): Promise<GuildsResponse> {
    return this.postJson(token, '/guilds', parseGuildsResponse);
  }

  /**
   * Loads the guild's emote catalog and caller capabilities (`POST /app/v1/catalog`).
   *
   * @param token - Discord OAuth2 bearer access token.
   * @param guildId - Target guild ID.
   * @returns Catalog page and capability flags.
   */
  public async readCatalog(token: string, guildId: string): Promise<CatalogPage> {
    return this.postJson(token, '/catalog', parseCatalogPage, { guildId });
  }

  /**
   * Adds one 7TV emote to a guild (`POST /app/v1/emotes`).
   *
   * @param token - Discord OAuth2 bearer access token.
   * @param guildId - Target guild ID.
   * @param emoteId - 7TV emote ID to add.
   * @returns Server confirmation payload.
   */
  public async addEmote(
    token: string,
    guildId: string,
    emoteId: string
  ): Promise<AddEmoteResponse> {
    return this.postJson(token, '/emotes', parseAddEmoteResponse, { guildId, emoteId });
  }

  /**
   * Removes an individually added 7TV emote from a guild (`POST /app/v1/emotes/remove`).
   *
   * @param token - Discord OAuth2 bearer access token.
   * @param guildId - Target guild ID.
   * @param emoteId - 7TV emote ID to remove.
   * @returns Server confirmation payload.
   */
  public async removeEmote(
    token: string,
    guildId: string,
    emoteId: string
  ): Promise<RemoveEmoteResponse> {
    return this.postJson(token, '/emotes/remove', parseRemoveEmoteResponse, { guildId, emoteId });
  }

  private async postJson<T>(
    token: string,
    path: string,
    parser: (raw: unknown) => T,
    payload?: Readonly<Record<string, unknown>>
  ): Promise<T> {
    const url = `${this.baseUrl}/app/v1${path}`;
    const headers: Record<string, string> = {
      Authorization: `Bearer ${token}`,
      Accept: 'application/json'
    };
    if (payload !== undefined) {
      headers['Content-Type'] = 'application/json';
    }
    let response: Response;
    try {
      response = await this.fetchFn(url, {
        method: 'POST',
        headers,
        ...(payload === undefined ? {} : { body: JSON.stringify(payload) }),
        redirect: 'error',
        signal: AbortSignal.timeout(API_TIMEOUT_MS)
      });
    } catch (error) {
      throw new BotgeApiError('network', 'Could not reach the Botge server.', { cause: error });
    }
    let parsedBody: unknown;
    try {
      parsedBody = await readJsonSafe(response);
    } catch (error) {
      if (error instanceof BotgeApiError) {
        throw error;
      }
      if (!response.ok) {
        throw mapStatusToError(response.status, null);
      }
      throw new BotgeApiError('malformed', 'Botge returned malformed JSON.', { cause: error });
    }
    if (!response.ok) {
      throw mapStatusToError(response.status, parsedBody);
    }
    try {
      return parser(parsedBody);
    } catch (error) {
      throw new BotgeApiError(
        'malformed',
        error instanceof Error ? error.message : 'Malformed Botge response.',
        { cause: error }
      );
    }
  }
}

/** HTTP client for public 7TV v4 GraphQL emote discovery. */
export class SevenTvApiClient {
  private readonly endpoint: string;
  private readonly fetchFn: FetchLike;

  /**
   * Constructs a 7TV discovery client.
   *
   * @param endpoint - GraphQL endpoint URL.
   * @param fetchFn - Fetch implementation (injectable for tests).
   */
  public constructor(
    endpoint: string = SEVENTV_GQL_ENDPOINT,
    fetchFn: FetchLike = globalThis.fetch
  ) {
    this.endpoint = endpoint;
    this.fetchFn = fetchFn;
  }

  /**
   * Fetches one page of Trending or Top public 7TV emotes.
   *
   * @param mode - Ranking mode.
   * @param page - 1-based page number.
   * @param filter - Search and facet filters.
   * @returns Parsed and sanitized discovery page.
   */
  public async fetchDiscoveryPage(
    mode: DiscoveryMode,
    page: number,
    filter: EmoteFilter
  ): Promise<DiscoveryPage> {
    const requestBody = buildSevenTvDiscoveryRequest(mode, page, filter);
    let response: Response;
    try {
      response = await this.fetchFn(this.endpoint, {
        method: 'POST',
        headers: { 'Content-Type': 'application/json', 'Accept': 'application/json' },
        body: JSON.stringify(requestBody),
        redirect: 'error',
        signal: AbortSignal.timeout(API_TIMEOUT_MS)
      });
    } catch (error) {
      throw new BotgeApiError('network', 'Could not reach 7TV.', { cause: error });
    }
    if (!response.ok) {
      throw new BotgeApiError('unavailable', '7TV is unavailable. Try again shortly.');
    }
    let json: unknown;
    try {
      json = await readJsonSafe(response);
    } catch (error) {
      if (error instanceof BotgeApiError) {
        throw error;
      }
      throw new BotgeApiError('malformed', '7TV returned malformed JSON.', { cause: error });
    }
    try {
      return parseSevenTvPage(json);
    } catch (error) {
      throw new BotgeApiError(
        'malformed',
        error instanceof Error ? error.message : 'Malformed 7TV response.',
        { cause: error }
      );
    }
  }
}
