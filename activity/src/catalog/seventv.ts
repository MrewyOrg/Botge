/* Fetches public 7TV discovery pages and accepts preview media only from the expected CDN. */

import type { DeepReadonly, MarkRequired } from 'ts-essentials';

import type { BrowserEmote } from './catalog.ts';
import { buildDiscoveryRequestWasm, parseDiscoveryPageWasm } from '../wasm-core.ts';

/** Public 7TV rankings supported by the discovery browser. */
export type DiscoveryMode = 'trending' | 'top';

/**
 * Validates a discovery page and discards unsafe or malformed emote entries.
 *
 * @remarks
 * Entries must be public, listed, non-private, and non-NSFW. Preview URLs must match the
 * expected 7TV CDN path. Invalid page metadata rejects the page rather than hiding a failure.
 *
 * @param data - Untrusted GraphQL JSON response.
 * @param embedded - Rewrites accepted previews to the Activity's CDN mapping when true.
 * @returns Accepted emotes and the provider's page count.
 * @throws `Error` if GraphQL reports errors or the page structure is invalid.
 */
export function parseDiscoveryPage(
  data: unknown,
  embedded: boolean
): DeepReadonly<{ emotes: readonly MarkRequired<BrowserEmote, 'sevenTVId'>[]; pageCount: number }> {
  return parseDiscoveryPageWasm(data, embedded);
}

/**
 * Fetches one public discovery page within a 12-second HTTP deadline.
 *
 * @remarks
 * A caller abort cancels the request alongside the deadline. Embedded Activities use mapped
 * proxy routes; standalone previews contact the public 7TV endpoints.
 *
 * @param mode - Ranking to request.
 * @param page - One-based provider page number.
 * @param query - Name search text; surrounding whitespace is removed.
 * @param motion - Animated or static filter value, or an empty string.
 * @param embedded - Uses Activity URL mappings when true.
 * @param signal - Cancels a superseded discovery request.
 * @param overlay - Overlaying or regular filter value; defaults to no filter.
 * @param tags - Comma-separated tag terms; defaults to no tag filter.
 * @returns The validated page from {@link parseDiscoveryPage}.
 * @throws `Error` if the HTTP request or page validation fails.
 * @throws `DOMException` if the request is aborted or exceeds its deadline.
 */
export async function fetchDiscoveryPage(
  mode: DiscoveryMode,
  page: number,
  query: string,
  motion: string,
  embedded: boolean,
  signal: Readonly<AbortSignal>,
  overlay = '',
  tags = ''
): Promise<ReturnType<typeof parseDiscoveryPage>> {
  const payload = buildDiscoveryRequestWasm(mode, page, query, motion, overlay, tags);
  const { query: gqlQuery, variables } = payload;
  const raw = JSON.stringify({
    query: gqlQuery,
    variables: {
      query: query.trim(),
      page,
      perPage: 24,
      sort: {
        sortBy: mode === 'trending' ? 'TRENDING_WEEKLY' : 'TOP_ALL_TIME',
        order: 'DESCENDING'
      },
      filters: {
        nsfw: false,
        animated: motion === '' ? undefined : motion === 'animated',
        defaultZeroWidth: overlay === '' ? undefined : overlay === 'overlaying'
      },
      tags: variables['tags'] ?? undefined
    }
  });
  // Discord's embedded browser reaches 7TV through the Activity URL mapping.
  const response = await fetch(embedded ? '/7tv-api/v4/gql' : 'https://7tv.io/v4/gql', {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: raw,
    signal: AbortSignal.any([signal, AbortSignal.timeout(12_000)])
  });
  if (!response.ok) throw new Error('7TV discovery request failed.');
  return parseDiscoveryPage((await response.json()) as unknown, embedded);
}
