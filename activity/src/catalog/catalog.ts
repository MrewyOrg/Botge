/* Validates catalog snapshots and applies local filters without changing catalog order. */

import type { DeepReadonly } from 'ts-essentials';

import {
  emoteTagsWasm,
  filterEmotesWasm,
  parseCatalogWasm,
  parseEmoteTagsWasm,
  parseServerCatalogWasm
} from '../wasm-core.ts';

/**
 * Emote metadata accepted by catalog parsing or public discovery.
 *
 * @remarks
 * Entries are snapshots. Optional compose tokens and 7TV IDs enable the corresponding UI
 * actions; their absence does not make an emote invalid for browsing.
 *
 * @see {@link parseCatalog}
 */
export type BrowserEmote = DeepReadonly<{
  name: string;
  source: string;
  image: string;
  /** A larger image for the preview dialog; absent when the catalog image is the largest. */
  preview?: string;
  animated: boolean;
  added?: boolean;
  overlaying?: boolean;
  tags?: readonly string[];
  /** A single command-input token; absent when direct composition is unavailable. */
  composeToken?: string;
  sevenTVId?: string;
}>;

/** A server catalog page: the emotes and what this member may do with them. */
export type ServerCatalog = DeepReadonly<{
  emotes: readonly BrowserEmote[];
  canManageEmotes: boolean;
  canComposeDiscovery: boolean;
}>;

/**
 * Normalizes provider tags without reordering their first occurrences.
 *
 * @param value - Untrusted tag values.
 * @returns Up to 32 distinct nonempty strings after trimming; other values are ignored.
 */
export function parseEmoteTags(value: readonly unknown[]): readonly string[] {
  return parseEmoteTagsWasm(value);
}

/**
 * Validates a complete demo or server catalog before it reaches the UI.
 *
 * @remarks
 * Demo images must use local emote paths. Server images must use canonical mapped CDN paths.
 * Legacy zero-width metadata is accepted, while malformed entries reject the whole snapshot.
 *
 * @param input - Untrusted JSON catalog array.
 * @param server - Selects server validation and metadata; defaults to false for demo entries.
 * @returns Validated entries in their original order, with normalized labels and tags.
 * @throws `Error` if the catalog or any required entry field is invalid.
 * @see {@link BrowserEmote}
 */
export function parseCatalog(input: unknown, server = false): readonly BrowserEmote[] {
  return parseCatalogWasm(input, server);
}

/**
 * The server catalog page, or the error text the page shows.
 *
 * A missing emote list is the failure the catalog read already reported.
 *
 * @param payload - Untrusted catalog response.
 * @returns The validated page, or the message to show.
 * @throws `Error` when an emote entry is malformed.
 */
export function parseServerCatalog(payload: unknown): ServerCatalog | string {
  return parseServerCatalogWasm(payload);
}

/**
 * Combines built-in labels with provider tags.
 *
 * @param emote - Validated catalog or discovery entry.
 * @returns Distinct provider, motion, overlay, added-state, and custom tags in display order.
 */
export function emoteTags(emote: BrowserEmote): readonly string[] {
  return emoteTagsWasm(emote);
}

/**
 * Parses comma-separated tag search terms.
 *
 * @param value - User-entered tag filter.
 * @returns Up to 12 nonempty lowercase terms after trimming.
 */
export function tagTerms(value: string): readonly string[] {
  return value
    .toLowerCase()
    .split(',')
    .map((term) => term.trim())
    .filter(Boolean)
    .slice(0, 12);
}

/**
 * Applies catalog filters while preserving catalog order.
 *
 * @remarks
 * Name and tag matching ignore case. Each tag term must occur in at least one of the
 * emote's built-in or provider tags. Empty categorical filters accept all values.
 *
 * @param emotes - Validated catalog snapshot.
 * @param query - Name substring; surrounding whitespace is ignored.
 * @param motion - Animated or static filter value, or an empty string.
 * @param addedOnly - Requires an individually added emote when true; defaults to false.
 * @param overlay - Overlaying or regular filter value; defaults to no filter.
 * @param tags - Comma-separated tag substrings; defaults to no tag filter.
 * @returns Entries matching every active filter.
 *
 * @example
 * ```ts
 * filterEmotes(catalog, 'wave', 'animated', false, 'overlaying', 'dance,greeting');
 * ```
 */
export function filterEmotes(
  emotes: readonly BrowserEmote[],
  query: string,
  motion: string,
  addedOnly = false,
  overlay = '',
  tags = ''
): readonly BrowserEmote[] {
  return filterEmotesWasm(emotes, query, motion, addedOnly, overlay, tags);
}
