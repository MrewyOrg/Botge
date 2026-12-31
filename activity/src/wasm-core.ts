/* Typed adapter around the compiled `botge-client-wasm` WebAssembly core for Activity. */

import type { DeepReadonly, MarkRequired } from 'ts-essentials';

import wasmUrl from '../../crates/botge-client-wasm/pkg/botge_client_wasm_bg.wasm?url';
import init, {
  blur_radius,
  build_discovery_request,
  evaluate_game_snapshot,
  filter_catalog_emotes,
  format_hint_slots,
  initSync,
  is_compose_token,
  is_valid_seventv_id,
  limited_guess,
  map_http_error,
  normalize_api_base_url,
  normalize_border_hex,
  parse_activity_access_token,
  parse_catalog_snapshot,
  parse_emote_changes,
  parse_emote_tags,
  parse_game_message,
  parse_game_room_code,
  parse_server_catalog,
  parse_seventv_page,
  resolve_cdn_image_url,
  resolve_discovery_against_catalog,
  room_code_from_random_bytes,
  synthetic_tags,
  validate_oauth_callback,
  validate_snowflake,
  WasmAuthSession,
  WasmCatalogSyncState,
  WasmDiscoveryCache,
  WasmGuessState,
  WasmWatchReducer,
  watch_delay_ms,
  watch_ws_url
} from '../../crates/botge-client-wasm/pkg/botge_client_wasm.js';
import type { BrowserEmote, ServerCatalog } from './catalog/catalog.ts';
import type { GameMessage, GamePhase, GameState } from './game/game-state.ts';
import { isRecord } from './validation.ts';

let initialized = false;
let readyPromise: Promise<void> | undefined;

function tryInitPrecompiled(): boolean {
  const precompiled: unknown = Reflect.get(globalThis, '__botgeWasmModule');
  if (precompiled instanceof WebAssembly.Module) {
    initSync({ module: precompiled });
    initialized = true;
    return true;
  }
  return false;
}

tryInitPrecompiled();

/** Marks the WebAssembly module as initialized (used by Node/Vitest `initSync` test setup). */
export function markWasmInitialized(): void {
  initialized = true;
}

/**
 * Initializes the compiled `botge-client-wasm` module once in browser environments.
 *
 * @param loader - Optional custom initializer override for tests.
 * @returns Promise resolving when the WASM module is ready.
 */
export async function ensureWasmReady(
  loader: (url: string) => Promise<unknown> = async (url) => init({ module_or_path: url })
): Promise<void> {
  if (initialized || tryInitPrecompiled()) return;
  readyPromise ??= loader(wasmUrl)
    .then(() => {
      initialized = true;
    })
    .catch((err: unknown) => {
      readyPromise = undefined;
      throw err;
    });
  await readyPromise;
}

/** Resets initialization tracking in unit tests. */
export function resetWasmReadyForTest(): void {
  initialized = false;
  readyPromise = undefined;
}

/** Unwraps a `{ ok, data, message }` JSON outcome string returned by `botge-client-wasm`. */
export function unwrapOutcome(raw: string): unknown {
  const parsed: unknown = JSON.parse(raw);
  if (isRecord(parsed) && parsed['ok'] === true) return parsed['data'];
  throw new Error(
    isRecord(parsed) && typeof parsed['message'] === 'string' ?
      parsed['message']
    : 'Unexpected WASM core error.'
  );
}

function asObj(value: unknown): Readonly<Record<string, unknown>> {
  return isRecord(value) ? value : {};
}

function asList(value: unknown): readonly unknown[] {
  return Array.isArray(value) ? value : ([] as const);
}

/** Extracts the `effects` list from a serialized `WatchTransition` outcome. */
export function unwrapWatchEffects(raw: string): readonly Readonly<Record<string, unknown>>[] {
  return asList(asObj(unwrapOutcome(raw))['effects']).filter(isRecord);
}

function readStringArray(
  record: Readonly<Record<string, unknown>>,
  key: string
): readonly string[] {
  return asList(record[key]).filter((item): item is string => typeof item === 'string');
}

function decodeCatalogEmote(raw: unknown, original?: unknown): BrowserEmote {
  const rec = asObj(raw);
  const orig = isRecord(original) ? original : rec;
  const added = Object.hasOwn(orig, 'added') ? rec['added'] === true : undefined;
  const overlaying =
    Object.hasOwn(orig, 'overlaying') || Object.hasOwn(orig, 'zeroWidth') ?
      rec['overlaying'] === true
    : undefined;
  const tags = Object.hasOwn(orig, 'tags') ? readStringArray(rec, 'tags') : undefined;
  return {
    name: String(rec['name']),
    source: String(rec['source']),
    image: String(rec['image']),
    ...(typeof rec['preview'] === 'string' ? { preview: rec['preview'] } : {}),
    animated: rec['animated'] === true,
    ...(added === undefined ? {} : { added }),
    ...(typeof rec['sevenTVId'] === 'string' ? { sevenTVId: rec['sevenTVId'] } : {}),
    ...(overlaying === undefined ? {} : { overlaying }),
    ...(tags === undefined ? {} : { tags }),
    ...(typeof rec['composeToken'] === 'string' ? { composeToken: rec['composeToken'] } : {})
  };
}

function decodeDiscoveryEmote(raw: unknown): MarkRequired<BrowserEmote, 'sevenTVId'> {
  const rec = asObj(raw);
  const tags = readStringArray(rec, 'tags');
  return {
    name: String(rec['name']),
    source: '7TV',
    image: String(rec['image']),
    ...(typeof rec['preview'] === 'string' ? { preview: rec['preview'] } : {}),
    animated: rec['animated'] === true,
    sevenTVId: String(rec['id']),
    ...(rec['overlay'] === true ? { overlaying: true } : {}),
    ...(tags.length > 0 ? { tags } : {})
  };
}

function decodeGamePhase(value: unknown): GamePhase {
  switch (value) {
    case 'lobby':
    case 'loading':
    case 'ready':
    case 'round':
    case 'reveal':
    case 'final':
      return value;
    default:
      throw new Error('Invalid game phase.');
  }
}

function decodeGameState(raw: unknown): GameState {
  const rec = asObj(raw);
  const players: { readonly id: string; readonly score: number }[] = [];
  for (const player of asList(rec['players'])) {
    if (isRecord(player)) {
      players.push({ id: String(player['id']), score: Number(player['score']) });
    }
  }
  const guesses: { readonly id: string; readonly text: string }[] = [];
  for (const guess of asList(rec['guesses'])) {
    if (isRecord(guess)) {
      guesses.push({ id: String(guess['id']), text: String(guess['text']) });
    }
  }
  return {
    phase: decodeGamePhase(rec['phase']),
    round: Number(rec['round']),
    rounds: Number(rec['rounds']),
    roundMs: Number(rec['roundMs']),
    players,
    guesses,
    ...(typeof rec['hint'] === 'string' ? { hint: rec['hint'] } : {}),
    ...(typeof rec['image'] === 'string' ? { image: rec['image'] } : {}),
    ...(typeof rec['remainingMs'] === 'number' ? { remainingMs: rec['remainingMs'] } : {}),
    ...(typeof rec['answer'] === 'string' ? { answer: rec['answer'] } : {}),
    ...(typeof rec['winner'] === 'string' ? { winner: rec['winner'] } : {}),
    ...(typeof rec['points'] === 'number' ? { points: rec['points'] } : {}),
    ...(typeof rec['notice'] === 'string' ? { notice: rec['notice'] } : {})
  };
}

/** Validates a 7TV emote or set ID via `botge-client-wasm`. */
export function isValidSevenTvIdWasm(id: string): boolean {
  return is_valid_seventv_id(id);
}

/** Validates whether a token is eligible as a `/emote-compose` token via `botge-client-wasm`. */
export function isComposeTokenWasm(token: string): boolean {
  return is_compose_token(token);
}

/** Normalizes up to 32 distinct trimmed emote tags via `botge-client-wasm`. */
export function parseEmoteTagsWasm(value: readonly unknown[]): readonly string[] {
  return asList(unwrapOutcome(parse_emote_tags(JSON.stringify(value)))).filter(
    (tag): tag is string => typeof tag === 'string'
  );
}

/** Validates a demo or server emote catalog snapshot via `botge-client-wasm`. */
export function parseCatalogWasm(input: unknown, server: boolean): readonly BrowserEmote[] {
  if (!Array.isArray(input)) throw new Error('Expected an emote catalog array.');
  const data = asList(
    unwrapOutcome(parse_catalog_snapshot(JSON.stringify(input), server ? 'server' : 'demo'))
  );
  return data.map((entry, index) => decodeCatalogEmote(entry, input[index]));
}

/** Validates a `/app/v1/catalog` payload via `botge-client-wasm`. */
export function parseServerCatalogWasm(payload: unknown): ServerCatalog | string {
  if (!isRecord(payload)) return 'Could not load server emotes.';
  const rawEmotes = asList(payload['emotes']);
  const data = asObj(unwrapOutcome(parse_server_catalog(JSON.stringify(payload))));
  if (data['kind'] === 'message') return String(data['message']);
  const page = asObj(data['page']);
  return {
    emotes: asList(page['emotes']).map((entry, index) =>
      decodeCatalogEmote(entry, rawEmotes[index])
    ),
    canManageEmotes: page['canManageEmotes'] === true,
    canComposeDiscovery: page['canComposeDiscovery'] === true
  };
}

/** Combines built-in synthetic labels and provider tags via `botge-client-wasm`. */
export function emoteTagsWasm(emote: BrowserEmote): readonly string[] {
  const builtIn = asList(
    unwrapOutcome(
      synthetic_tags(
        JSON.stringify({
          name: emote.name,
          source: emote.source,
          image: emote.image,
          animated: emote.animated,
          overlaying: emote.overlaying === true,
          added: emote.added === true,
          tags: emote.tags ?? []
        })
      )
    )
  ).filter((tag): tag is string => typeof tag === 'string');
  return [...new Set([...builtIn, ...(emote.tags ?? [])])];
}

/** Filters catalog emotes using `botge-client-wasm` matching rules. */
export function filterEmotesWasm(
  emotes: readonly BrowserEmote[],
  query: string,
  motion: string,
  addedOnly: boolean,
  overlay: string,
  tags: string
): readonly BrowserEmote[] {
  const filter = {
    query,
    tagsInput: tags,
    motion: motion === 'animated' || motion === 'static' ? motion : ('any' as const),
    overlay: overlay === 'overlaying' || overlay === 'regular' ? overlay : ('any' as const),
    addedOnly,
    includeSyntheticTags: true,
    maxTagTerms: 12
  } as const;
  const serializedEmotes = emotes.map((emote) => ({
    ...emote,
    overlaying: emote.overlaying === true,
    added: emote.added === true,
    tags: emote.tags ?? []
  }));
  const data = asList(
    unwrapOutcome(filter_catalog_emotes(JSON.stringify(serializedEmotes), JSON.stringify(filter)))
  );
  return data.map((entry) => {
    const rec = asObj(entry);
    const idx = emotes.findIndex(
      (item) =>
        item.name === rec['name']
        && item.image === rec['image']
        && item.sevenTVId === rec['sevenTVId']
    );
    return decodeCatalogEmote(entry, emotes[idx]);
  });
}

/** Builds a 7TV v4 GraphQL discovery request payload via `botge-client-wasm`. */
export function buildDiscoveryRequestWasm(
  mode: 'trending' | 'top',
  page: number,
  query: string,
  motion: string,
  overlay: string,
  tags: string
): Readonly<{ query: string; variables: Readonly<Record<string, unknown>> }> {
  const filter = {
    query,
    tagsInput: tags,
    motion: motion === 'animated' || motion === 'static' ? motion : ('any' as const),
    overlay: overlay === 'overlaying' || overlay === 'regular' ? overlay : ('any' as const),
    addedOnly: false,
    includeSyntheticTags: true,
    maxTagTerms: 12
  } as const;
  const data = asObj(unwrapOutcome(build_discovery_request(mode, page, JSON.stringify(filter))));
  return { query: String(data['query']), variables: asObj(data['variables']) };
}

/** Parses a 7TV v4 GraphQL discovery response via `botge-client-wasm`. */
export function parseDiscoveryPageWasm(
  data: unknown,
  embedded: boolean
): DeepReadonly<{ emotes: readonly MarkRequired<BrowserEmote, 'sevenTVId'>[]; pageCount: number }> {
  const raw = JSON.stringify(data ?? null);
  const parsed = asObj(
    unwrapOutcome(parse_seventv_page(raw, embedded ? 'relative_proxy' : 'absolute_cdn'))
  );
  return {
    pageCount: Number(parsed['pageCount']),
    emotes: asList(parsed['emotes']).map(decodeDiscoveryEmote)
  };
}

/** Validates a `/app/v1/emotes/batch` array against requested IDs via `botge-client-wasm`. */
export function readEmoteChangesWasm(
  changes: readonly unknown[],
  ids: readonly string[]
): { readonly succeeded: ReadonlySet<string>; readonly failure: string } {
  const rec = asObj(
    unwrapOutcome(parse_emote_changes(JSON.stringify(changes), JSON.stringify(ids)))
  );
  return {
    succeeded: new Set(readStringArray(rec, 'succeeded')),
    failure: typeof rec['failure'] === 'string' ? rec['failure'] : ''
  };
}

/** Parses `/botge-api/auth` response via `botge-client-wasm`. */
export function parseActivityAccessTokenWasm(
  status: number,
  bodyText: string,
  nowMs: number
): Readonly<{ value: string; expiresAtMs: number }> {
  const rec = asObj(
    unwrapOutcome(parse_activity_access_token(status, bodyText, BigInt(Math.floor(nowMs))))
  );
  return { value: String(rec['value']), expiresAtMs: Number(rec['expiresAtMs']) };
}

/** Truncates a typed guess to the active round's hint length in Unicode scalars via WASM. */
export function limitedGuessWasm(
  state: Pick<GameState, 'phase' | 'hint'> | undefined,
  typed: string
): string {
  return String(unwrapOutcome(limited_guess(state?.phase, state?.hint, typed)));
}

/** Validates a decoded Guess WebSocket frame via `botge-client-wasm`. */
export function parseGameMessageWasm(value: unknown): GameMessage | undefined {
  if (!isRecord(value)) return undefined;
  const parsed: unknown = JSON.parse(parse_game_message(JSON.stringify(value)));
  if (!isRecord(parsed) || parsed['ok'] !== true) return undefined;
  const msg = asObj(parsed['data']);
  switch (msg['type']) {
    case 'state':
      return { type: 'state', state: decodeGameState(msg['state']) };
    case 'wrong':
      return { type: 'wrong' };
    case 'error':
      return { type: 'error', message: String(msg['message']) };
    default:
      return undefined;
  }
}

/** Computes Guess image blur radius in pixels via `botge-client-wasm`. */
export function blurAtWasm(remainingMs: number, roundMs: number): number {
  return blur_radius(remainingMs, roundMs);
}

export {
  evaluate_game_snapshot,
  format_hint_slots,
  map_http_error,
  normalize_api_base_url,
  normalize_border_hex,
  parse_game_room_code,
  resolve_cdn_image_url,
  resolve_discovery_against_catalog,
  room_code_from_random_bytes,
  validate_oauth_callback,
  validate_snowflake,
  WasmAuthSession,
  WasmCatalogSyncState,
  WasmDiscoveryCache,
  WasmGuessState,
  WasmWatchReducer,
  watch_delay_ms,
  watch_ws_url
};
