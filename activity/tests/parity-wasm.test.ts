// @vitest-environment jsdom

import { readFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

import { expect, test, vi } from 'vitest';

import { parseEmoteTags, parseServerCatalog, tagTerms } from '../src/catalog/catalog.ts';
import { createEmoteActions } from '../src/catalog/emote-actions.ts';
import { resetActivityDocument } from './fixtures/dom.ts';
import {
  buildDiscoveryRequestWasm,
  ensureWasmReady,
  evaluate_game_snapshot,
  format_hint_slots,
  map_http_error,
  normalize_api_base_url,
  normalize_border_hex,
  parse_game_room_code,
  parseActivityAccessTokenWasm,
  parseDiscoveryPageWasm,
  parseGameMessageWasm,
  resetWasmReadyForTest,
  resolve_cdn_image_url,
  resolve_discovery_against_catalog,
  room_code_from_random_bytes,
  unwrapOutcome,
  unwrapWatchEffects,
  validate_oauth_callback,
  validate_snowflake,
  WasmAuthSession,
  WasmCatalogSyncState,
  WasmDiscoveryCache,
  WasmGuessState,
  WasmWatchReducer,
  watch_delay_ms,
  watch_ws_url
} from '../src/wasm-core.ts';
import {
  parse_add_emote_response,
  parse_border_response,
  parse_catalog_history_response,
  parse_catalog_preview,
  parse_discord_token_response,
  parse_emote_changes_strict,
  parse_emote_settings_response,
  parse_game_message,
  parse_game_ticket,
  parse_guilds_response,
  parse_remove_emote_response,
  parse_restored_catalog_response,
  parse_seventv_emote_url,
  parse_voice_settings_response,
  parse_watch_event,
  parse_watch_ticket
} from '../../crates/botge-client-wasm/pkg/botge_client_wasm.js';

const FIXTURES_ROOT: string = join(dirname(fileURLToPath(import.meta.url)), '../../tests/fixtures');

function readText(rel: string): string {
  return readFileSync(join(FIXTURES_ROOT, rel), 'utf8');
}

function readJson(rel: string): unknown {
  return JSON.parse(readText(rel)) as unknown;
}

function asObj(val: unknown): Readonly<Record<string, unknown>> {
  if (typeof val !== 'object' || val === null || Array.isArray(val)) {
    throw new TypeError(`Expected object, got ${String(val)}`);
  }
  return Object.fromEntries(Object.entries(val));
}

function asArr(val: unknown): readonly unknown[] {
  if (!Array.isArray(val)) throw new TypeError(`Expected array, got ${String(val)}`);
  return val;
}

function okData(raw: string): unknown {
  return unwrapOutcome(raw);
}

test('covers wasm-core browser loader, outcome error, and catalog helpers', async () => {
  resetWasmReadyForTest();
  const loader = vi.fn(async () => Promise.resolve());
  await ensureWasmReady(loader);
  await ensureWasmReady(loader);
  // Precompiled test module takes sync path in Vitest; verify retry recovery when async load rejects.
  const savedModule: unknown = Reflect.get(globalThis, '__botgeWasmModule');
  Reflect.deleteProperty(globalThis, '__botgeWasmModule');
  resetWasmReadyForTest();
  try {
    const failingLoader = vi.fn(async (): Promise<void> => {
      await Promise.resolve();
      throw new Error('transient fetch failure');
    });
    await expect(ensureWasmReady(failingLoader)).rejects.toThrow('transient fetch failure');
    const retryLoader = vi.fn(async (): Promise<void> => Promise.resolve());
    await ensureWasmReady(retryLoader);
    await ensureWasmReady(retryLoader);
    expect(failingLoader).toHaveBeenCalledTimes(1);
    expect(retryLoader).toHaveBeenCalledTimes(1);
  } finally {
    if (savedModule !== undefined) {
      Reflect.set(globalThis, '__botgeWasmModule', savedModule);
    }
    resetWasmReadyForTest();
    await ensureWasmReady();
  }
  expect(() => unwrapOutcome(JSON.stringify({ ok: false, message: 'boom' }))).toThrow('boom');
  expect(() => unwrapOutcome(JSON.stringify({ ok: false }))).toThrow('Unexpected WASM core error.');
  expect(unwrapWatchEffects(JSON.stringify({ ok: true, data: {} }))).toEqual([]);

  expect(parseEmoteTags([' a ', 'a', '', 42, 'b'])).toEqual(['a', 'b']);
  expect(tagTerms(' Dance, , Funny ')).toEqual(['dance', 'funny']);
  expect(parseServerCatalog(null)).toBe('Could not load server emotes.');
  expect(parseServerCatalog({ message: 'Offline.' })).toBe('Offline.');
  expect(() => buildDiscoveryRequestWasm('trending', 1, 'q', '', '', '')).not.toThrow();
  expect(() => parseDiscoveryPageWasm(null, true)).toThrow('Malformed 7TV response.');
  expect(parseGameMessageWasm({ type: 'unknown' })).toBeUndefined();
  expect(parseGameMessageWasm(null)).toBeUndefined();
  expect(() =>
    parseActivityAccessTokenWasm(
      401,
      JSON.stringify({ code: 'oauth_expired', message: 'Expired' }),
      0
    )
  ).toThrow('Expired');

  const resolved = okData(
    resolve_discovery_against_catalog(
      JSON.stringify([
        {
          id: '0123456789abcdef01234567',
          name: 'KEKW',
          image: '/7tv-cdn/emote/0123456789abcdef01234567/2x.webp',
          preview: null,
          animated: true,
          overlay: false,
          tags: []
        }
      ]),
      '[]',
      true
    )
  );
  expect(asArr(resolved)).toHaveLength(1);

  resetActivityDocument();
  const actions = createEmoteActions({
    request: vi.fn(async () => Promise.resolve({})),
    guildId: undefined,
    catalogGuildId: undefined,
    access: {
      setCatalog: vi.fn(),
      known: () => undefined,
      canChange: () => false,
      isBusy: () => false,
      setBusy: vi.fn(),
      setChanged: (e) => e
    },
    results: { mode: () => 'catalog', setCatalog: vi.fn() },
    selection: { entries: () => [], refresh: vi.fn(), removeSucceeded: vi.fn() },
    preview: { setBusy: vi.fn(), refreshActions: vi.fn() },
    report: vi.fn()
  });
  await actions.change(undefined, false, vi.fn());
  await actions.changeSelection(false);
});

test('decodes all #372 wire fixtures through compiled WASM', () => {
  expect(okData(parse_guilds_response(readText('wire/guilds.json')))).toBeDefined();
  expect(okData(parse_add_emote_response(JSON.stringify({ message: 'ok', added: true })))).toEqual({
    message: 'ok',
    added: true
  });
  expect(
    okData(parse_remove_emote_response(JSON.stringify({ message: 'ok', removed: true })))
  ).toEqual({ message: 'ok', removed: true });
  expect(
    asArr(okData(parse_emote_changes_strict(readText('wire/emote-changes.json'))))
  ).toHaveLength(2);
  expect(okData(parse_voice_settings_response(readText('wire/voice-settings.json')))).toBeDefined();
  expect(okData(parse_emote_settings_response(readText('wire/emote-settings.json')))).toBeDefined();
  expect(okData(parse_border_response(readText('wire/border-color.json')))).toEqual({
    color: 'FF7700'
  });
  expect(okData(parse_border_response(readText('wire/border-cleared.json')))).toEqual({
    color: ''
  });
  expect(
    okData(parse_catalog_history_response(readText('wire/catalog-history.json')))
  ).toBeDefined();
  expect(okData(parse_catalog_preview(readText('wire/catalog-preview.json')))).toBeDefined();
  expect(okData(parse_restored_catalog_response(readText('wire/catalog-restored.json')))).toEqual({
    currentRevision: 5
  });
  expect(okData(parse_watch_ticket(readText('wire/watch-ticket.json')))).toEqual({
    ticket: 'golden-watch-ticket'
  });
  expect(okData(parse_watch_event(readText('wire/watch-watching.json')))).toEqual({
    type: 'watching'
  });
  expect(okData(parse_watch_event(readText('wire/watch-changed.json')))).toEqual({
    type: 'changed'
  });
  expect(okData(parse_watch_event(readText('wire/watch-error.json')))).toEqual({
    type: 'error',
    message: 'Could not watch the catalog.'
  });
  expect(okData(parse_game_ticket(readText('wire/game-ticket.json')))).toEqual({
    ticket: 'golden-game-ticket',
    userId: '42'
  });
  for (const name of [
    'wire/game-lobby.json',
    'wire/game-round.json',
    'wire/game-reveal.json',
    'wire/game-wrong.json',
    'wire/game-error.json'
  ] as const) {
    expect(okData(parse_game_message(readText(name)))).toBeDefined();
  }
  const errObj: unknown = JSON.parse(
    map_http_error(401, JSON.stringify({ message: 'Expired', code: 'oauth_expired' }))
  );
  expect(asObj(errObj)['kind']).toBe('oauth_expired');
});

test('executes parity/validation-vectors.json through compiled WASM', () => {
  const vectors = asObj(readJson('parity/validation-vectors.json'));
  for (const item of asArr(vectors['sevenTvUrls'])) {
    const rec = asObj(item);
    expect(parse_seventv_emote_url(String(rec['url'])) ?? null).toBe(rec['expectedId']);
  }
  for (const item of asArr(vectors['snowflakes'])) {
    const rec = asObj(item);
    const out = asObj(JSON.parse(validate_snowflake(String(rec['raw']), 'id')) as unknown);
    expect(out['ok']).toBe(rec['valid']);
    if (rec['valid'] === true) expect(out['data']).toBe(rec['trimmed']);
  }
  const serverUrls = asObj(vectors['serverUrls']);
  for (const item of asArr(serverUrls['strict'])) {
    const rec = asObj(item);
    const out = asObj(JSON.parse(normalize_api_base_url(String(rec['raw']), 'strict')) as unknown);
    expect(out['ok']).toBe(rec['expected'] !== null);
    if (rec['expected'] !== null) expect(asObj(out['data'])['baseUrl']).toBe(rec['expected']);
  }
  for (const item of asArr(serverUrls['extension'])) {
    const rec = asObj(item);
    const out = asObj(
      JSON.parse(normalize_api_base_url(String(rec['raw']), 'extension')) as unknown
    );
    expect(out['ok']).toBe(rec['expected'] !== null);
    if (rec['expected'] !== null) expect(out['data']).toEqual(rec['expected']);
  }
  for (const item of asArr(vectors['borderHexes'])) {
    const rec = asObj(item);
    const out = asObj(JSON.parse(normalize_border_hex(String(rec['raw']))) as unknown);
    expect(out['ok']).toBe(rec['expected'] !== null);
    if (rec['expected'] !== null) expect(out['data']).toBe(rec['expected']);
  }
  const cdnUrls = asObj(vectors['cdnUrls']);
  for (const item of asArr(cdnUrls['preserveExtension'])) {
    const rec = asObj(item);
    expect(
      okData(
        resolve_cdn_image_url(String(rec['path']), 'preserve_extension', rec['animated'] === true)
      )
    ).toBe(rec['expected']);
  }
  for (const item of asArr(cdnUrls['forceGifOrPng'])) {
    const rec = asObj(item);
    expect(
      okData(
        resolve_cdn_image_url(String(rec['path']), 'force_gif_or_png', rec['animated'] === true)
      )
    ).toBe(rec['expected']);
  }
  const roomCodes = asObj(vectors['roomCodes']);
  for (const item of asArr(roomCodes['parse'])) {
    const rec = asObj(item);
    const parsed = parse_game_room_code(String(rec['raw']));
    if (rec['code'] === null) expect(parsed).toBeUndefined();
    else {
      expect(parsed).toBeDefined();
      expect(JSON.parse(parsed ?? '{}') as unknown).toEqual({
        code: rec['code'],
        instanceId: rec['instanceId']
      });
    }
  }
  for (const item of asArr(roomCodes['fromBytes'])) {
    const rec = asObj(item);
    const bytes = new Uint8Array(asArr(rec['bytes']).map(Number));
    expect(okData(room_code_from_random_bytes(bytes))).toEqual({
      code: rec['code'],
      instanceId: rec['instanceId']
    });
  }
  for (const item of asArr(vectors['guessLimits'])) {
    const rec = asObj(item);
    const hint = typeof rec['hint'] === 'string' ? rec['hint'] : undefined;
    expect(format_hint_slots(hint)).toBe(rec['formattedHint']);
  }
});

test('executes parity/oauth-traces.json through compiled WASM', () => {
  const suite = asObj(readJson('parity/oauth-traces.json'));
  for (const item of asArr(suite['tokenResponses'])) {
    const rec = asObj(item);
    const expected = asObj(rec['expected']);
    const out = asObj(
      JSON.parse(
        parse_discord_token_response(
          Number(rec['status']),
          String(rec['body']),
          BigInt(Number(rec['nowSecs']))
        )
      ) as unknown
    );
    expect(out['ok']).toBe(expected['kind'] === 'ok');
    if (expected['kind'] === 'ok') {
      const data = asObj(out['data']);
      expect(data['accessToken']).toBe(expected['accessToken']);
      expect(data['refreshToken']).toBe(expected['refreshToken']);
      expect(data['expiresAt']).toBe(expected['expiresAt']);
      expect(data['scope']).toBe(expected['scope']);
    } else {
      expect(out['kind']).toBe(expected['error']);
    }
  }
  for (const item of asArr(suite['activityTokens'])) {
    const rec = asObj(item);
    const expected = asObj(rec['expected']);
    if (expected['kind'] === 'ok') {
      const tok = parseActivityAccessTokenWasm(
        Number(rec['status']),
        String(rec['body']),
        Number(rec['nowMs'])
      );
      expect(tok.value).toBe(expected['value']);
      expect(tok.expiresAtMs).toBe(expected['expiresAtMs']);
    } else {
      expect(() =>
        parseActivityAccessTokenWasm(
          Number(rec['status']),
          String(rec['body']),
          Number(rec['nowMs'])
        )
      ).toThrow();
    }
  }
  for (const item of asArr(suite['callbacks'])) {
    const rec = asObj(item);
    const expected = asObj(rec['expected']);
    const out = asObj(
      JSON.parse(
        validate_oauth_callback(String(rec['redirectUrl']), String(rec['expectedState']))
      ) as unknown
    );
    expect(out['ok']).toBe(expected['kind'] === 'ok');
    if (expected['kind'] === 'ok') expect(out['data']).toBe(expected['code']);
    else expect(out['kind']).toBe(expected['error']);
  }
  for (const traceRaw of asArr(suite['sessionTraces'])) {
    const trace = asObj(traceRaw);
    const session = new WasmAuthSession(30n);
    try {
      for (const stepRaw of asArr(trace['steps'])) {
        const step = asObj(stepRaw);
        const op = String(step['op']);
        if (op === 'signIn') {
          okData(
            session.sign_in(
              JSON.stringify({
                accessToken: step['accessToken'],
                refreshToken: step['refreshToken'] ?? null,
                expiresAt: step['expiresAt'],
                scope: 'identify'
              })
            )
          );
          expect(session.is_signed_in).toBe(step['expectedSignedIn']);
        } else if (op === 'ensureValidToken' || op === 'forceRefresh') {
          const outcome = asObj(
            JSON.parse(
              op === 'forceRefresh' ?
                session.force_refresh()
              : session.ensure_valid_token(BigInt(Number(step['nowSecs'])))
            ) as unknown
          );
          expect(outcome['action']).toBe(step['expectedAction']);
          if (step['expectedToken'] !== undefined) {
            expect(outcome['access_token']).toBe(step['expectedToken']);
          }
          if (step['expectedEpoch'] !== undefined) {
            expect(outcome['epoch']).toBe(step['expectedEpoch']);
          }
          if (step['expectedWaiters'] !== undefined) {
            expect(outcome['waiters']).toBe(step['expectedWaiters']);
          }
        } else if (op === 'completeRefresh') {
          const applied = okData(
            session.complete_refresh(
              BigInt(Number(step['epoch'])),
              JSON.stringify({
                accessToken: step['accessToken'],
                refreshToken: step['refreshToken'] ?? null,
                expiresAt: step['expiresAt'],
                scope: 'identify'
              })
            )
          );
          expect(applied).toBe(step['expectedApplied']);
        } else if (op === 'signOut') {
          expect(session.sign_out() ?? null).toBe(step['expectedRevokedToken']);
          expect(session.is_signed_in).toBe(step['expectedSignedIn']);
        } else if (op === 'shouldRetryOAuthExpired') {
          expect(session.should_retry_oauth_expired()).toBe(step['expectedRetry']);
        }
      }
    } finally {
      session.free();
    }
  }
});

test('executes parity/catalog-sync-traces.json through compiled WASM', () => {
  expect(watch_delay_ms(5)).toBe(30_000n);
  expect(okData(watch_ws_url('https://botge.example.com'))).toBe(
    'wss://botge.example.com/app/v1/catalog/ws'
  );
  const suite = asObj(readJson('parity/catalog-sync-traces.json'));
  const opToInput = (step: Readonly<Record<string, unknown>>): string => {
    switch (step['op']) {
      case 'start':
        return JSON.stringify({ type: 'start' });
      case 'ticketIssued':
        return JSON.stringify({ type: 'ticket_issued', ticket: step['ticket'] });
      case 'ticketRejectedAuth':
        return JSON.stringify({ type: 'ticket_rejected_auth' });
      case 'ticketTransientError':
        return JSON.stringify({ type: 'ticket_transient_error' });
      case 'socketOpen':
        return JSON.stringify({ type: 'socket_open' });
      case 'frameWatching':
        return JSON.stringify({ type: 'frame_watching' });
      case 'frameChanged':
        return JSON.stringify({ type: 'frame_changed' });
      case 'frameError':
        return JSON.stringify({ type: 'frame_error', message: step['message'] });
      case 'malformedFrame':
        return JSON.stringify({ type: 'malformed_frame' });
      case 'socketClosed':
        return JSON.stringify({ type: 'socket_closed' });
      case 'retryTimerFired':
        return JSON.stringify({ type: 'retry_timer_fired' });
      default:
        throw new Error(`Unknown watch op ${String(step['op'])}`);
    }
  };
  for (const traceRaw of asArr(suite['watchTraces'])) {
    const trace = asObj(traceRaw);
    const reducer = new WasmWatchReducer();
    try {
      for (const stepRaw of asArr(trace['steps'])) {
        const step = asObj(stepRaw);
        const tr = asObj(okData(reducer.step(opToInput(step))));
        const status = asObj(tr['status']);
        expect(status['phase']).toBe(step['expectedPhase']);
        if (step['expectedDelayMs'] !== undefined) {
          expect(status['delay_ms']).toBe(step['expectedDelayMs']);
        }
        const normalizedEffects = asArr(tr['effects']).map((effRaw) => {
          const eff = asObj(effRaw);
          if (eff['effect'] === 'send_watch') return { send_watch: eff['ticket'] };
          if (eff['effect'] === 'schedule_retry') return { schedule_retry: eff['delay_ms'] };
          return eff['effect'];
        });
        expect(normalizedEffects).toEqual(step['expectedEffects']);
      }
    } finally {
      reducer.free();
    }
  }
  for (const traceRaw of asArr(suite['syncTraces'])) {
    const trace = asObj(traceRaw);
    const sync = new WasmCatalogSyncState();
    try {
      for (const stepRaw of asArr(trace['steps'])) {
        const step = asObj(stepRaw);
        const op = String(step['op']);
        if (op === 'selectGuild') {
          expect(sync.select_guild(String(step['guildId']))).toBe(step['expectedSwitched']);
          expect(Number(sync.catalog_epoch)).toBe(step['expectedEpoch']);
          if (step['expectedPendingNav'] !== undefined) {
            expect(sync.pending_nav).toBe(step['expectedPendingNav']);
          }
        } else if (op === 'beginCatalogLoad') {
          expect(Number(sync.begin_catalog_load())).toBe(step['expectedEpoch']);
        } else if (op === 'applyCatalogPage') {
          const applied = okData(
            sync.apply_catalog_page(
              BigInt(Number(step['epoch'])),
              JSON.stringify({
                message: 'ok',
                emotes: [],
                canManageEmotes: true,
                canComposeDiscovery: false
              })
            )
          );
          expect(applied).toBe(step['expectedApplied']);
        } else if (op === 'toggleSelect') {
          expect(sync.toggle_select(String(step['emoteId']))).toBe(step['expectedChanged']);
          expect(JSON.parse(sync.selected_ids_json()) as unknown).toEqual(step['expectedSelected']);
        } else if (op === 'applyBatchResult') {
          const summary = asObj(okData(sync.apply_batch_result(JSON.stringify(step['results']))));
          expect(summary['remainingSelected']).toEqual(step['expectedSelected']);
        } else if (op === 'editSettings') {
          sync.edit_settings();
          expect(sync.dirty_settings).toBe(step['expectedDirty']);
        } else if (op === 'saveOrDiscardSettings') {
          const target = sync.save_or_discard_settings(step['proceedPending'] === true) ?? null;
          expect(target).toBe(step['expectedTarget']);
          expect(sync.guild_id ?? null).toBe(step['expectedGuild']);
          expect(sync.dirty_settings).toBe(step['expectedDirty']);
        }
      }
    } finally {
      sync.free();
    }
  }
  for (const traceRaw of asArr(suite['discoveryCacheTraces'])) {
    const trace = asObj(traceRaw);
    const cache = new WasmDiscoveryCache(120n, 32);
    try {
      for (const stepRaw of asArr(trace['steps'])) {
        const step = asObj(stepRaw);
        const op = String(step['op']);
        if (op === 'beginRequest') {
          expect(Number(cache.begin_request())).toBe(step['expectedTicket']);
        } else if (op === 'applyPage') {
          const emotes = asArr(step['ids']).map((id) => ({
            id: String(id),
            name: String(id),
            image: `/7tv-cdn/emote/${String(id)}/2x.webp`,
            preview: null,
            animated: false,
            overlay: false,
            tags: []
          }));
          const out = okData(
            cache.apply_page(
              BigInt(Number(step['ticket'])),
              JSON.stringify({ mode: step['mode'], filter: { query: step['query'] } }),
              Number(step['page']),
              JSON.stringify({ pageCount: step['pageCount'], emotes }),
              BigInt(Number(step['nowSecs']))
            )
          );
          if (step['expectedApplied'] === false) expect(out).toBeNull();
          else expect(asArr(out).map((e) => asObj(e)['id'])).toEqual(step['expectedIds']);
        } else if (op === 'tryCached') {
          const out = okData(
            cache.try_apply_cached(
              String(step['mode']),
              JSON.stringify({ query: step['query'] }),
              BigInt(Number(step['nowSecs']))
            )
          );
          if (step['expectedHit'] === false) expect(out).toBeNull();
          else expect(asArr(out).map((e) => asObj(e)['id'])).toEqual(step['expectedIds']);
        }
      }
    } finally {
      cache.free();
    }
  }
});

test('executes parity/guess-traces.json through compiled WASM', () => {
  const suite = asObj(readJson('parity/guess-traces.json'));
  for (const item of asArr(suite['snapshotChecks'])) {
    const rec = asObj(item);
    const evalRes = asObj(
      okData(
        evaluate_game_snapshot(
          JSON.stringify(rec['snapshot']),
          String(rec['userId']),
          Number(rec['blurRemainingSecs']),
          Number(rec['blurLengthSecs'])
        )
      )
    );
    expect(evalRes['isPlaying']).toBe(rec['expectedIsPlaying']);
    expect(evalRes['matchResult']).toEqual(rec['expectedMatchResult']);
    expect(evalRes['rank']).toBe(rec['expectedRank']);
    expect(evalRes['blur']).toBeCloseTo(Number(rec['expectedBlur']), 6);
  }
  for (const traceRaw of asArr(suite['sessionTraces'])) {
    const trace = asObj(traceRaw);
    const guess = new WasmGuessState(Number(trace['maxAutoReconnect']));
    try {
      for (const stepRaw of asArr(trace['steps'])) {
        const step = asObj(stepRaw);
        const op = String(step['op']);
        if (op === 'beginJoin') {
          guess.begin_join(String(step['room']));
          expect(Number(guess.generation)).toBe(step['expectedGeneration']);
          expect(guess.connected).toBe(step['expectedConnected']);
        } else if (op === 'joined') {
          guess.joined(String(step['room']), String(step['userId']));
          expect(Number(guess.generation)).toBe(step['expectedGeneration']);
          expect(guess.connected).toBe(step['expectedConnected']);
        } else if (op === 'onMessage') {
          okData(
            guess.on_message(BigInt(Number(step['generation'])), JSON.stringify(step['message']))
          );
          if (step['expectedWasWrong'] !== undefined) {
            expect(guess.was_wrong).toBe(step['expectedWasWrong']);
          }
          if (step['expectedIsPlaying'] !== undefined) {
            expect(guess.is_playing).toBe(step['expectedIsPlaying']);
          }
          if (step['expectedNeedsLeaveConfirmation'] !== undefined) {
            expect(guess.needs_leave_confirmation).toBe(step['expectedNeedsLeaveConfirmation']);
          }
          if (step['expectedGeneration'] !== undefined) {
            expect(Number(guess.generation)).toBe(step['expectedGeneration']);
          }
          if (step['expectedConnected'] !== undefined) {
            expect(guess.connected).toBe(step['expectedConnected']);
          }
          if (step['expectedNotice'] !== undefined) {
            expect(guess.notice ?? null).toBe(step['expectedNotice']);
          }
        } else if (op === 'setDraft') {
          guess.set_draft(String(step['text']));
          expect(guess.draft).toBe(step['expectedDraft']);
        } else if (op === 'prepareSubmit') {
          expect(guess.prepare_submit() ?? null).toBe(step['expectedSubmitted']);
          expect(guess.draft).toBe(step['expectedDraft']);
          expect(guess.was_wrong).toBe(step['expectedWasWrong']);
        } else if (op === 'leave') {
          guess.leave();
          expect(Number(guess.generation)).toBe(step['expectedGeneration']);
          expect(guess.connected).toBe(step['expectedConnected']);
          expect(guess.room ?? null).toBe(step['expectedRoom']);
        } else if (op === 'joinFailed') {
          const retry = guess.join_failed(String(step['message']));
          expect(retry === undefined ? null : Number(retry)).toBe(step['expectedRetryDelayMs']);
          expect(Number(guess.generation)).toBe(step['expectedGeneration']);
          expect(guess.notice ?? null).toBe(step['expectedNotice']);
        } else if (op === 'onDisconnect') {
          const retry = guess.on_disconnect(
            BigInt(Number(step['generation'])),
            String(step['reason'])
          );
          expect(retry === undefined ? null : Number(retry)).toBe(step['expectedRetryDelayMs']);
          expect(Number(guess.generation)).toBe(step['expectedGeneration']);
          if (step['expectedNotice'] !== undefined) {
            expect(guess.notice ?? null).toBe(step['expectedNotice']);
          }
        }
      }
    } finally {
      guess.free();
    }
  }
});
