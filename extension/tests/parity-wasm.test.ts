import { readFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

import { expect, test, vi } from 'vitest';

import {
  build_discovery_request,
  evaluate_game_snapshot,
  format_hint_slots,
  is_valid_seventv_id,
  map_http_error,
  normalize_api_base_url,
  normalize_border_hex,
  parse_activity_access_token,
  parse_add_emote_response,
  parse_border_response,
  parse_catalog_history_response,
  parse_catalog_page,
  parse_catalog_preview,
  parse_discord_token_response,
  parse_emote_changes_strict,
  parse_emote_settings_response,
  parse_game_message,
  parse_game_room_code,
  parse_game_ticket,
  parse_guilds_response,
  parse_remove_emote_response,
  parse_restored_catalog_response,
  parse_seventv_emote_url,
  parse_voice_settings_response,
  parse_watch_event,
  parse_watch_ticket,
  resolve_cdn_image_url,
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
} from '../../crates/botge-client-wasm/pkg/botge_client_wasm.js';
import { BotgeApiClient } from '../src/shared/api.ts';
import {
  exchangeAuthorizationCode,
  refreshAccessToken,
  revokeAccessToken
} from '../src/shared/oauth.ts';
import { parseExtensionResponse } from '../src/shared/runtime.ts';
import { parseCatalogPage, parseGuildsResponse } from '../src/shared/validation.ts';
import {
  ensureWasmReady,
  mapHttpErrorWasm,
  resetWasmReadyForTest,
  whenWasmReady
} from '../src/shared/wasm-core.ts';

const FIXTURES_ROOT: string = join(dirname(fileURLToPath(import.meta.url)), '../../tests/fixtures');

function readText(rel: string): string {
  return readFileSync(join(FIXTURES_ROOT, rel), 'utf8');
}

function readJson(rel: string): unknown {
  const parsed: unknown = JSON.parse(readText(rel));
  return parsed;
}

function asObj(val: unknown): Readonly<Record<string, unknown>> {
  if (typeof val !== 'object' || val === null || Array.isArray(val)) {
    throw new TypeError(`Expected object, got ${String(val)}`);
  }
  return Object.fromEntries(Object.entries(val));
}

function asArr(val: unknown): readonly unknown[] {
  if (!Array.isArray(val)) {
    throw new TypeError(`Expected array, got ${String(val)}`);
  }
  return val;
}

function okData(raw: string): unknown {
  const parsed = asObj(JSON.parse(raw) as unknown);
  expect(parsed['ok']).toBe(true);
  return parsed['data'];
}

test('keeps content script module graph 100% WASM-free and covers wasm-core async init', async () => {
  const extSrc = resolve(dirname(fileURLToPath(import.meta.url)), '../src');
  for (const rel of [
    'content/seventv.ts',
    'content/seventv-mount.ts',
    'shared/runtime.ts'
  ] as const) {
    const src = readFileSync(join(extSrc, rel), 'utf8');
    expect(src).not.toContain('wasm-core');
    expect(src).not.toContain('botge_client_wasm');
  }

  const savedModule: unknown = Reflect.get(globalThis, '__botgeWasmModule');
  const savedChrome: unknown = Reflect.get(globalThis, 'chrome');
  resetWasmReadyForTest();
  Reflect.deleteProperty(globalThis, '__botgeWasmModule');
  Reflect.set(globalThis, 'chrome', {
    runtime: { getURL: (file: string): string => `chrome-extension://id/${file}` }
  });
  try {
    const loader = vi.fn(async (url: string): Promise<void> => {
      expect(url).toBe('chrome-extension://id/botge_client_wasm_bg.wasm');
      await Promise.resolve();
    });
    await ensureWasmReady(loader);
    await ensureWasmReady(loader);
    expect(loader).toHaveBeenCalledTimes(1);

    resetWasmReadyForTest();
    const failingLoader = vi.fn(async (): Promise<void> => {
      await Promise.resolve();
      throw new Error('transient wasm failure');
    });
    await expect(ensureWasmReady(failingLoader)).rejects.toThrow('transient wasm failure');
    const retryLoader = vi.fn(async (): Promise<void> => Promise.resolve());
    await ensureWasmReady(retryLoader);
    await ensureWasmReady(retryLoader);
    expect(failingLoader).toHaveBeenCalledTimes(1);
    expect(retryLoader).toHaveBeenCalledTimes(1);

    const wasmBytes = readFileSync(
      resolve(
        dirname(fileURLToPath(import.meta.url)),
        '../../crates/botge-client-wasm/pkg/botge_client_wasm_bg.wasm'
      )
    );
    vi.stubGlobal(
      'fetch',
      vi.fn(async (): Promise<Response> => {
        await Promise.resolve();
        return new Response(wasmBytes, {
          status: 200,
          headers: { 'Content-Type': 'application/wasm' }
        });
      })
    );
    resetWasmReadyForTest();
    await new Promise<void>((done) => {
      whenWasmReady((): void => {
        done();
      });
    });
  } finally {
    vi.unstubAllGlobals();
    if (savedModule !== undefined) {
      Reflect.set(globalThis, '__botgeWasmModule', savedModule);
    }
    if (savedChrome === undefined) {
      Reflect.deleteProperty(globalThis, 'chrome');
    } else {
      Reflect.set(globalThis, 'chrome', savedChrome);
    }
    resetWasmReadyForTest();
    await ensureWasmReady();
  }

  expect(mapHttpErrorWasm(418, { message: '' }).kind).toBe('malformed');
  expect(mapHttpErrorWasm(502, null).kind).toBe('unavailable');
});

test('covers api, oauth default fetch, and runtime response edge branches', async () => {
  const fetchSpy = vi.fn(async (input: string): Promise<Response> => {
    await Promise.resolve();
    if (input.includes('revoke')) {
      return new Response('', { status: 200 });
    }
    return new Response(
      JSON.stringify({ access_token: 'tok', refresh_token: 'ref', expires_in: 600 }),
      { status: 200 }
    );
  });
  vi.stubGlobal('fetch', fetchSpy);
  try {
    const exchanged = await exchangeAuthorizationCode({
      clientId: '123456789012345678',
      code: 'c',
      redirectUri: 'https://ext.chromiumapp.org/cb',
      verifier: 'v',
      nowSecs: 100
    });
    expect(exchanged.accessToken).toBe('tok');
    const refreshed = await refreshAccessToken({
      clientId: '123456789012345678',
      refreshToken: 'ref',
      nowSecs: 200
    });
    expect(refreshed.accessToken).toBe('tok');
    await revokeAccessToken({ clientId: '123456789012345678', token: 'tok' });
    expect(fetchSpy).toHaveBeenCalledTimes(3);
  } finally {
    vi.unstubAllGlobals();
  }

  const bodyNullOk = new BotgeApiClient('https://b.test', async (): Promise<Response> => {
    await Promise.resolve();
    return new Response(JSON.stringify({ guilds: [] }));
  });
  expect(await bodyNullOk.listGuilds('tok')).toEqual({ guilds: [] });

  const bodyNullSmall = new BotgeApiClient('https://b.test', async (): Promise<Response> => {
    await Promise.resolve();
    const res = new Response(JSON.stringify({ guilds: [] }));
    Object.defineProperty(res, 'body', { value: null });
    return res;
  });
  expect(await bodyNullSmall.listGuilds('tok')).toEqual({ guilds: [] });

  const bodyNullLarge = new BotgeApiClient('https://b.test', async (): Promise<Response> => {
    await Promise.resolve();
    const huge = 'x'.repeat(4 * 1024 * 1024 + 10);
    const res = new Response(huge);
    Object.defineProperty(res, 'body', { value: null });
    return res;
  });
  await expect(bodyNullLarge.listGuilds('tok')).rejects.toMatchObject({ kind: 'malformed' });

  expect(parseExtensionResponse({ ok: true, type: 'listGuilds', guilds: 'bad' })).toMatchObject({
    ok: false,
    kind: 'malformed'
  });
  expect(parseExtensionResponse({ ok: true, type: 'listGuilds', guilds: [null] })).toMatchObject({
    ok: false,
    kind: 'malformed'
  });
  expect(
    parseExtensionResponse({ ok: true, type: 'readCatalog', guildId: '1', catalog: null })
  ).toMatchObject({ ok: false, kind: 'malformed' });
  expect(
    parseExtensionResponse({
      ok: true,
      type: 'readCatalog',
      guildId: '1',
      catalog: { message: 'ok', emotes: [null], canManageEmotes: true, canComposeDiscovery: false }
    })
  ).toMatchObject({ ok: false, kind: 'malformed' });
  expect(
    parseExtensionResponse({
      ok: true,
      type: 'readCatalog',
      guildId: '1',
      catalog: {
        message: 'ok',
        emotes: [{ name: 1 }],
        canManageEmotes: true,
        canComposeDiscovery: false
      }
    })
  ).toMatchObject({ ok: false, kind: 'malformed' });
  expect(
    parseExtensionResponse({
      ok: true,
      type: 'readCatalog',
      guildId: '1',
      catalog: {
        message: 'ok',
        emotes: [
          {
            name: 'A',
            source: '7TV',
            image: '/7tv-cdn/a',
            preview: '/7tv-cdn/p',
            animated: true,
            overlaying: false,
            tags: ['tag'],
            sevenTVId: '0123456789abcdef01234567',
            composeToken: 'A'
          }
        ],
        canManageEmotes: true,
        canComposeDiscovery: false
      }
    })
  ).toMatchObject({ ok: true, type: 'readCatalog' });
  expect(
    parseExtensionResponse({ ok: true, type: 'removeEmote', guildId: '1', result: null })
  ).toMatchObject({ ok: false, kind: 'malformed' });
  expect(parseExtensionResponse({ ok: true, type: 'searchSevenTv', page: {} })).toMatchObject({
    ok: false,
    kind: 'malformed'
  });
});

test('decodes all #372 wire fixtures through compiled WASM', () => {
  expect(parseGuildsResponse(readJson('wire/guilds.json')).guilds).toHaveLength(2);
  expect(parseCatalogPage(readJson('wire/catalog-page.json')).emotes).toHaveLength(2);
  expect(okData(parse_guilds_response(readText('wire/guilds.json')))).toBeDefined();
  expect(okData(parse_catalog_page(readText('wire/catalog-page.json')))).toBeDefined();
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
  expect(
    okData(
      build_discovery_request(
        'trending',
        1,
        JSON.stringify({
          query: '',
          tagsInput: '',
          motion: 'any',
          overlay: 'any',
          includeSyntheticTags: false,
          maxTagTerms: null
        })
      )
    )
  ).toBeDefined();
});

test('executes parity/validation-vectors.json through compiled WASM', () => {
  const vectors = asObj(readJson('parity/validation-vectors.json'));
  for (const item of asArr(vectors['sevenTvIds'])) {
    const rec = asObj(item);
    expect(is_valid_seventv_id(String(rec['id']))).toBe(rec['valid']);
  }
  for (const item of asArr(vectors['sevenTvUrls'])) {
    const rec = asObj(item);
    expect(parse_seventv_emote_url(String(rec['url'])) ?? null).toBe(rec['expectedId']);
  }
  for (const item of asArr(vectors['snowflakes'])) {
    const rec = asObj(item);
    const out = asObj(JSON.parse(validate_snowflake(String(rec['raw']), 'id')) as unknown);
    expect(out['ok']).toBe(rec['valid']);
    if (rec['valid'] === true) {
      expect(out['data']).toBe(rec['trimmed']);
    }
  }
  const serverUrls = asObj(vectors['serverUrls']);
  for (const item of asArr(serverUrls['strict'])) {
    const rec = asObj(item);
    const out = asObj(JSON.parse(normalize_api_base_url(String(rec['raw']), 'strict')) as unknown);
    expect(out['ok']).toBe(rec['expected'] !== null);
    if (rec['expected'] !== null) {
      expect(asObj(out['data'])['baseUrl']).toBe(rec['expected']);
    }
  }
  for (const item of asArr(serverUrls['extension'])) {
    const rec = asObj(item);
    const out = asObj(
      JSON.parse(normalize_api_base_url(String(rec['raw']), 'extension')) as unknown
    );
    expect(out['ok']).toBe(rec['expected'] !== null);
    if (rec['expected'] !== null) {
      expect(out['data']).toEqual(rec['expected']);
    }
  }
  for (const item of asArr(vectors['borderHexes'])) {
    const rec = asObj(item);
    const out = asObj(JSON.parse(normalize_border_hex(String(rec['raw']))) as unknown);
    expect(out['ok']).toBe(rec['expected'] !== null);
    if (rec['expected'] !== null) {
      expect(out['data']).toBe(rec['expected']);
    }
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
    if (rec['code'] === null) {
      expect(parsed).toBeUndefined();
    } else {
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
    const out = asObj(
      JSON.parse(
        parse_activity_access_token(
          Number(rec['status']),
          String(rec['body']),
          BigInt(Number(rec['nowMs']))
        )
      ) as unknown
    );
    expect(out['ok']).toBe(expected['kind'] === 'ok');
    if (expected['kind'] === 'ok') {
      const data = asObj(out['data']);
      expect(data['value']).toBe(expected['value']);
      expect(data['expiresAtMs']).toBe(expected['expiresAtMs']);
    } else {
      expect(out['kind']).toBe(expected['errorKind']);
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
    if (expected['kind'] === 'ok') {
      expect(out['data']).toBe(expected['code']);
    } else {
      expect(out['kind']).toBe(expected['error']);
    }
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
          if (eff['effect'] === 'send_watch') {
            return { send_watch: eff['ticket'] };
          }
          if (eff['effect'] === 'schedule_retry') {
            return { schedule_retry: eff['delay_ms'] };
          }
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
          if (step['expectedApplied'] === false) {
            expect(out).toBeNull();
          } else {
            expect(asArr(out).map((entry) => asObj(entry)['id'])).toEqual(step['expectedIds']);
          }
        } else if (op === 'tryCached') {
          const out = okData(
            cache.try_apply_cached(
              String(step['mode']),
              JSON.stringify({ query: step['query'] }),
              BigInt(Number(step['nowSecs']))
            )
          );
          if (step['expectedHit'] === false) {
            expect(out).toBeNull();
          } else {
            expect(asArr(out).map((entry) => asObj(entry)['id'])).toEqual(step['expectedIds']);
          }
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
