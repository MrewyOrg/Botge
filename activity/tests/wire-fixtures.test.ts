// @vitest-environment jsdom

import { readFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

import { afterEach, beforeEach, expect, test, vi } from 'vitest';

import html from '../index.html?raw';
import { createActivityApi } from '../src/activity-api.ts';
import { watchCatalog } from '../src/catalog/catalog-watch.ts';
import { parseServerCatalog } from '../src/catalog/catalog.ts';
import { readEmoteChanges } from '../src/catalog/emote-actions.ts';
import { connectGameServer } from '../src/game/game-server.ts';
import { type GameMessage, parseGameMessage } from '../src/game/game-state.ts';
import { mountCatalogHistory } from '../src/settings/catalog-history.ts';
import { mountEmoteBorderSettings } from '../src/settings/emote-border-settings.ts';
import { parseEmoteSettings } from '../src/settings/emote-settings.ts';
import { parseVoiceSettings } from '../src/settings/voice-settings.ts';
import { requireValue } from '../src/validation.ts';

const FIXTURES = join(dirname(fileURLToPath(import.meta.url)), '../../tests/fixtures/wire');

const KEKW = '0123456789abcdef01234567' as const;
const WIDE = 'abcdefghijklmnopqrstuvwxyz' as const;

function text(name: string): string {
  return readFileSync(join(FIXTURES, `${name}.json`), 'utf8');
}

function fixture(name: string): unknown {
  return JSON.parse(text(name)) as unknown;
}

function jsonResponse(name: string): Response {
  return new Response(text(name), { headers: { 'Content-Type': 'application/json' } });
}

/** Records what a connector sends and lets the test play the server's bytes. */
class FakeSocket extends EventTarget {
  public static readonly OPEN = 1 as const;
  public static readonly CLOSED = 3 as const;
  public static readonly created: FakeSocket[] = [];
  public readonly sent: string[] = [];
  public readonly url: string;
  public readyState = 0;

  public constructor(url: string) {
    super();
    this.url = url;
    FakeSocket.created.push(this);
  }

  public send(data: string): void {
    this.sent.push(data);
  }

  public close(): void {
    this.readyState = FakeSocket.CLOSED;
    this.dispatchEvent(new Event('close'));
  }

  public open(): void {
    this.readyState = FakeSocket.OPEN;
    this.dispatchEvent(new Event('open'));
  }

  public receive(data: string): void {
    this.dispatchEvent(new MessageEvent('message', { data }));
  }
}

function socket(): FakeSocket {
  return requireValue(FakeSocket.created.at(-1), 'No socket was opened');
}

beforeEach(() => {
  document.body.innerHTML = new DOMParser().parseFromString(html, 'text/html').body.innerHTML;
  FakeSocket.created.length = 0;
  vi.stubGlobal('WebSocket', FakeSocket);
});

afterEach(() => {
  vi.unstubAllGlobals();
});

test('decodes the server catalog page', () => {
  const page = parseServerCatalog(fixture('catalog-page'));
  if (typeof page === 'string') throw new Error(page);
  expect(page.canManageEmotes).toBe(true);
  expect(page.canComposeDiscovery).toBe(false);
  expect(page.emotes).toHaveLength(2);
  const [kekw, wide] = page.emotes;
  expect(kekw).toMatchObject({
    name: 'KEKW',
    source: '7TV',
    added: true,
    animated: true,
    overlaying: false,
    composeToken: 'KEKW',
    sevenTVId: KEKW,
    tags: ['laugh', 'frog'],
    image: `/7tv-cdn/emote/${KEKW}/2x.webp`,
    preview: `/7tv-cdn/emote/${KEKW}/4x.webp`
  });
  expect(wide).toMatchObject({
    name: 'wide pepe',
    added: false,
    animated: false,
    overlaying: true,
    sevenTVId: WIDE,
    tags: []
  });
  expect(wide?.composeToken).toBeUndefined();
  expect(wide?.preview).toBeUndefined();
});

test('decodes voice and emote settings', () => {
  const voice = parseVoiceSettings(fixture('voice-settings'));
  if (typeof voice === 'string') throw new Error(voice);
  expect(voice.voice).toEqual({
    channelId: '123456789012345678',
    statusEnabled: false,
    statusEmoji: '🌴'
  });
  expect(voice.channels.map((channel) => channel.name)).toEqual(['General', 'Stage']);

  const emotes = parseEmoteSettings(fixture('emote-settings'));
  if (typeof emotes === 'string') throw new Error(emotes);
  expect(emotes.emotes).toEqual({
    sevenTvSet: KEKW,
    allowEveryone: false,
    allowedRoles: ['323456789012345678']
  });
  expect(emotes.roles.map((role) => role.name)).toEqual(['Emote Manager', 'Moderator']);
});

test('decodes a batch of emote changes', () => {
  const payload = fixture('emote-changes');
  if (!Array.isArray(payload)) throw new Error('Expected emote changes.');
  const changes = readEmoteChanges(payload, [KEKW, WIDE]);
  expect([...changes.succeeded]).toEqual([KEKW]);
  expect(changes.failure).toBe('That name is already used.');
});

test('decodes game messages from the fixture bytes', async () => {
  const messages: GameMessage[] = [];
  const connecting = connectGameServer(
    async () => await Promise.resolve(fixture('game-ticket')),
    'wss://botge.test/game/ws'
  )({
    onMessage(message): void {
      messages.push(message);
    },
    onClose(): void {
      /* The fixtures end while the socket is still open. */
    }
  });
  await vi.waitFor(() => {
    expect(FakeSocket.created).toHaveLength(1);
  });
  const room = socket();
  room.open();
  const connection = await connecting;
  expect(connection.userId).toBe('42');
  expect(room.sent).toEqual([JSON.stringify({ type: 'join', ticket: 'golden-game-ticket' })]);
  for (const name of ['game-lobby', 'game-round', 'game-reveal', 'game-wrong', 'game-error'])
    room.receive(text(name));
  expect(messages.map((message) => message.type)).toEqual([
    'state',
    'state',
    'state',
    'wrong',
    'error'
  ]);
  const [lobby, round, reveal, wrong, failure] = messages;
  if (lobby?.type !== 'state' || round?.type !== 'state' || reveal?.type !== 'state')
    throw new Error('Expected state messages.');
  expect(lobby.state.phase).toBe('lobby');
  expect(lobby.state.notice).toContain('at least 10');
  expect(lobby.state.roundMs).toBe(20_000);
  expect(round.state).toMatchObject({
    phase: 'round',
    hint: 'K__W',
    image: 'round-token',
    remainingMs: 5_000,
    round: 2,
    rounds: 10,
    guesses: [{ id: '7', text: 'cat' }]
  });
  expect(reveal.state).toMatchObject({ phase: 'reveal', answer: 'KEKW', winner: '42', points: 3 });
  expect(failure).toEqual({
    type: 'error',
    message: 'Could not join the game. Reopen it to try again.'
  });
  expect(wrong).toEqual({ type: 'wrong' });
  expect(parseGameMessage(fixture('game-wrong'))).toEqual({ type: 'wrong' });
  connection.close();
});

test('decodes catalog watch tickets and ends the connection on an error message', async () => {
  const onChange = vi.fn<() => void>();
  const watch = watchCatalog({
    watch: async () => await Promise.resolve(fixture('watch-ticket')),
    onChange,
    socketUrl: 'wss://botge.test/catalog/ws'
  });
  await vi.waitFor(() => {
    expect(FakeSocket.created).toHaveLength(1);
  });
  const room = socket();
  room.open();
  expect(room.sent).toEqual([JSON.stringify({ type: 'watch', ticket: 'golden-watch-ticket' })]);
  room.receive(text('watch-watching'));
  expect(onChange).not.toHaveBeenCalled();
  room.receive(text('watch-changed'));
  expect(onChange).toHaveBeenCalledOnce();
  room.receive(text('watch-error'));
  expect(onChange).toHaveBeenCalledOnce();
  expect(room.readyState).toBe(FakeSocket.CLOSED);
  watch.stop();
});

test('decodes the Activity access token', async () => {
  const authenticate = vi.fn<(token: string) => Promise<unknown>>().mockResolvedValue({});
  vi.stubGlobal(
    'fetch',
    vi.fn(
      async (path: string) =>
        await Promise.resolve(
          path === '/botge-api/auth' ? jsonResponse('access-token') : jsonResponse('border-cleared')
        )
    )
  );
  const request = createActivityApi({
    authorize: async () => await Promise.resolve({ code: 'code' }),
    authenticate
  });
  expect(await request('settings/border/read', '1')).toEqual({ color: '' });
  expect(authenticate).toHaveBeenCalledExactlyOnceWith('golden-access-token');
});

test('decodes catalog history, a restore preview, and the restored revision', async () => {
  mountCatalogHistory({
    load: async () => await Promise.resolve(fixture('catalog-history')),
    preview: async () => await Promise.resolve(fixture('catalog-preview')),
    restore: async () => await Promise.resolve(fixture('catalog-restored')),
    onRestore: vi.fn()
  });
  const panel = requireValue(
    document.querySelector<HTMLDetailsElement>('#catalog-history'),
    'Missing panel.'
  );
  const button = (name: string): HTMLButtonElement =>
    requireValue(panel.querySelector<HTMLButtonElement>(`[name="${name}"]`), 'Missing button.');
  button('history-refresh').click();
  await vi.waitFor(() => {
    expect(button('history-preview').disabled).toBe(false);
  });
  const labels = [...panel.querySelectorAll('option')].map(
    (option: { readonly textContent: string }) => option.textContent
  );
  expect(
    labels.some((label) => label.includes('Catalog restored') && label.includes('User 42'))
  ).toBe(true);
  expect(labels.some((label) => label.includes('Emote added') && label.includes('KEKW'))).toBe(
    true
  );
  expect(
    labels.some((label) => label.includes('Starting catalog') && !label.includes('User'))
  ).toBe(true);
  const select = requireValue(panel.querySelector('select'), 'Missing revision picker.');
  select.value = '1';
  button('history-preview').click();
  await vi.waitFor(() => {
    expect(button('history-restore').hidden).toBe(false);
  });
  const diff = panel.querySelector('ul')?.textContent ?? '';
  expect(diff).toContain('Add Wave');
  expect(diff).toContain('Remove KEKW');
  expect(diff).toContain('Update peepo');
  expect(diff).toContain('Restore the previous catalog order');
  expect(diff).toContain('7TV set off');
  expect(diff).toContain('7TV set 0123456789abcdef01234567');
  button('history-restore').click();
  await vi.waitFor(() => {
    expect(panel.querySelector('[role="status"]')?.textContent).toContain('revision #5');
  });
});

test('decodes a saved border and a cleared border', async () => {
  const colors: (string | undefined)[] = [];
  const border = mountEmoteBorderSettings(
    async () => await Promise.resolve(fixture('border-color')),
    (color) => {
      colors.push(color);
    }
  );
  await border.load();
  expect(colors).toEqual(['#ff7700']);
  document.body.innerHTML = new DOMParser().parseFromString(html, 'text/html').body.innerHTML;
  const cleared = mountEmoteBorderSettings(
    async () => await Promise.resolve(fixture('border-cleared')),
    (color) => {
      colors.push(color);
    }
  );
  await cleared.load();
  expect(colors).toEqual(['#ff7700', undefined]);
});
