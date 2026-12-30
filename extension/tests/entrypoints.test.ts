// @vitest-environment jsdom

import { readFile } from 'node:fs/promises';
import { resolve } from 'node:path';

import { expect, test, vi } from 'vitest';

import { BackgroundController } from '../src/background/controller.ts';
import { createChromePorts } from '../src/background/ports.ts';
import { parseExtensionResponse, sendExtensionMessage } from '../src/shared/runtime.ts';

async function tick<T>(value: T): Promise<T> {
  await Promise.resolve();
  return value;
}

const VALID_STATE = {
  settings: { serverUrl: 'https://b.test', clientId: '123456789012345678', selectedGuildId: '1' },
  authMode: 'oauth',
  expiresAt: 100,
  guilds: [{ id: '1', name: 'Alpha', icon: null, administrator: true }],
  selectedGuild: { id: '1', name: 'Alpha', icon: null, administrator: true },
  redirectUri: 'https://ext.chromiumapp.org/callback',
  lastError: null
} as const;

test('parseExtensionResponse validates every response variant and malformed branch', () => {
  expect(parseExtensionResponse(null)).toMatchObject({ ok: false, kind: 'malformed' });
  expect(parseExtensionResponse([])).toMatchObject({ ok: false, kind: 'malformed' });
  expect(parseExtensionResponse({ ok: false, kind: 'forbidden', message: 'No' })).toEqual({
    ok: false,
    kind: 'forbidden',
    message: 'No'
  });
  expect(parseExtensionResponse({ ok: false, kind: 'unknown', message: '' })).toEqual({
    ok: false,
    kind: 'malformed',
    message: 'Extension request failed.'
  });
  expect(parseExtensionResponse({ ok: 'yes' })).toMatchObject({ ok: false, kind: 'malformed' });
  expect(parseExtensionResponse({ ok: true, type: 'unknown' })).toMatchObject({
    ok: false,
    kind: 'malformed'
  });
  expect(parseExtensionResponse({ ok: true, type: 'getState', state: VALID_STATE })).toEqual({
    ok: true,
    type: 'getState',
    state: VALID_STATE
  });
  expect(parseExtensionResponse({ ok: true, type: 'getState', state: {} })).toMatchObject({
    ok: false,
    kind: 'malformed'
  });
  expect(
    parseExtensionResponse({
      ok: true,
      type: 'getState',
      state: { ...VALID_STATE, guilds: [null] }
    })
  ).toMatchObject({ ok: false, kind: 'malformed' });
  expect(
    parseExtensionResponse({
      ok: true,
      type: 'getState',
      state: { ...VALID_STATE, guilds: [{ id: 1 }] }
    })
  ).toMatchObject({ ok: false, kind: 'malformed' });
  expect(
    parseExtensionResponse({
      ok: true,
      type: 'getState',
      state: { ...VALID_STATE, selectedGuild: { id: 1 } }
    })
  ).toMatchObject({ ok: false, kind: 'malformed' });
  expect(
    parseExtensionResponse({
      ok: true,
      type: 'getState',
      state: { ...VALID_STATE, expiresAt: 'bad' }
    })
  ).toMatchObject({ ok: false, kind: 'malformed' });
  expect(
    parseExtensionResponse({
      ok: true,
      type: 'listGuilds',
      guilds: [{ id: '1', name: 'A', icon: null, administrator: false }]
    })
  ).toMatchObject({ ok: true, type: 'listGuilds' });
  expect(
    parseExtensionResponse({
      ok: true,
      type: 'readCatalog',
      guildId: '1',
      catalog: { message: 'ok', emotes: [], canManageEmotes: true, canComposeDiscovery: false }
    })
  ).toMatchObject({ ok: true, type: 'readCatalog', guildId: '1' });
  expect(
    parseExtensionResponse({
      ok: true,
      type: 'searchSevenTv',
      page: {
        pageCount: 1,
        emotes: [
          {
            id: '0123456789abcdef01234567',
            name: 'catJAM',
            image: '/7tv-cdn/emote/0123456789abcdef01234567/2x.webp',
            preview: null,
            animated: true,
            overlay: false,
            tags: ['cat']
          }
        ]
      }
    })
  ).toMatchObject({ ok: true, type: 'searchSevenTv' });
  expect(
    parseExtensionResponse({
      ok: true,
      type: 'searchSevenTv',
      page: { data: { emotes: { search: { pageCount: 0, items: [] } } } }
    })
  ).toMatchObject({ ok: true, type: 'searchSevenTv' });
  expect(
    parseExtensionResponse({
      ok: true,
      type: 'searchSevenTv',
      page: { pageCount: 1, emotes: [null] }
    })
  ).toMatchObject({ ok: false, kind: 'malformed' });
  expect(
    parseExtensionResponse({
      ok: true,
      type: 'searchSevenTv',
      page: { pageCount: 1, emotes: [{ id: 1 }] }
    })
  ).toMatchObject({ ok: false, kind: 'malformed' });
  expect(
    parseExtensionResponse({
      ok: true,
      type: 'searchSevenTv',
      page: {
        pageCount: 1,
        emotes: [
          {
            id: '0123456789abcdef01234567',
            name: 'badTag',
            image: '/7tv-cdn/emote/0123456789abcdef01234567/2x.webp',
            preview: null,
            animated: true,
            overlay: false,
            tags: [42]
          }
        ]
      }
    })
  ).toMatchObject({ ok: false, kind: 'malformed' });
  expect(
    parseExtensionResponse({
      ok: true,
      type: 'addEmote',
      guildId: '1',
      result: { message: 'Added', added: true }
    })
  ).toMatchObject({ ok: true, type: 'addEmote' });
  expect(
    parseExtensionResponse({
      ok: true,
      type: 'removeEmote',
      guildId: '1',
      result: { message: 'Removed', removed: true }
    })
  ).toMatchObject({ ok: true, type: 'removeEmote' });
  expect(
    parseExtensionResponse({
      ok: true,
      type: 'getContentStatus',
      status: {
        emoteId: '0123456789abcdef01234567',
        configured: true,
        signedIn: true,
        guildId: '1',
        guildName: 'Alpha',
        inCatalog: false,
        canManageEmotes: true,
        error: null
      }
    })
  ).toMatchObject({ ok: true, type: 'getContentStatus' });
  expect(
    parseExtensionResponse({ ok: true, type: 'getContentStatus', status: null })
  ).toMatchObject({ ok: false, kind: 'malformed' });
  expect(parseExtensionResponse({ ok: true, type: 'getContentStatus', status: {} })).toMatchObject({
    ok: false,
    kind: 'malformed'
  });
  expect(
    parseExtensionResponse({ ok: true, type: 'addEmote', guildId: '1', result: {} })
  ).toMatchObject({ ok: false, kind: 'malformed' });
});

test('createChromePorts, background listener, popup, options, and content entry points execute cleanly', async () => {
  const store = new Map<string, unknown>();
  const listeners: ((
    message: unknown,
    sender: Readonly<{ id?: string; url?: string; tab?: object }>,
    sendResponse: (response: unknown) => void
  ) => boolean)[] = [];
  let cancelAuth = false;
  const openOptionsPage = vi.fn<() => Promise<void>>(async () => {
    await Promise.resolve();
  });
  const requestPermission = vi.fn<() => Promise<boolean>>(async () => tick(true));
  const containsPermission = vi.fn<() => Promise<boolean>>(async () => tick(true));
  const writeText = vi.fn<() => Promise<void>>(async () => {
    await Promise.resolve();
  });
  const storageListeners: ((
    changes: Readonly<Record<string, unknown>>,
    areaName: string
  ) => void)[] = [];

  const mockChrome = {
    storage: {
      onChanged: {
        addListener: (
          fn: (changes: Readonly<Record<string, unknown>>, areaName: string) => void
        ): void => {
          storageListeners.push(fn);
        },
        removeListener: (): void => {
          storageListeners.pop();
        }
      },
      local: {
        get: async (key: string): Promise<Record<string, unknown>> =>
          tick({ [key]: store.get(key) }),
        set: async (items: Readonly<Record<string, unknown>>): Promise<void> => {
          for (const [k, v] of Object.entries(items)) {
            store.set(k, v);
          }
          await Promise.resolve();
        },
        remove: async (key: string): Promise<void> => {
          store.delete(key);
          await Promise.resolve();
        }
      }
    },
    identity: {
      getRedirectURL: (path: string): string => `https://mockext.chromiumapp.org/${path}`,
      launchWebAuthFlow: async (): Promise<string | undefined> =>
        tick(cancelAuth ? undefined : 'https://mockext.chromiumapp.org/callback?code=c&state=s')
    },
    permissions: { request: requestPermission, contains: containsPermission },
    runtime: {
      id: 'mock-ext-id',
      getURL: (path: string): string => `chrome-extension://mock-ext-id/${path}`,
      openOptionsPage,
      onMessage: {
        addListener: (
          fn: (
            message: unknown,
            sender: Readonly<{ id?: string; url?: string; tab?: object }>,
            sendResponse: (response: unknown) => void
          ) => boolean
        ): void => {
          listeners.push(fn);
        }
      },
      sendMessage: async (req: Readonly<{ type: string }>): Promise<unknown> => {
        if (req.type === 'getState') {
          return tick({ ok: true, type: 'getState', state: VALID_STATE });
        }
        if (req.type === 'readCatalog') {
          return tick({
            ok: true,
            type: 'readCatalog',
            guildId: '1',
            catalog: {
              message: 'ok',
              canManageEmotes: true,
              canComposeDiscovery: false,
              emotes: [
                {
                  name: 'KEKW',
                  source: '7TV',
                  image: '/7tv-cdn/emote/0123456789abcdef01234567/2x.webp',
                  animated: true,
                  overlaying: false,
                  tags: [],
                  added: false
                }
              ]
            }
          });
        }
        return tick({ ok: true, type: 'listGuilds', guilds: [] });
      }
    }
  };

  Object.defineProperty(globalThis, 'chrome', { value: mockChrome, configurable: true });
  Object.defineProperty(navigator, 'clipboard', { value: { writeText }, configurable: true });

  const ports = createChromePorts();
  expect(await ports.storage.loadSettings()).toEqual({
    serverUrl: '',
    clientId: '',
    selectedGuildId: ''
  });
  store.set('botge_settings', { serverUrl: 123, clientId: null, selectedGuildId: false });
  expect(await ports.storage.loadSettings()).toEqual({
    serverUrl: '',
    clientId: '',
    selectedGuildId: ''
  });
  store.set('botge_tokens', { accessToken: 123 });
  expect(await ports.storage.loadTokens()).toBeNull();
  await ports.storage.saveSettings({
    serverUrl: 'https://b.test',
    clientId: '123456789012345678',
    selectedGuildId: '1'
  });
  expect((await ports.storage.loadSettings()).serverUrl).toBe('https://b.test');
  await ports.storage.saveTokens({
    accessToken: 'tok',
    refreshToken: 'ref',
    expiresAt: 1234,
    scope: 'identify'
  });
  expect((await ports.storage.loadTokens())?.accessToken).toBe('tok');
  store.set('botge_tokens', { accessToken: 'tok2', refreshToken: '', expiresAt: 1234 });
  expect(await ports.storage.loadTokens()).toEqual({
    accessToken: 'tok2',
    refreshToken: null,
    expiresAt: 1234,
    scope: 'identify'
  });
  await ports.storage.clearTokens();
  expect(await ports.storage.loadTokens()).toBeNull();
  expect(ports.identity.getRedirectUri()).toBe('https://mockext.chromiumapp.org/callback');
  expect(await ports.identity.launchAuthFlow('https://discord.com')).toContain('code=c');
  cancelAuth = true;
  await expect(ports.identity.launchAuthFlow('https://discord.com')).rejects.toThrow('cancelled');
  expect(ports.clock.nowSeconds()).toBeGreaterThan(0);

  const msgRes = await sendExtensionMessage({ type: 'listGuilds' });
  expect(msgRes).toEqual({ ok: true, type: 'listGuilds', guilds: [] });

  await ports.storage.saveCachedGuilds([
    { id: '1', name: 'Alpha', icon: null, administrator: true }
  ]);
  expect(await ports.storage.loadCachedGuilds()).toEqual([
    { id: '1', name: 'Alpha', icon: null, administrator: true }
  ]);
  store.set('botge_guilds', [null, { id: 1 }]);
  expect(await ports.storage.loadCachedGuilds()).toEqual([]);
  store.set('botge_guilds', 'not-array');
  expect(await ports.storage.loadCachedGuilds()).toEqual([]);
  expect(await ports.hasHostPermission?.('https://b.test/*')).toBe(true);

  const { isAllowedSenderRequest, registerBackgroundListener } =
    await import('../src/background/index.ts');
  const extSender = {
    id: 'mock-ext-id',
    url: 'chrome-extension://mock-ext-id/popup.html'
  } as const;
  const tabSender = {
    id: 'mock-ext-id',
    url: 'https://7tv.app/emotes/0123456789abcdef01234567',
    tab: { id: 1 }
  } as const;
  expect(
    isAllowedSenderRequest(
      { type: 'getState' },
      extSender,
      'mock-ext-id',
      'chrome-extension://mock-ext-id/'
    )
  ).toBe(true);
  expect(
    isAllowedSenderRequest(
      { type: 'getState' },
      tabSender,
      'mock-ext-id',
      'chrome-extension://mock-ext-id/'
    )
  ).toBe(false);
  expect(
    isAllowedSenderRequest(
      { type: 'getContentStatus', emoteId: '0123456789abcdef01234567' },
      tabSender,
      'mock-ext-id',
      'chrome-extension://mock-ext-id/'
    )
  ).toBe(true);
  expect(
    isAllowedSenderRequest(
      { type: 'addEmote', emoteId: '0123456789abcdef01234567' },
      tabSender,
      'mock-ext-id',
      'chrome-extension://mock-ext-id/'
    )
  ).toBe(true);
  expect(
    isAllowedSenderRequest(
      { type: 'addEmote', emoteId: '0123456789abcdef01234567', guildId: '999' },
      tabSender,
      'mock-ext-id',
      'chrome-extension://mock-ext-id/'
    )
  ).toBe(false);
  expect(
    isAllowedSenderRequest(
      { type: 'getContentStatus', emoteId: '0123456789abcdef01234567' },
      { id: 'other-ext', url: 'https://7tv.app/' },
      'mock-ext-id',
      'chrome-extension://mock-ext-id/'
    )
  ).toBe(false);

  const controller = new BackgroundController(ports);
  registerBackgroundListener(controller);
  const listener = listeners.at(-1);
  expect(listener).toBeDefined();

  const invalidReply = await new Promise<unknown>((done) => {
    listener?.({ bogus: true }, extSender, done);
  });
  expect(invalidReply).toMatchObject({ ok: false, kind: 'invalid_input' });

  const forbiddenReply = await new Promise<unknown>((done) => {
    listener?.({ type: 'signOut' }, tabSender, done);
  });
  expect(forbiddenReply).toMatchObject({ ok: false, kind: 'forbidden' });

  const validReply = await new Promise<unknown>((done) => {
    listener?.({ type: 'getState' }, extSender, done);
  });
  expect(validReply).toMatchObject({ ok: true, type: 'getState' });

  const popupHtml = await readFile(resolve(import.meta.dirname, '../popup.html'), 'utf8');
  const popupDoc = new DOMParser().parseFromString(popupHtml, 'text/html');
  document.body.replaceChildren(...popupDoc.body.childNodes);
  await import('../src/popup/index.ts');
  await new Promise<void>((done) => {
    setTimeout(done, 10);
  });
  document.getElementById('options-button')?.click();
  const copyEmoteBtn = document.querySelector('.emote-card button');
  if (copyEmoteBtn instanceof HTMLButtonElement) {
    copyEmoteBtn.click();
  }
  await Promise.resolve();
  expect(openOptionsPage).toHaveBeenCalledTimes(1);
  expect(writeText).toHaveBeenCalledTimes(1);

  const optionsHtml = await readFile(resolve(import.meta.dirname, '../options.html'), 'utf8');
  const optionsDoc = new DOMParser().parseFromString(optionsHtml, 'text/html');
  document.body.replaceChildren(...optionsDoc.body.childNodes);
  await import('../src/options/index.ts');
  await Promise.resolve();
  const urlInput = document.getElementById('server-url');
  if (urlInput instanceof HTMLInputElement) {
    urlInput.value = 'https://botge.example.com';
  }
  document
    .getElementById('settings-form')
    ?.dispatchEvent(new Event('submit', { cancelable: true }));
  await Promise.resolve();
  document.getElementById('copy-redirect-btn')?.click();
  await Promise.resolve();
  expect(requestPermission).toHaveBeenCalledTimes(1);
  expect(writeText).toHaveBeenCalledTimes(2);

  Object.defineProperty(window, 'location', {
    value: new URL('https://7tv.app/emotes/0123456789abcdef01234567'),
    configurable: true
  });
  const { subscribeStorageInvalidation } = await import('../src/content/seventv.ts');
  await Promise.resolve();
  expect(document.querySelector('[data-botge-extension-root]')).not.toBeNull();
  let invalidations = 0;
  const unsub = subscribeStorageInvalidation((): void => {
    invalidations += 1;
  });
  storageListeners.at(-1)?.({ botge_settings: {} }, 'local');
  storageListeners.at(-1)?.({ botge_tokens: {} }, 'local');
  storageListeners.at(-1)?.({ other: {} }, 'sync');
  expect(invalidations).toBe(2);
  unsub();
  await Promise.resolve();

  mockChrome.runtime.sendMessage = async (): Promise<unknown> => {
    await Promise.resolve();
    throw new Error('Extension context invalidated.');
  };
  expect(await sendExtensionMessage({ type: 'getState' })).toMatchObject({
    ok: false,
    kind: 'network'
  });
});
