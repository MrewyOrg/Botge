// @vitest-environment jsdom

import { readFile } from 'node:fs/promises';
import { resolve } from 'node:path';

import { expect, test, vi } from 'vitest';

import { mountPopupApp } from '../src/popup/app.ts';
import type {
  ExtensionPublicState,
  ExtensionRequest,
  ExtensionResponse
} from '../src/shared/types.ts';

const POPUP_HTML_PATH: string = resolve(import.meta.dirname, '../popup.html');

async function tick<T>(value: T): Promise<T> {
  await Promise.resolve();
  return value;
}

async function flush(): Promise<void> {
  await Promise.resolve();
  await Promise.resolve();
  await new Promise<void>((done) => {
    setTimeout(done, 0);
  });
}

async function loadPopupMarkup(): Promise<void> {
  const html = await readFile(POPUP_HTML_PATH, 'utf8');
  const parsed = new DOMParser().parseFromString(html, 'text/html');
  document.body.replaceChildren(...parsed.body.childNodes);
}

function signedInState(): ExtensionPublicState {
  return {
    settings: {
      serverUrl: 'https://botge.example.com',
      clientId: '123456789012345678',
      selectedGuildId: '111'
    },
    authMode: 'oauth',
    expiresAt: 9_999,
    guilds: [
      { id: '111', name: 'Alpha', icon: null, administrator: true },
      { id: '222', name: 'Beta', icon: null, administrator: false }
    ],
    selectedGuild: { id: '111', name: 'Alpha', icon: null, administrator: true },
    redirectUri: 'https://ext.chromiumapp.org/callback',
    lastError: null
  };
}

test('popup handles unconfigured, signed-out sign-in, empty guilds, and mismatched responses', async () => {
  await loadPopupMarkup();
  const openOptions = vi.fn<() => void>();
  await mountPopupApp({
    doc: document,
    sendMessage: async (request: ExtensionRequest): Promise<ExtensionResponse> => {
      if (request.type === 'getState') {
        return tick({
          ok: true,
          type: 'getState',
          state: {
            ...signedInState(),
            settings: { serverUrl: '', clientId: '', selectedGuildId: '' },
            authMode: 'signed_out',
            guilds: [],
            selectedGuild: null
          }
        });
      }
      return tick({ ok: false, kind: 'network', message: 'nope' });
    },
    openOptionsPage: openOptions,
    copyText: async (): Promise<void> => {
      await Promise.resolve();
    }
  });
  expect(document.getElementById('auth-panel')?.hidden).toBe(false);
  expect(document.getElementById('workspace')?.hidden).toBe(true);
  document.getElementById('options-button')?.click();
  document.getElementById('open-options-button')?.click();
  expect(openOptions).toHaveBeenCalledTimes(2);

  await loadPopupMarkup();
  let signInMode: 'fail' | 'mismatch' | 'ok' = 'fail';
  await mountPopupApp({
    doc: document,
    sendMessage: async (request: ExtensionRequest): Promise<ExtensionResponse> => {
      if (request.type === 'getState') {
        return tick({
          ok: true,
          type: 'getState',
          state: {
            ...signedInState(),
            authMode: 'signed_out',
            guilds: [],
            selectedGuild: null,
            lastError: 'Previous error'
          }
        });
      }
      if (request.type === 'signIn') {
        if (signInMode === 'mismatch') {
          return tick({ ok: true, type: 'listGuilds', guilds: [] });
        }
        return tick(
          signInMode === 'ok' ?
            {
              ok: true,
              type: 'signIn',
              state: { ...signedInState(), guilds: [], selectedGuild: null }
            }
          : { ok: false, kind: 'oauth_expired', message: 'Cancelled' }
        );
      }
      return tick({ ok: false, kind: 'malformed', message: 'unexpected' });
    },
    openOptionsPage: openOptions,
    copyText: async (): Promise<void> => {
      await Promise.resolve();
    }
  });
  expect(document.getElementById('auth-message')?.textContent).toBe('Previous error');
  document.getElementById('sign-in-button')?.click();
  await flush();
  expect(document.getElementById('status-message')?.textContent).toBe('Cancelled');
  signInMode = 'mismatch';
  document.getElementById('sign-in-button')?.click();
  await flush();
  expect(document.getElementById('status-message')?.textContent).toBe('Unexpected response.');
  signInMode = 'ok';
  document.getElementById('sign-in-button')?.click();
  await flush();
  expect(document.getElementById('status-message')?.textContent).toBe(
    'No shared Botge servers found.'
  );

  await loadPopupMarkup();
  await mountPopupApp({
    doc: document,
    sendMessage: async (): Promise<ExtensionResponse> =>
      tick({ ok: true, type: 'listGuilds', guilds: [] }),
    openOptionsPage: openOptions,
    copyText: async (): Promise<void> => {
      await Promise.resolve();
    }
  });
  expect(document.getElementById('status-message')?.textContent).toBe('Unexpected response.');

  document.body.replaceChildren();
  await expect(
    mountPopupApp({
      doc: document,
      sendMessage: async (): Promise<ExtensionResponse> =>
        tick({ ok: false, kind: 'malformed', message: 'nope' }),
      openOptionsPage: openOptions,
      copyText: async (): Promise<void> => {
        await Promise.resolve();
      }
    })
  ).rejects.toThrow('Popup markup is missing');
});

test('popup loads catalog, filters, copies, removes, switches tabs, handles errors, and adds from 7TV', async () => {
  await loadPopupMarkup();
  const copied: string[] = [];
  const actions: string[] = [];
  let failCopy = false;
  let selectMode: 'ok' | 'fail' | 'mismatch' = 'ok';
  let catalogMode: 'ok' | 'fail' | 'mismatch' = 'ok';
  let discoveryMode: 'ok' | 'empty' | 'fail' | 'mismatch' = 'ok';
  let addMode: 'ok' | 'fail' | 'mismatch' = 'ok';
  let removeMode: 'ok' | 'fail' | 'mismatch' = 'ok';
  let canManage = true;

  await mountPopupApp({
    doc: document,
    sendMessage: async (request: ExtensionRequest): Promise<ExtensionResponse> => {
      actions.push(request.type);
      if (request.type === 'getState') {
        return tick({ ok: true, type: 'getState', state: signedInState() });
      }
      if (request.type === 'selectGuild') {
        if (selectMode === 'mismatch') {
          return tick({ ok: true, type: 'listGuilds', guilds: [] });
        }
        return tick(
          selectMode === 'fail' ?
            { ok: false, kind: 'invalid_input', message: 'Bad guild' }
          : { ok: true, type: 'selectGuild', state: signedInState() }
        );
      }
      if (request.type === 'readCatalog') {
        if (catalogMode === 'mismatch') {
          return tick({ ok: true, type: 'listGuilds', guilds: [] });
        }
        if (catalogMode === 'fail') {
          return tick({ ok: false, kind: 'unavailable', message: 'Catalog down' });
        }
        return tick({
          ok: true,
          type: 'readCatalog',
          guildId: '111',
          catalog: {
            message: 'ok',
            canManageEmotes: canManage,
            canComposeDiscovery: false,
            emotes: [
              {
                name: 'KEKW',
                source: '7TV',
                image: '/7tv-cdn/emote/0123456789abcdef01234567/2x.webp',
                animated: true,
                overlaying: false,
                tags: ['laugh'],
                added: true,
                sevenTVId: '0123456789abcdef01234567'
              },
              {
                name: 'badPath',
                source: '7TV',
                image: 'invalid',
                animated: false,
                overlaying: true,
                tags: [],
                added: false
              }
            ]
          }
        });
      }
      if (request.type === 'searchSevenTv') {
        if (discoveryMode === 'mismatch') {
          return tick({ ok: true, type: 'listGuilds', guilds: [] });
        }
        if (discoveryMode === 'fail') {
          return tick({ ok: false, kind: 'unavailable', message: '7TV down' });
        }
        return tick({
          ok: true,
          type: 'searchSevenTv',
          page: {
            pageCount: 2,
            emotes:
              discoveryMode === 'empty' ?
                []
              : [
                  {
                    id: '01JABCDEFGHJKMNPQRSTVWXYZ0',
                    name: 'catJAM',
                    image: '/7tv-cdn/emote/01JABCDEFGHJKMNPQRSTVWXYZ0/2x.webp',
                    preview: null,
                    animated: true,
                    overlay: false,
                    tags: []
                  }
                ]
          }
        });
      }
      if (request.type === 'addEmote') {
        if (addMode === 'mismatch') {
          return tick({ ok: true, type: 'listGuilds', guilds: [] });
        }
        return tick(
          addMode === 'fail' ?
            { ok: false, kind: 'conflict', message: 'Already exists' }
          : {
              ok: true,
              type: 'addEmote',
              guildId: '111',
              result: { message: 'Added catJAM.', added: true }
            }
        );
      }
      if (removeMode === 'mismatch') {
        return tick({ ok: true, type: 'listGuilds', guilds: [] });
      }
      return tick(
        removeMode === 'fail' ?
          { ok: false, kind: 'forbidden', message: 'Cannot remove' }
        : {
            ok: true,
            type: 'removeEmote',
            guildId: '111',
            result: { message: 'Removed KEKW.', removed: true }
          }
      );
    },
    openOptionsPage: vi.fn<() => void>(),
    copyText: async (text: string): Promise<void> => {
      if (failCopy) {
        await Promise.resolve();
        throw new Error('denied');
      }
      copied.push(text);
      await Promise.resolve();
    }
  });

  expect(document.getElementById('workspace')?.hidden).toBe(false);
  expect(document.querySelectorAll('.emote-card')).toHaveLength(2);

  const copyBtn = document.querySelector('.emote-card button');
  if (copyBtn instanceof HTMLButtonElement) {
    copyBtn.click();
    await flush();
    failCopy = true;
    copyBtn.click();
    await flush();
  }
  expect(copied).toEqual(['KEKW']);
  expect(document.getElementById('status-message')?.textContent).toBe('Could not copy emote name.');

  const removeBtn = document.querySelector('.danger-btn');
  if (removeBtn instanceof HTMLButtonElement) {
    removeMode = 'fail';
    removeBtn.click();
    await flush();
    removeMode = 'mismatch';
    removeBtn.click();
    await flush();
    removeMode = 'ok';
    removeBtn.click();
    await flush();
  }
  expect(actions).toContain('removeEmote');

  const motion = document.getElementById('motion-select');
  const overlay = document.getElementById('overlay-select');
  if (motion instanceof HTMLSelectElement && overlay instanceof HTMLSelectElement) {
    motion.value = 'animated';
    motion.dispatchEvent(new Event('change'));
    overlay.value = 'regular';
    overlay.dispatchEvent(new Event('change'));
  }
  const search = document.getElementById('search-input');
  if (search instanceof HTMLInputElement) {
    search.value = 'none-matches';
    search.dispatchEvent(new Event('input'));
  }
  expect(document.querySelectorAll('.emote-card')).toHaveLength(0);

  const guildSelect = document.getElementById('guild-select');
  if (guildSelect instanceof HTMLSelectElement) {
    selectMode = 'fail';
    guildSelect.value = '222';
    guildSelect.dispatchEvent(new Event('change'));
    await flush();
    selectMode = 'mismatch';
    guildSelect.dispatchEvent(new Event('change'));
    await flush();
    selectMode = 'ok';
    guildSelect.dispatchEvent(new Event('change'));
    await flush();
  }

  document.getElementById('tab-discovery')?.click();
  await flush();
  const addBtn = document.querySelector('.emote-card .primary-btn');
  if (addBtn instanceof HTMLButtonElement) {
    addMode = 'fail';
    addBtn.click();
    await flush();
    addMode = 'mismatch';
    addBtn.click();
    await flush();
    addMode = 'ok';
    addBtn.click();
    await flush();
  }

  if (motion instanceof HTMLSelectElement && overlay instanceof HTMLSelectElement) {
    motion.dispatchEvent(new Event('change'));
    overlay.dispatchEvent(new Event('change'));
  }
  document.getElementById('mode-top')?.click();
  document.getElementById('next-page')?.click();
  await flush();
  document.getElementById('prev-page')?.click();
  document.getElementById('mode-trending')?.click();
  await flush();

  // Exercise non-manager discovery card label ('View').
  canManage = false;
  document.getElementById('refresh-button')?.click();
  await flush();
  document.getElementById('discovery-search-btn')?.click();
  await flush();

  discoveryMode = 'empty';
  document.getElementById('discovery-search-btn')?.click();
  await flush();
  discoveryMode = 'mismatch';
  document.getElementById('discovery-search-btn')?.click();
  await flush();
  discoveryMode = 'fail';
  document.getElementById('discovery-search-btn')?.click();
  await flush();

  catalogMode = 'mismatch';
  document.getElementById('refresh-button')?.click();
  await flush();
  catalogMode = 'fail';
  document.getElementById('refresh-button')?.click();
  await flush();

  document.getElementById('tab-catalog')?.click();
  expect(actions).toContain('searchSevenTv');
});

test('popup disables signIn without clientId, preserves add/remove toast, submits discovery on Enter, and drops stale responses', async () => {
  await loadPopupMarkup();
  await mountPopupApp({
    doc: document,
    sendMessage: async (): Promise<ExtensionResponse> =>
      tick({
        ok: true,
        type: 'getState',
        state: {
          ...signedInState(),
          settings: { serverUrl: 'https://botge.example.com', clientId: '', selectedGuildId: '' },
          authMode: 'signed_out',
          guilds: [],
          selectedGuild: null
        }
      }),
    openOptionsPage: vi.fn<() => void>(),
    copyText: async (): Promise<void> => {
      await Promise.resolve();
    }
  });
  const signInBtn = document.getElementById('sign-in-button');
  expect(signInBtn instanceof HTMLButtonElement && signInBtn.disabled).toBe(true);
  signInBtn?.dispatchEvent(new MouseEvent('click'));

  // Toast preserved after addEmote triggers background catalog refresh, and Enter submits discovery.
  await loadPopupMarkup();
  const discoveryQueries: string[] = [];
  let resolveFirstCatalog: ((res: ExtensionResponse) => void) | undefined;
  let catalogCall = 0;

  await mountPopupApp({
    doc: document,
    sendMessage: async (request: ExtensionRequest): Promise<ExtensionResponse> => {
      if (request.type === 'getState' || request.type === 'selectGuild') {
        return tick({ ok: true, type: request.type, state: signedInState() });
      }
      if (request.type === 'readCatalog') {
        catalogCall += 1;
        if (catalogCall === 2) {
          await Promise.resolve();
          return new Promise<ExtensionResponse>((done) => {
            resolveFirstCatalog = done;
          });
        }
        return tick({
          ok: true,
          type: 'readCatalog',
          guildId: request.guildId ?? '111',
          catalog: { message: 'ok', canManageEmotes: true, canComposeDiscovery: false, emotes: [] }
        });
      }
      if (request.type === 'searchSevenTv') {
        discoveryQueries.push(request.filter.query);
        return tick({
          ok: true,
          type: 'searchSevenTv',
          page: {
            pageCount: 1,
            emotes: [
              {
                id: '01JABCDEFGHJKMNPQRSTVWXYZ0',
                name: 'catJAM',
                image: '/7tv-cdn/emote/01JABCDEFGHJKMNPQRSTVWXYZ0/2x.webp',
                preview: null,
                animated: true,
                overlay: false,
                tags: []
              }
            ]
          }
        });
      }
      return tick({
        ok: true,
        type: 'addEmote',
        guildId: '111',
        result: { message: 'Added catJAM!', added: true }
      });
    },
    openOptionsPage: vi.fn<() => void>(),
    copyText: async (): Promise<void> => {
      await Promise.resolve();
    }
  });

  // Trigger stale catalog load #2, then newer load #3 on guild switch.
  const guildSelect = document.getElementById('guild-select');
  if (guildSelect instanceof HTMLSelectElement) {
    guildSelect.value = '111';
    guildSelect.dispatchEvent(new Event('change'));
    await flush();
    guildSelect.value = '222';
    guildSelect.dispatchEvent(new Event('change'));
    await flush();
  }
  resolveFirstCatalog?.({
    ok: true,
    type: 'readCatalog',
    guildId: '111',
    catalog: {
      message: 'stale',
      canManageEmotes: true,
      canComposeDiscovery: false,
      emotes: [
        {
          name: 'StaleEmote',
          source: '7TV',
          image: '/7tv-cdn/emote/0123456789abcdef01234567/2x.webp',
          animated: false,
          overlaying: false,
          tags: [],
          added: false
        }
      ]
    }
  });
  await flush();
  expect(document.querySelectorAll('.emote-card')).toHaveLength(0);

  // Switch to discovery, press Enter to search, then click Add and confirm toast is preserved.
  document.getElementById('tab-discovery')?.click();
  await flush();
  const search = document.getElementById('search-input');
  if (search instanceof HTMLInputElement) {
    search.value = 'jam';
    search.dispatchEvent(new KeyboardEvent('keydown', { key: 'Enter', cancelable: true }));
    await flush();
  }
  expect(discoveryQueries).toContain('jam');

  const addBtn = document.querySelector('.emote-card .primary-btn');
  if (addBtn instanceof HTMLButtonElement) {
    addBtn.click();
    await flush();
  }
  expect(document.getElementById('status-message')?.textContent).toBe('Added catJAM!');
});
