// @vitest-environment jsdom

import { readFile } from 'node:fs/promises';
import { resolve } from 'node:path';

import { expect, test } from 'vitest';

import { mountOptionsApp } from '../src/options/app.ts';
import type {
  ExtensionPublicState,
  ExtensionRequest,
  ExtensionResponse
} from '../src/shared/types.ts';

const OPTIONS_HTML_PATH: string = resolve(import.meta.dirname, '../options.html');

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

async function loadOptionsMarkup(): Promise<void> {
  const html = await readFile(OPTIONS_HTML_PATH, 'utf8');
  const parsed = new DOMParser().parseFromString(html, 'text/html');
  document.body.replaceChildren(...parsed.body.childNodes);
}

function makeState(overrides?: Partial<ExtensionPublicState>): ExtensionPublicState {
  return {
    settings: { serverUrl: '', clientId: '', selectedGuildId: '' },
    authMode: 'signed_out',
    expiresAt: null,
    guilds: [],
    selectedGuild: null,
    redirectUri: 'https://testext.chromiumapp.org/callback',
    lastError: null,
    ...overrides
  };
}

test('options saves settings with host permission, copies redirect URI, signs in/out, and handles errors', async () => {
  await loadOptionsMarkup();
  const requestedOrigins: string[] = [];
  const copied: string[] = [];
  let grantPermission = true;
  let rejectPermission = false;
  let saveMode: 'ok' | 'fail' | 'mismatch' = 'ok';
  let signInMode: 'ok' | 'fail' | 'mismatch' = 'ok';
  let signOutMode: 'ok' | 'fail' | 'mismatch' = 'ok';
  let manualMode: 'ok' | 'fail' | 'mismatch' = 'ok';
  let failCopy = false;

  await mountOptionsApp({
    doc: document,
    sendMessage: async (request: ExtensionRequest): Promise<ExtensionResponse> => {
      if (request.type === 'getState') {
        return tick({ ok: true, type: 'getState', state: makeState() });
      }
      if (request.type === 'saveSettings') {
        if (saveMode === 'mismatch') {
          return tick({ ok: true, type: 'listGuilds', guilds: [] });
        }
        return tick(
          saveMode === 'fail' ?
            { ok: false, kind: 'invalid_input', message: 'Bad client ID' }
          : {
              ok: true,
              type: 'saveSettings',
              state: makeState({
                settings: {
                  serverUrl: request.serverUrl,
                  clientId: request.clientId,
                  selectedGuildId: ''
                }
              })
            }
        );
      }
      if (request.type === 'signIn') {
        if (signInMode === 'mismatch') {
          return tick({ ok: true, type: 'listGuilds', guilds: [] });
        }
        return tick(
          signInMode === 'fail' ?
            { ok: false, kind: 'oauth_expired', message: 'Sign-in cancelled' }
          : {
              ok: true,
              type: 'signIn',
              state: makeState({
                authMode: 'oauth',
                guilds: [{ id: '1', name: 'Alpha', icon: null, administrator: true }]
              })
            }
        );
      }
      if (request.type === 'signOut') {
        if (signOutMode === 'mismatch') {
          return tick({ ok: true, type: 'listGuilds', guilds: [] });
        }
        return tick(
          signOutMode === 'fail' ?
            { ok: false, kind: 'network', message: 'Sign-out failed' }
          : { ok: true, type: 'signOut', state: makeState() }
        );
      }
      if (request.type === 'setManualToken') {
        if (manualMode === 'mismatch') {
          return tick({ ok: true, type: 'listGuilds', guilds: [] });
        }
        return tick(
          manualMode === 'fail' ?
            { ok: false, kind: 'invalid_input', message: 'Invalid token' }
          : {
              ok: true,
              type: 'setManualToken',
              state: makeState({
                authMode: 'manual_token',
                guilds: [{ id: '1', name: 'Alpha', icon: null, administrator: true }]
              })
            }
        );
      }
      return tick({ ok: false, kind: 'malformed', message: 'unexpected' });
    },
    requestHostPermission: async (origin: string): Promise<boolean> => {
      requestedOrigins.push(origin);
      if (rejectPermission) {
        await Promise.resolve();
        throw new Error('permission API unavailable');
      }
      return tick(grantPermission);
    },
    copyText: async (text: string): Promise<void> => {
      if (failCopy) {
        await Promise.resolve();
        throw new Error('denied');
      }
      copied.push(text);
      await Promise.resolve();
    }
  });

  const serverUrl = document.getElementById('server-url');
  const clientId = document.getElementById('client-id');
  const status = document.getElementById('status-message');
  if (!(serverUrl instanceof HTMLInputElement) || !(clientId instanceof HTMLInputElement)) {
    throw new Error('Missing inputs');
  }

  serverUrl.value = 'http://not-loopback.example.com';
  document
    .getElementById('settings-form')
    ?.dispatchEvent(new Event('submit', { cancelable: true }));
  await flush();
  expect(status?.textContent).toContain('HTTPS');

  serverUrl.value = 'https://botge.example.com/';
  clientId.value = '123456789012345678';
  grantPermission = false;
  document
    .getElementById('settings-form')
    ?.dispatchEvent(new Event('submit', { cancelable: true }));
  await flush();
  expect(status?.textContent).toContain('permission denied');

  rejectPermission = true;
  document
    .getElementById('settings-form')
    ?.dispatchEvent(new Event('submit', { cancelable: true }));
  await flush();
  expect(status?.textContent).toContain('Could not request host permission');
  rejectPermission = false;

  // Preserve unsaved form edits across sign-in/sign-out/manual token actions.
  serverUrl.value = 'https://unsaved-draft.example.com';
  clientId.value = '999999999999999999';
  document.getElementById('sign-in-btn')?.click();
  await flush();
  expect(serverUrl.value).toBe('https://unsaved-draft.example.com');
  expect(clientId.value).toBe('999999999999999999');
  document.getElementById('sign-out-btn')?.click();
  await flush();
  expect(serverUrl.value).toBe('https://unsaved-draft.example.com');
  serverUrl.value = 'https://botge.example.com/';
  clientId.value = '123456789012345678';

  grantPermission = true;
  saveMode = 'fail';
  document
    .getElementById('settings-form')
    ?.dispatchEvent(new Event('submit', { cancelable: true }));
  await flush();
  expect(status?.textContent).toBe('Bad client ID');

  saveMode = 'mismatch';
  document
    .getElementById('settings-form')
    ?.dispatchEvent(new Event('submit', { cancelable: true }));
  await flush();
  expect(status?.textContent).toBe('Unexpected response.');

  saveMode = 'ok';
  document
    .getElementById('settings-form')
    ?.dispatchEvent(new Event('submit', { cancelable: true }));
  await flush();
  expect(requestedOrigins).toContain('https://botge.example.com/*');
  expect(status?.textContent).toBe('Settings saved.');

  document.getElementById('copy-redirect-btn')?.click();
  await flush();
  expect(copied).toEqual(['https://testext.chromiumapp.org/callback']);
  failCopy = true;
  document.getElementById('copy-redirect-btn')?.click();
  await flush();
  expect(status?.textContent).toBe('Could not copy Redirect URI.');

  signInMode = 'fail';
  document.getElementById('sign-in-btn')?.click();
  await flush();
  signInMode = 'mismatch';
  document.getElementById('sign-in-btn')?.click();
  await flush();
  signInMode = 'ok';
  document.getElementById('sign-in-btn')?.click();
  await flush();
  expect(document.getElementById('account-summary')?.textContent).toContain(
    'Signed in with Discord'
  );

  signOutMode = 'fail';
  document.getElementById('sign-out-btn')?.click();
  await flush();
  signOutMode = 'mismatch';
  document.getElementById('sign-out-btn')?.click();
  await flush();
  signOutMode = 'ok';
  document.getElementById('sign-out-btn')?.click();
  await flush();
  expect(document.getElementById('account-summary')?.textContent).toBe('Signed out.');

  const tokenInput = document.getElementById('manual-token-input');
  if (tokenInput instanceof HTMLInputElement) {
    tokenInput.value = 'manual_token_value';
  }
  manualMode = 'fail';
  document
    .getElementById('manual-token-form')
    ?.dispatchEvent(new Event('submit', { cancelable: true }));
  await flush();
  manualMode = 'mismatch';
  document
    .getElementById('manual-token-form')
    ?.dispatchEvent(new Event('submit', { cancelable: true }));
  await flush();
  manualMode = 'ok';
  document
    .getElementById('manual-token-form')
    ?.dispatchEvent(new Event('submit', { cancelable: true }));
  await flush();
  expect(document.getElementById('account-summary')?.textContent).toContain('manual token');
  expect(status?.textContent).toBe('Saved manual bearer token.');

  await loadOptionsMarkup();
  await mountOptionsApp({
    doc: document,
    sendMessage: async (): Promise<ExtensionResponse> =>
      tick({ ok: true, type: 'listGuilds', guilds: [] }),
    requestHostPermission: async (): Promise<boolean> => tick(true),
    copyText: async (): Promise<void> => {
      await Promise.resolve();
    }
  });
  expect(document.getElementById('status-message')?.textContent).toBe('Unexpected response.');

  document.body.replaceChildren();
  await expect(
    mountOptionsApp({
      doc: document,
      sendMessage: async (): Promise<ExtensionResponse> =>
        tick({ ok: false, kind: 'malformed', message: 'nope' }),
      requestHostPermission: async (): Promise<boolean> => tick(true),
      copyText: async (): Promise<void> => {
        await Promise.resolve();
      }
    })
  ).rejects.toThrow('Options markup is missing');
});
