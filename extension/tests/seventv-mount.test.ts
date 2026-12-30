// @vitest-environment jsdom

import { afterEach, expect, test } from 'vitest';

import { mountSevenTvIntegration } from '../src/content/seventv-mount.ts';
import type { ExtensionRequest, ExtensionResponse } from '../src/shared/types.ts';

const EMOTE_ID = '0123456789abcdef01234567' as const;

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

afterEach(() => {
  document.body.replaceChildren();
  window.history.replaceState(null, '', '/');
});

test('mounts Shadow-DOM Add button on 7tv.app emote page and adds emote', async () => {
  Object.defineProperty(window, 'location', {
    value: new URL(`https://7tv.app/emotes/${EMOTE_ID}`),
    configurable: true
  });
  const sent: ExtensionRequest[] = [];
  const handle = mountSevenTvIntegration({
    doc: document,
    win: window,
    sendMessage: async (request: ExtensionRequest): Promise<ExtensionResponse> => {
      sent.push(request);
      if (request.type === 'getContentStatus') {
        return tick({
          ok: true,
          type: 'getContentStatus',
          status: {
            emoteId: EMOTE_ID,
            configured: true,
            signedIn: true,
            guildId: '1',
            guildName: 'Alpha',
            inCatalog: false,
            canManageEmotes: true,
            error: null
          }
        });
      }
      return tick({
        ok: true,
        type: 'addEmote',
        guildId: '1',
        result: { message: 'Added!', added: true }
      });
    }
  });

  await flush();
  const host = document.querySelector('[data-botge-extension-root]');
  expect(host).not.toBeNull();
  const shadow = host?.shadowRoot;
  const button = shadow?.querySelector('button');
  expect(button?.textContent).toBe('Add to Alpha');
  expect(button?.disabled).toBe(false);

  await handle.refresh();
  expect(document.querySelectorAll('[data-botge-extension-root]')).toHaveLength(1);

  button?.click();
  await flush();
  expect(sent.some((req) => req.type === 'addEmote' && req.emoteId === EMOTE_ID)).toBe(true);
  expect(button?.textContent).toBe('In Alpha');
  expect(button?.disabled).toBe(true);

  handle.dispose();
  expect(document.querySelectorAll('[data-botge-extension-root]')).toHaveLength(0);
});

test('renders unconfigured, signed-out, already-in-catalog, read-only, null-guild, and error states', async () => {
  const states: readonly ExtensionResponse[] = [
    {
      ok: true,
      type: 'getContentStatus',
      status: {
        emoteId: EMOTE_ID,
        configured: false,
        signedIn: false,
        guildId: null,
        guildName: null,
        inCatalog: false,
        canManageEmotes: false,
        error: null
      }
    },
    {
      ok: true,
      type: 'getContentStatus',
      status: {
        emoteId: EMOTE_ID,
        configured: true,
        signedIn: false,
        guildId: null,
        guildName: null,
        inCatalog: false,
        canManageEmotes: false,
        error: null
      }
    },
    {
      ok: true,
      type: 'getContentStatus',
      status: {
        emoteId: EMOTE_ID,
        configured: true,
        signedIn: true,
        guildId: '1',
        guildName: null,
        inCatalog: true,
        canManageEmotes: true,
        error: null
      }
    },
    {
      ok: true,
      type: 'getContentStatus',
      status: {
        emoteId: EMOTE_ID,
        configured: true,
        signedIn: true,
        guildId: '1',
        guildName: 'Alpha',
        inCatalog: false,
        canManageEmotes: false,
        error: null
      }
    },
    {
      ok: true,
      type: 'getContentStatus',
      status: {
        emoteId: EMOTE_ID,
        configured: true,
        signedIn: true,
        guildId: '1',
        guildName: 'Alpha',
        inCatalog: false,
        canManageEmotes: true,
        error: 'Botge offline'
      }
    },
    { ok: false, kind: 'network', message: 'Offline' },
    { ok: true, type: 'listGuilds', guilds: [] }
  ];

  const expectedLabels = [
    'Set up Botge',
    'Sign in required',
    'In server',
    'Add to Alpha',
    'Unavailable',
    'Unavailable',
    'Unavailable'
  ] as const;

  Object.defineProperty(window, 'location', {
    value: new URL(`https://7tv.app/emotes/${EMOTE_ID}`),
    configurable: true
  });

  for (let index = 0; index < states.length; index += 1) {
    const response = states[index];
    if (response === undefined) {
      continue;
    }
    const handle = mountSevenTvIntegration({
      doc: document,
      win: window,
      sendMessage: async (): Promise<ExtensionResponse> => tick(response)
    });
    await flush();
    const button = document
      .querySelector('[data-botge-extension-root]')
      ?.shadowRoot?.querySelector('button');
    expect(button?.textContent).toBe(expectedLabels[index]);
    expect(button?.disabled).toBe(true);
    handle.dispose();
  }
});

test('removes card when leaving emote page and handles add failure and rejections gracefully', async () => {
  Object.defineProperty(window, 'location', {
    value: new URL('https://7tv.app/emotes'),
    configurable: true
  });
  let rejectAdd = false;
  const handle = mountSevenTvIntegration({
    doc: document,
    win: window,
    sendMessage: async (request: ExtensionRequest): Promise<ExtensionResponse> => {
      if (request.type === 'getContentStatus') {
        return tick({
          ok: true,
          type: 'getContentStatus',
          status: {
            emoteId: EMOTE_ID,
            configured: true,
            signedIn: true,
            guildId: '1',
            guildName: 'Alpha',
            inCatalog: false,
            canManageEmotes: true,
            error: null
          }
        });
      }
      if (rejectAdd) {
        await Promise.resolve();
        throw new Error('disconnected');
      }
      return tick({ ok: false, kind: 'conflict', message: 'Duplicate emote.' });
    }
  });
  await flush();
  expect(document.querySelector('[data-botge-extension-root]')).toBeNull();

  Object.defineProperty(window, 'location', {
    value: new URL(`https://7tv.app/emotes/${EMOTE_ID}`),
    configurable: true
  });
  window.dispatchEvent(new PopStateEvent('popstate'));
  await flush();
  const shadow = document.querySelector('[data-botge-extension-root]')?.shadowRoot;
  const button = shadow?.querySelector('button');
  expect(button?.textContent).toBe('Add to Alpha');
  button?.click();
  await flush();
  expect(button?.disabled).toBe(false);
  expect(shadow?.querySelector('.status')?.textContent).toBe('Duplicate emote.');

  rejectAdd = true;
  button?.click();
  await flush();
  expect(button?.disabled).toBe(false);
  expect(shadow?.querySelector('.status')?.textContent).toBe(
    'Could not reach the Botge extension.'
  );
  handle.dispose();

  const failingStatus = mountSevenTvIntegration({
    doc: document,
    win: window,
    sendMessage: async (): Promise<ExtensionResponse> => {
      await Promise.resolve();
      throw new Error('offline');
    }
  });
  await flush();
  expect(
    document.querySelector('[data-botge-extension-root]')?.shadowRoot?.querySelector('.status')
      ?.textContent
  ).toBe('Could not reach the Botge extension.');
  failingStatus.dispose();
});

test('ignores stale responses after route change and ignores clicks while disabled', async () => {
  const otherId = '01JABCDEFGHJKMNPQRSTVWXYZ0' as const;
  let resolveFirstStatus: ((value: ExtensionResponse) => void) | undefined;
  let resolveAdd: ((value: ExtensionResponse) => void) | undefined;
  let callCount = 0;

  Object.defineProperty(window, 'location', {
    value: new URL(`https://7tv.app/emotes/${EMOTE_ID}`),
    configurable: true
  });
  const handle = mountSevenTvIntegration({
    doc: document,
    win: window,
    sendMessage: async (request: ExtensionRequest): Promise<ExtensionResponse> => {
      if (request.type === 'getContentStatus') {
        callCount += 1;
        if (callCount === 1) {
          await Promise.resolve();
          return new Promise<ExtensionResponse>((done) => {
            resolveFirstStatus = done;
          });
        }
        return tick({
          ok: true,
          type: 'getContentStatus',
          status: {
            emoteId: otherId,
            configured: true,
            signedIn: true,
            guildId: '1',
            guildName: 'Alpha',
            inCatalog: false,
            canManageEmotes: true,
            error: null
          }
        });
      }
      await Promise.resolve();
      return new Promise<ExtensionResponse>((done) => {
        resolveAdd = done;
      });
    }
  });

  // Disabled click event is ignored.
  const firstBtn = document
    .querySelector('[data-botge-extension-root]')
    ?.shadowRoot?.querySelector('button');
  firstBtn?.dispatchEvent(new MouseEvent('click'));

  // Navigate to a different emote before first status resolves.
  Object.defineProperty(window, 'location', {
    value: new URL(`https://7tv.app/emotes/${otherId}`),
    configurable: true
  });
  window.dispatchEvent(new PopStateEvent('popstate'));
  await flush();
  resolveFirstStatus?.({ ok: false, kind: 'network', message: 'Stale error' });
  await flush();

  const secondBtn = document
    .querySelector('[data-botge-extension-root]')
    ?.shadowRoot?.querySelector('button');
  expect(secondBtn?.textContent).toBe('Add to Alpha');
  secondBtn?.click();

  // Navigate again before add resolves so stale add callback returns early.
  Object.defineProperty(window, 'location', {
    value: new URL(`https://7tv.app/emotes/${EMOTE_ID}`),
    configurable: true
  });
  window.dispatchEvent(new PopStateEvent('popstate'));
  await flush();
  resolveAdd?.({
    ok: true,
    type: 'addEmote',
    guildId: '1',
    result: { message: 'Late', added: true }
  });
  await flush();
  handle.dispose();
});

test('resets button on unexpected ok add response and refreshes on visibilitychange or invalidation', async () => {
  let statusCalls = 0;
  let triggerInvalidate: (() => void) | undefined;
  Object.defineProperty(window, 'location', {
    value: new URL(`https://7tv.app/emotes/${EMOTE_ID}`),
    configurable: true
  });
  const handle = mountSevenTvIntegration({
    doc: document,
    win: window,
    subscribeInvalidation: (onInvalidate: () => void): (() => void) => {
      triggerInvalidate = onInvalidate;
      return (): void => {
        triggerInvalidate = undefined;
      };
    },
    sendMessage: async (request: ExtensionRequest): Promise<ExtensionResponse> => {
      if (request.type === 'getContentStatus') {
        statusCalls += 1;
        return tick({
          ok: true,
          type: 'getContentStatus',
          status: {
            emoteId: EMOTE_ID,
            configured: true,
            signedIn: true,
            guildId: '1',
            guildName: 'Alpha',
            inCatalog: false,
            canManageEmotes: true,
            error: null
          }
        });
      }
      return tick({ ok: true, type: 'listGuilds', guilds: [] });
    }
  });
  await flush();
  expect(statusCalls).toBe(1);

  const button = document
    .querySelector('[data-botge-extension-root]')
    ?.shadowRoot?.querySelector('button');
  button?.click();
  await flush();
  expect(button?.disabled).toBe(false);
  expect(button?.textContent).toBe('Add to Alpha');
  expect(
    document.querySelector('[data-botge-extension-root]')?.shadowRoot?.querySelector('.status')
      ?.textContent
  ).toBe('Unexpected extension response.');

  triggerInvalidate?.();
  await flush();
  expect(statusCalls).toBe(2);

  Object.defineProperty(document, 'visibilityState', { value: 'visible', configurable: true });
  document.dispatchEvent(new Event('visibilitychange'));
  await flush();
  expect(statusCalls).toBe(3);

  handle.dispose();
  expect(triggerInvalidate).toBeUndefined();
});
