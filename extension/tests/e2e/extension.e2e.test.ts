import { createServer, type IncomingMessage, type ServerResponse } from 'node:http';
import { cp, mkdtemp, readFile, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';

import { type BrowserContext, chromium, type Route } from 'playwright-core';
import type { DeepReadonly } from 'ts-essentials';
import { afterAll, beforeAll, expect, test } from 'vitest';

const EXTENSION_DIST: string = resolve(import.meta.dirname, '../../dist');
const EMOTE_ID = '0123456789abcdef01234567' as const;
const TEST_TOKEN = 'e2e_bearer_token_123456' as const;

type RecordedRequest = Readonly<{ path: string; auth: string | undefined; body: string }>;

let serverUrl = '';
let userDataDir = '';
let testExtensionDir = '';
let context: BrowserContext;
let extensionId = '';
let closeServer: () => Promise<void>;
const recorded: RecordedRequest[] = [];
const addedIds = new Set<string>();

type FulfillableRoute = Readonly<Pick<Route, 'fulfill'>>;

async function readBody(req: DeepReadonly<IncomingMessage>): Promise<string> {
  const chunks: Buffer[] = [];
  for await (const chunk of req) {
    if (Buffer.isBuffer(chunk)) {
      chunks.push(chunk);
    }
  }
  return Buffer.concat(chunks).toString('utf8');
}

function sendJson(res: DeepReadonly<ServerResponse>, status: number, payload: unknown): void {
  res.writeHead(status, { 'Content-Type': 'application/json' });
  res.end(JSON.stringify(payload));
}

beforeAll(async () => {
  const server = createServer(
    (req: DeepReadonly<IncomingMessage>, res: DeepReadonly<ServerResponse>) => {
      void (async (): Promise<void> => {
        const path = req.url ?? '/';
        const body = await readBody(req);
        recorded.push({ path, auth: req.headers.authorization, body });
        if (path === '/app/v1/guilds') {
          sendJson(res, 200, {
            guilds: [{ id: '111111111111111111', name: 'Alpha', icon: null, administrator: true }]
          });
          return;
        }
        if (path === '/app/v1/catalog') {
          const emotes = Array.from(addedIds).map((id) => ({
            name: 'AddedEmote',
            source: '7TV',
            image: `/7tv-cdn/emote/${id}/2x.webp`,
            animated: false,
            overlaying: false,
            tags: ['e2e'],
            added: true,
            sevenTVId: id
          }));
          sendJson(res, 200, {
            message: 'Server emotes loaded.',
            emotes,
            canManageEmotes: true,
            canComposeDiscovery: false
          });
          return;
        }
        if (path === '/app/v1/emotes') {
          const parsed: unknown = JSON.parse(body);
          if (
            typeof parsed === 'object'
            && parsed !== null
            && 'emoteId' in parsed
            && typeof parsed.emoteId === 'string'
          ) {
            addedIds.add(parsed.emoteId);
          }
          sendJson(res, 201, { message: 'Added emote to Alpha.', added: true });
          return;
        }
        sendJson(res, 404, { message: 'Not found.' });
      })();
    }
  );

  await new Promise<void>((resolveListen) => {
    server.listen(0, '127.0.0.1', () => {
      resolveListen();
    });
  });
  const addr = server.address();
  if (addr === null || typeof addr === 'string') {
    throw new Error('Could not bind mock /app/v1 server.');
  }
  serverUrl = `http://127.0.0.1:${addr.port}`;
  closeServer = async (): Promise<void> => {
    await new Promise<void>((resolveClose) => {
      server.close(() => {
        resolveClose();
      });
    });
  };

  // Copy the built unpacked extension and simulate the user approving the
  // optional_host_permissions prompt for http://127.0.0.1/* (Playwright cannot click native Chrome dialogs).
  testExtensionDir = await mkdtemp(join(tmpdir(), 'botge-ext-unpacked-'));
  await cp(EXTENSION_DIST, testExtensionDir, { recursive: true });
  const manifestPath = join(testExtensionDir, 'manifest.json');
  const rawManifest: unknown = JSON.parse(await readFile(manifestPath, 'utf8'));
  if (typeof rawManifest !== 'object' || rawManifest === null) {
    throw new Error('Built manifest.json is malformed.');
  }
  const manifestObj = Object.fromEntries(Object.entries(rawManifest));
  const existingHosts =
    Array.isArray(manifestObj['host_permissions']) ?
      manifestObj['host_permissions'].filter((item): item is string => typeof item === 'string')
    : [];
  manifestObj['host_permissions'] = [...existingHosts, 'http://127.0.0.1/*'];
  await writeFile(manifestPath, `${JSON.stringify(manifestObj, null, 2)}\n`, 'utf8');

  userDataDir = await mkdtemp(join(tmpdir(), 'botge-ext-e2e-'));
  context = await chromium.launchPersistentContext(userDataDir, {
    channel: 'chromium',
    headless: true,
    args: [
      `--disable-extensions-except=${testExtensionDir}`,
      `--load-extension=${testExtensionDir}`
    ]
  });

  const [existingWorker] = context.serviceWorkers();
  const worker = existingWorker ?? (await context.waitForEvent('serviceworker'));
  const workerUrl = new URL(worker.url());
  extensionId = workerUrl.hostname;
  expect(extensionId.length).toBeGreaterThan(0);

  await context.route('https://7tv.app/**', async (route: FulfillableRoute) => {
    await route.fulfill({
      status: 200,
      contentType: 'text/html; charset=utf-8',
      body: '<!doctype html><html><head><title>Mock 7TV</title></head><body><main><h1>Mock 7TV Emote</h1></main></body></html>'
    });
  });
  await context.route('https://7tv.io/v4/gql', async (route: FulfillableRoute) => {
    await route.fulfill({
      status: 200,
      contentType: 'application/json',
      body: JSON.stringify({
        data: {
          emotes: {
            search: {
              pageCount: 1,
              items: [
                {
                  id: '01JABCDEFGHJKMNPQRSTVWXYZ0',
                  defaultName: 'catJAM',
                  flags: {
                    animated: true,
                    nsfw: false,
                    private: false,
                    publicListed: true,
                    defaultZeroWidth: false
                  },
                  images: [{ url: 'https://cdn.7tv.app/emote/01JABCDEFGHJKMNPQRSTVWXYZ0/2x.webp' }],
                  tags: ['dance']
                }
              ]
            }
          }
        }
      })
    });
  });
  await context.route('https://cdn.7tv.app/**', async (route: FulfillableRoute) => {
    await route.fulfill({ status: 200, contentType: 'image/png', body: Buffer.alloc(0) });
  });
});

afterAll(async () => {
  await context.close();
  await closeServer();
  if (userDataDir.length > 0) {
    await rm(userDataDir, { recursive: true, force: true });
  }
  if (testExtensionDir.length > 0) {
    await rm(testExtensionDir, { recursive: true, force: true });
  }
});

test('configures extension, loads popup, and adds an emote from 7tv.app via Shadow DOM', async () => {
  const optionsPage = await context.newPage();
  await optionsPage.goto(`chrome-extension://${extensionId}/options.html`);
  await optionsPage.waitForFunction((): boolean => {
    const el = document.getElementById('redirect-uri');
    return el instanceof HTMLInputElement && el.value.length > 0;
  });
  expect(await optionsPage.locator('#redirect-uri').inputValue()).toBe(
    `https://${extensionId}.chromiumapp.org/callback`
  );

  // Seed settings & manual token via extension storage so host permission prompt does not block headless UI.
  await optionsPage.evaluate(
    async (payload: Readonly<{ url: string; token: string }>) => {
      await chrome.storage.local.set({
        botge_settings: {
          serverUrl: payload.url,
          clientId: '123456789012345678',
          selectedGuildId: ''
        },
        botge_tokens: {
          accessToken: payload.token,
          refreshToken: null,
          expiresAt: Number.MAX_SAFE_INTEGER,
          scope: 'manual'
        }
      });
    },
    { url: serverUrl, token: TEST_TOKEN }
  );

  const popupPage = await context.newPage();
  await popupPage.goto(`chrome-extension://${extensionId}/popup.html`);
  await popupPage.locator('#workspace').waitFor({ state: 'visible' });
  await popupPage.waitForFunction((): boolean => {
    const el = document.getElementById('guild-select');
    return el instanceof HTMLSelectElement && el.value === '111111111111111111';
  });
  expect(await popupPage.locator('#guild-select').inputValue()).toBe('111111111111111111');
  expect(await popupPage.locator('#auth-panel').isVisible()).toBe(false);
  expect(await popupPage.locator('#discovery-controls').isVisible()).toBe(false);
  expect(await popupPage.locator('#pager').isVisible()).toBe(false);

  await popupPage.locator('#tab-discovery').click();
  await popupPage.locator('.emote-name', { hasText: 'catJAM' }).waitFor({ state: 'visible' });
  expect(await popupPage.locator('#discovery-controls').isVisible()).toBe(true);
  expect(await popupPage.locator('#pager').isVisible()).toBe(true);

  // Open mocked 7TV emote page and click Shadow-DOM button.
  const sevenTvPage = await context.newPage();
  await sevenTvPage.goto(`https://7tv.app/emotes/${EMOTE_ID}`);
  const addButton = sevenTvPage.locator('[data-botge-extension-root] button', {
    hasText: 'Add to Alpha'
  });
  await addButton.waitFor({ state: 'visible' });
  await addButton.click();

  await sevenTvPage
    .locator('[data-botge-extension-root] button', { hasText: 'In Alpha' })
    .waitFor({ state: 'visible' });

  const addRequest = recorded.find((entry) => entry.path === '/app/v1/emotes');
  expect(addRequest?.auth).toBe(`Bearer ${TEST_TOKEN}`);
  expect(JSON.parse(addRequest?.body ?? '{}')).toEqual({
    guildId: '111111111111111111',
    emoteId: EMOTE_ID
  });
});
