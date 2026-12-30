import { expect, test } from 'vitest';

import {
  BackgroundController,
  isApiErrorKind,
  parseExtensionRequest
} from '../src/background/controller.ts';
import type { BackgroundPorts } from '../src/background/ports.ts';
import type { ExtensionSettings, OAuthTokens, SharedGuild } from '../src/shared/types.ts';

const VALID_EMOTE_ID = '0123456789abcdef01234567' as const;
const CLIENT_ID = '123456789012345678' as const;
const REDIRECT_URI = 'https://testext.chromiumapp.org/callback' as const;

async function tick<T>(value: T): Promise<T> {
  await Promise.resolve();
  return value;
}

type FakeHarness = Readonly<{
  controller: BackgroundController;
  getSettings: () => ExtensionSettings;
  getTokens: () => OAuthTokens | null;
  getCachedGuilds: () => readonly SharedGuild[];
  setNow: (seconds: number) => void;
  setStoredTokens: (tokens: OAuthTokens | null) => void;
  setCachedGuilds: (guilds: readonly SharedGuild[]) => void;
}>;

function createHarness(
  fetchImpl: BackgroundPorts['fetchFn'],
  initialSettings?: ExtensionSettings,
  options?: Readonly<{
    hasHostPermission?: (originPattern: string) => Promise<boolean>;
    launchAuthFlow?: (authUrl: string) => Promise<string>;
  }>
): FakeHarness {
  let settings: ExtensionSettings = initialSettings ?? {
    serverUrl: '',
    clientId: '',
    selectedGuildId: ''
  };
  let tokens: OAuthTokens | null = null;
  let cachedGuilds: readonly SharedGuild[] = [];
  let now = 1_000;

  const ports: BackgroundPorts = {
    storage: {
      loadSettings: async (): Promise<ExtensionSettings> => tick(settings),
      saveSettings: async (next: ExtensionSettings): Promise<void> => {
        settings = next;
        await Promise.resolve();
      },
      loadTokens: async (): Promise<OAuthTokens | null> => tick(tokens),
      saveTokens: async (next: OAuthTokens): Promise<void> => {
        tokens = next;
        await Promise.resolve();
      },
      clearTokens: async (): Promise<void> => {
        tokens = null;
        await Promise.resolve();
      },
      loadCachedGuilds: async (): Promise<readonly SharedGuild[]> => tick(cachedGuilds),
      saveCachedGuilds: async (guilds: readonly SharedGuild[]): Promise<void> => {
        cachedGuilds = guilds;
        await Promise.resolve();
      }
    },
    identity: {
      getRedirectUri: (): string => REDIRECT_URI,
      launchAuthFlow:
        options?.launchAuthFlow
        ?? (async (authUrl: string): Promise<string> => {
          const state = new URL(authUrl).searchParams.get('state') ?? '';
          return tick(`${REDIRECT_URI}?code=code-123&state=${state}`);
        })
    },
    fetchFn: fetchImpl,
    clock: { nowSeconds: (): number => now },
    cryptoApi: globalThis.crypto,
    ...(options?.hasHostPermission === undefined ?
      {}
    : { hasHostPermission: options.hasHostPermission })
  };

  return {
    controller: new BackgroundController(ports),
    getSettings: (): ExtensionSettings => settings,
    getTokens: (): OAuthTokens | null => tokens,
    getCachedGuilds: (): readonly SharedGuild[] => cachedGuilds,
    setNow: (seconds: number): void => {
      now = seconds;
    },
    setStoredTokens: (next: OAuthTokens | null): void => {
      tokens = next;
    },
    setCachedGuilds: (guilds: readonly SharedGuild[]): void => {
      cachedGuilds = guilds;
    }
  };
}

function defaultApiFetch(url: string): Response {
  if (url.includes('/oauth2/token/revoke')) {
    return new Response('', { status: 200 });
  }
  if (url.includes('/oauth2/token')) {
    return new Response(
      JSON.stringify({
        access_token: 'oauth-access',
        refresh_token: 'oauth-refresh',
        expires_in: 3600,
        scope: 'identify'
      }),
      { status: 200 }
    );
  }
  if (url.endsWith('/app/v1/guilds')) {
    return new Response(
      JSON.stringify({
        guilds: [
          { id: '111111111111111111', name: 'Alpha', icon: null, administrator: true },
          { id: '222222222222222222', name: 'Beta', icon: null, administrator: false }
        ]
      }),
      { status: 200 }
    );
  }
  if (url.endsWith('/app/v1/catalog')) {
    return new Response(
      JSON.stringify({
        message: 'ok',
        canManageEmotes: true,
        canComposeDiscovery: false,
        emotes: [
          {
            name: 'Existing',
            source: '7TV',
            image: '/7tv-cdn/emote/01JABCDEFGHJKMNPQRSTVWXYZ0/2x.webp',
            animated: false,
            overlaying: false,
            tags: [],
            added: true,
            sevenTVId: '01JABCDEFGHJKMNPQRSTVWXYZ0'
          }
        ]
      }),
      { status: 200 }
    );
  }
  if (url.endsWith('/app/v1/emotes')) {
    return new Response(JSON.stringify({ message: 'Added emote.', added: true }), { status: 201 });
  }
  if (url.endsWith('/app/v1/emotes/remove')) {
    return new Response(JSON.stringify({ message: 'Removed emote.', removed: true }), {
      status: 200
    });
  }
  return new Response(
    JSON.stringify({ data: { emotes: { search: { pageCount: 1, items: [] } } } }),
    { status: 200 }
  );
}

test('runs full PKCE sign-in, guild selection, catalog cache, add/remove, and sign-out', async () => {
  const harness = createHarness(async (url) => tick(defaultApiFetch(url)));

  const saved = await harness.controller.handleMessage({
    type: 'saveSettings',
    serverUrl: 'https://botge.example.com/',
    clientId: CLIENT_ID
  });
  expect(saved.ok && saved.type === 'saveSettings' && saved.state.settings.serverUrl).toBe(
    'https://botge.example.com'
  );

  const signedIn = await harness.controller.handleMessage({ type: 'signIn' });
  expect(signedIn.ok && signedIn.type === 'signIn').toBe(true);
  if (signedIn.ok && signedIn.type === 'signIn') {
    expect(signedIn.state.authMode).toBe('oauth');
    expect(signedIn.state.guilds).toHaveLength(2);
    expect(JSON.stringify(signedIn)).not.toContain('oauth-access');
    expect(JSON.stringify(signedIn)).not.toContain('oauth-refresh');
  }

  const contentBefore = await harness.controller.handleMessage({
    type: 'getContentStatus',
    emoteId: VALID_EMOTE_ID
  });
  expect(contentBefore.ok && contentBefore.type === 'getContentStatus').toBe(true);
  if (contentBefore.ok && contentBefore.type === 'getContentStatus') {
    expect(contentBefore.status.inCatalog).toBe(false);
    expect(contentBefore.status.canManageEmotes).toBe(true);
    expect(contentBefore.status.guildName).toBe('Alpha');
    expect(JSON.stringify(contentBefore)).not.toContain('oauth-access');
  }

  const existingStatus = await harness.controller.handleMessage({
    type: 'getContentStatus',
    emoteId: '01JABCDEFGHJKMNPQRSTVWXYZ0'
  });
  expect(
    existingStatus.ok
      && existingStatus.type === 'getContentStatus'
      && existingStatus.status.inCatalog
  ).toBe(true);

  const added = await harness.controller.handleMessage({
    type: 'addEmote',
    emoteId: VALID_EMOTE_ID,
    guildId: '111111111111111111'
  });
  expect(added.ok && added.type === 'addEmote' && added.result.added).toBe(true);

  const contentAfterAdd = await harness.controller.handleMessage({
    type: 'getContentStatus',
    emoteId: VALID_EMOTE_ID
  });
  expect(
    contentAfterAdd.ok
      && contentAfterAdd.type === 'getContentStatus'
      && contentAfterAdd.status.inCatalog
  ).toBe(true);

  const removed = await harness.controller.handleMessage({
    type: 'removeEmote',
    emoteId: VALID_EMOTE_ID,
    guildId: '111111111111111111'
  });
  expect(removed.ok && removed.type === 'removeEmote' && removed.result.removed).toBe(true);

  const selected = await harness.controller.handleMessage({
    type: 'selectGuild',
    guildId: '222222222222222222'
  });
  expect(selected.ok && selected.type === 'selectGuild' && selected.state.selectedGuild?.name).toBe(
    'Beta'
  );

  const catalog = await harness.controller.handleMessage({ type: 'readCatalog' });
  expect(catalog.ok && catalog.type === 'readCatalog').toBe(true);

  const explicitCatalog = await harness.controller.handleMessage({
    type: 'readCatalog',
    guildId: '111111111111111111'
  });
  expect(explicitCatalog.ok && explicitCatalog.type === 'readCatalog').toBe(true);

  const discovery = await harness.controller.handleMessage({
    type: 'searchSevenTv',
    mode: 'trending',
    page: 1,
    filter: { query: '', tagsInput: '', motion: 'any', overlay: 'any' }
  });
  expect(discovery.ok && discovery.type === 'searchSevenTv').toBe(true);

  const guilds = await harness.controller.handleMessage({ type: 'listGuilds' });
  expect(guilds.ok && guilds.type === 'listGuilds' && guilds.guilds.length).toBe(2);

  // Switching serverUrl clears cached guilds and selectedGuildId.
  const switched = await harness.controller.handleMessage({
    type: 'saveSettings',
    serverUrl: 'https://other.example.com',
    clientId: CLIENT_ID
  });
  expect(switched.ok && switched.type === 'saveSettings' && switched.state.guilds.length).toBe(0);

  // Same serverUrl preserves selectedGuildId.
  const savedSame = await harness.controller.handleMessage({
    type: 'saveSettings',
    serverUrl: 'https://other.example.com',
    clientId: CLIENT_ID
  });
  expect(savedSame.ok).toBe(true);

  const signedOut = await harness.controller.handleMessage({ type: 'signOut' });
  expect(signedOut.ok && signedOut.type === 'signOut' && signedOut.state.authMode).toBe(
    'signed_out'
  );
  expect(harness.getTokens()).toBeNull();
});

test('refreshes expiring tokens proactively, coalesces refreshes, and clears on failure', async () => {
  let tokenRefreshes = 0;
  let catalogAttempts = 0;
  let failRefresh = false;

  const harness = createHarness(
    async (url) => {
      if (url.includes('/oauth2/token')) {
        tokenRefreshes += 1;
        if (failRefresh) {
          return tick(new Response('bad', { status: 400 }));
        }
        return new Promise<Response>((done) => {
          setTimeout(() => {
            done(
              new Response(
                JSON.stringify({
                  access_token: `renewed-${tokenRefreshes}`,
                  refresh_token: 'ref-next',
                  expires_in: 3600,
                  scope: 'identify'
                }),
                { status: 200 }
              )
            );
          }, 5);
        });
      }
      if (url.endsWith('/app/v1/catalog')) {
        catalogAttempts += 1;
        if (catalogAttempts === 3) {
          return tick(
            new Response(JSON.stringify({ message: 'Expired', code: 'oauth_expired' }), {
              status: 401
            })
          );
        }
        return tick(
          new Response(
            JSON.stringify({
              message: 'ok',
              emotes: [],
              canManageEmotes: true,
              canComposeDiscovery: false
            }),
            { status: 200 }
          )
        );
      }
      return tick(defaultApiFetch(url));
    },
    { serverUrl: 'https://botge.example.com', clientId: CLIENT_ID, selectedGuildId: '111' }
  );

  harness.setStoredTokens({
    accessToken: 'old-access',
    refreshToken: 'ref-1',
    expiresAt: 1010,
    scope: 'identify'
  });
  const [first, concurrent] = await Promise.all([
    harness.controller.handleMessage({ type: 'readCatalog' }),
    harness.controller.handleMessage({ type: 'readCatalog' })
  ]);
  expect(first.ok).toBe(true);
  expect(concurrent.ok).toBe(true);
  expect(tokenRefreshes).toBe(1);

  const second = await harness.controller.handleMessage({ type: 'readCatalog' });
  expect(second.ok).toBe(true);
  expect(tokenRefreshes).toBe(2);
  expect(harness.getTokens()?.accessToken).toBe('renewed-2');

  failRefresh = true;
  harness.setNow(10_000);
  const expired = await harness.controller.handleMessage({ type: 'readCatalog' });
  expect(expired.ok).toBe(false);
  expect(harness.getTokens()).toBeNull();

  await harness.controller.handleMessage({ type: 'setManualToken', token: 'manual_ok' });
  const manualUnauthorized = createHarness(
    async () =>
      tick(
        new Response(JSON.stringify({ message: 'Expired', code: 'oauth_expired' }), { status: 401 })
      ),
    { serverUrl: 'https://botge.example.com', clientId: CLIENT_ID, selectedGuildId: '111' }
  );
  manualUnauthorized.setStoredTokens({
    accessToken: 'manual_tok',
    refreshToken: null,
    expiresAt: Number.MAX_SAFE_INTEGER,
    scope: 'manual'
  });
  const res = await manualUnauthorized.controller.handleMessage({ type: 'readCatalog' });
  expect(res.ok).toBe(false);
  expect(manualUnauthorized.getTokens()).toBeNull();

  const noRefresh = createHarness(async () => tick(defaultApiFetch('/app/v1/catalog')), {
    serverUrl: 'https://botge.example.com',
    clientId: '',
    selectedGuildId: '111'
  });
  noRefresh.setStoredTokens({
    accessToken: 'exp',
    refreshToken: null,
    expiresAt: 1000,
    scope: 'identify'
  });
  const missingRefRes = await noRefresh.controller.handleMessage({ type: 'readCatalog' });
  expect(missingRefRes.ok).toBe(false);
  expect(noRefresh.getTokens()).toBeNull();
});

test('handles error branches in getContentStatus, signOut, and requireGuildId', async () => {
  const revokeFail = createHarness(
    async (url) => {
      if (url.includes('/oauth2/token/revoke')) {
        await Promise.resolve();
        throw new Error('network down');
      }
      return tick(defaultApiFetch(url));
    },
    { serverUrl: 'https://botge.example.com', clientId: CLIENT_ID, selectedGuildId: '' }
  );
  revokeFail.setStoredTokens({
    accessToken: 'tok',
    refreshToken: 'ref',
    expiresAt: 9_999,
    scope: 'identify'
  });
  const signedOut = await revokeFail.controller.handleMessage({ type: 'signOut' });
  expect(signedOut.ok).toBe(true);
  expect(revokeFail.getTokens()).toBeNull();

  const guildFail = createHarness(
    async () => tick(new Response(JSON.stringify({ message: 'Down' }), { status: 502 })),
    { serverUrl: 'https://botge.example.com', clientId: CLIENT_ID, selectedGuildId: '' }
  );
  guildFail.setStoredTokens({
    accessToken: 'tok',
    refreshToken: null,
    expiresAt: Number.MAX_SAFE_INTEGER,
    scope: 'manual'
  });
  const guildErrStatus = await guildFail.controller.handleMessage({
    type: 'getContentStatus',
    emoteId: VALID_EMOTE_ID
  });
  expect(
    guildErrStatus.ok && guildErrStatus.type === 'getContentStatus' && guildErrStatus.status.error
  ).toBe('Down');

  const emptyGuilds = createHarness(
    async () => tick(new Response(JSON.stringify({ guilds: [] }), { status: 200 })),
    { serverUrl: 'https://botge.example.com', clientId: CLIENT_ID, selectedGuildId: '' }
  );
  emptyGuilds.setStoredTokens({
    accessToken: 'tok',
    refreshToken: null,
    expiresAt: Number.MAX_SAFE_INTEGER,
    scope: 'manual'
  });
  const emptyStatus = await emptyGuilds.controller.handleMessage({
    type: 'getContentStatus',
    emoteId: VALID_EMOTE_ID
  });
  expect(
    emptyStatus.ok && emptyStatus.type === 'getContentStatus' && emptyStatus.status.error
  ).toBe('No shared Botge server found.');
  expect((await emptyGuilds.controller.handleMessage({ type: 'readCatalog' })).ok).toBe(false);

  const catalogFail = createHarness(
    async (url) =>
      url.endsWith('/app/v1/catalog') ?
        tick(new Response(JSON.stringify({ message: 'Forbidden' }), { status: 403 }))
      : tick(defaultApiFetch(url)),
    { serverUrl: 'https://botge.example.com', clientId: CLIENT_ID, selectedGuildId: '' }
  );
  catalogFail.setStoredTokens({
    accessToken: 'tok',
    refreshToken: null,
    expiresAt: Number.MAX_SAFE_INTEGER,
    scope: 'manual'
  });
  const catErrStatus = await catalogFail.controller.handleMessage({
    type: 'getContentStatus',
    emoteId: VALID_EMOTE_ID
  });
  expect(
    catErrStatus.ok && catErrStatus.type === 'getContentStatus' && catErrStatus.status.error
  ).toBe('Forbidden');
});

test('handles manual tokens, validation failures, and parseExtensionRequest', async () => {
  const harness = createHarness(async (url) => tick(defaultApiFetch(url)));
  expect((await harness.controller.handleMessage({ type: 'signIn' })).ok).toBe(false);
  expect((await harness.controller.handleMessage({ type: 'getState' })).ok).toBe(true);
  expect((await harness.controller.handleMessage({ type: 'readCatalog' })).ok).toBe(false);
  expect(
    (
      await harness.controller.handleMessage({
        type: 'saveSettings',
        serverUrl: 'https://b.test',
        clientId: '123'
      })
    ).ok
  ).toBe(false);

  await harness.controller.handleMessage({
    type: 'saveSettings',
    serverUrl: 'https://b.test',
    clientId: ''
  });
  expect((await harness.controller.handleMessage({ type: 'signIn' })).ok).toBe(false);
  expect(
    (await harness.controller.handleMessage({ type: 'setManualToken', token: 'bad token' })).ok
  ).toBe(false);
  expect((await harness.controller.handleMessage({ type: 'selectGuild', guildId: '  ' })).ok).toBe(
    false
  );
  expect((await harness.controller.handleMessage({ type: 'addEmote', emoteId: 'bad' })).ok).toBe(
    false
  );
  expect((await harness.controller.handleMessage({ type: 'removeEmote', emoteId: 'bad' })).ok).toBe(
    false
  );

  const manual = await harness.controller.handleMessage({
    type: 'setManualToken',
    token: 'manual_tok_123'
  });
  expect(manual.ok && manual.type === 'setManualToken' && manual.state.authMode).toBe(
    'manual_token'
  );

  const badStatus = await harness.controller.handleMessage({
    type: 'getContentStatus',
    emoteId: 'bad'
  });
  expect(badStatus.ok && badStatus.type === 'getContentStatus' && badStatus.status.error).toBe(
    'Unrecognized 7TV emote ID.'
  );

  const unsigned = createHarness(async (url) => tick(defaultApiFetch(url)));
  const unsignedStatus = await unsigned.controller.handleMessage({
    type: 'getContentStatus',
    emoteId: VALID_EMOTE_ID
  });
  expect(
    unsignedStatus.ok
      && unsignedStatus.type === 'getContentStatus'
      && !unsignedStatus.status.configured
  ).toBe(true);

  expect(parseExtensionRequest(null)).toBeNull();
  expect(parseExtensionRequest({ type: 'unknown' })).toBeNull();
  expect(parseExtensionRequest({ type: 'getState' })).toEqual({ type: 'getState' });
  expect(parseExtensionRequest({ type: 'saveSettings', serverUrl: 'a', clientId: 'b' })).toEqual({
    type: 'saveSettings',
    serverUrl: 'a',
    clientId: 'b'
  });
  expect(parseExtensionRequest({ type: 'saveSettings', serverUrl: 1 })).toBeNull();
  expect(parseExtensionRequest({ type: 'setManualToken', token: 'abc' })).toEqual({
    type: 'setManualToken',
    token: 'abc'
  });
  expect(parseExtensionRequest({ type: 'setManualToken', token: 1 })).toBeNull();
  expect(parseExtensionRequest({ type: 'selectGuild', guildId: '1' })).toEqual({
    type: 'selectGuild',
    guildId: '1'
  });
  expect(parseExtensionRequest({ type: 'selectGuild', guildId: 1 })).toBeNull();
  expect(parseExtensionRequest({ type: 'readCatalog', guildId: '1' })).toEqual({
    type: 'readCatalog',
    guildId: '1'
  });
  expect(parseExtensionRequest({ type: 'readCatalog' })).toEqual({ type: 'readCatalog' });
  expect(parseExtensionRequest({ type: 'readCatalog', guildId: 2 })).toBeNull();
  expect(parseExtensionRequest({ type: 'addEmote', emoteId: 'x' })).toEqual({
    type: 'addEmote',
    emoteId: 'x'
  });
  expect(parseExtensionRequest({ type: 'removeEmote', emoteId: 'x', guildId: '1' })).toEqual({
    type: 'removeEmote',
    emoteId: 'x',
    guildId: '1'
  });
  expect(parseExtensionRequest({ type: 'addEmote', emoteId: 5 })).toBeNull();
  expect(parseExtensionRequest({ type: 'getContentStatus', emoteId: 'x' })).toEqual({
    type: 'getContentStatus',
    emoteId: 'x'
  });
  expect(parseExtensionRequest({ type: 'getContentStatus', emoteId: 5 })).toBeNull();
  expect(
    parseExtensionRequest({
      type: 'searchSevenTv',
      mode: 'top',
      page: 1,
      filter: { query: 'a', tagsInput: 'b', motion: 'static', overlay: 'overlaying' }
    })
  ).toMatchObject({ type: 'searchSevenTv', mode: 'top', page: 1 });
  expect(
    parseExtensionRequest({
      type: 'searchSevenTv',
      mode: 'trending',
      page: 1,
      filter: { query: 'a', tagsInput: 'b', motion: 'animated', overlay: 'regular' }
    })
  ).toMatchObject({ type: 'searchSevenTv', mode: 'trending', page: 1 });
  expect(
    parseExtensionRequest({ type: 'searchSevenTv', mode: 'bad', page: 0, filter: null })
  ).toBeNull();
  expect(
    parseExtensionRequest({
      type: 'searchSevenTv',
      mode: 'top',
      page: 1,
      filter: { query: 'a', tagsInput: 'b', motion: 'bad', overlay: 'any' }
    })
  ).toBeNull();
  expect(isApiErrorKind('oauth_expired')).toBe(true);
  expect(isApiErrorKind('nope')).toBe(false);
});

test('prevents zombie re-login on sign-out during refresh, hydrates guilds, coalesces signIn, expires cache, checks permissions, and isolates lastError', async () => {
  // 1. Sign-out while refresh is in flight must not restore tokens.
  let releaseRefresh: (() => void) | undefined;
  let notifyRefreshStarted: (() => void) | undefined;
  const refreshStarted = new Promise<void>((done) => {
    notifyRefreshStarted = done;
  });
  const refreshGate = new Promise<void>((done) => {
    releaseRefresh = done;
  });
  const raceHarness = createHarness(
    async (url) => {
      if (url.includes('/oauth2/token') && !url.includes('/revoke')) {
        notifyRefreshStarted?.();
        await refreshGate;
        return new Response(
          JSON.stringify({ access_token: 'zombie', refresh_token: 'zref', expires_in: 3600 }),
          { status: 200 }
        );
      }
      return tick(defaultApiFetch(url));
    },
    { serverUrl: 'https://botge.example.com', clientId: CLIENT_ID, selectedGuildId: '111' }
  );
  raceHarness.setStoredTokens({
    accessToken: 'old',
    refreshToken: 'ref',
    expiresAt: 1005,
    scope: 'identify'
  });
  const pendingCatalog = raceHarness.controller.handleMessage({ type: 'readCatalog' });
  await refreshStarted;
  await raceHarness.controller.handleMessage({ type: 'signOut' });
  releaseRefresh?.();
  const raceResult = await pendingCatalog;
  expect(raceResult.ok).toBe(false);
  expect(raceHarness.getTokens()).toBeNull();

  // 2. Guild cache hydrates after simulated MV3 service-worker restart.
  const restartHarness = createHarness(async (url) => tick(defaultApiFetch(url)), {
    serverUrl: 'https://botge.example.com',
    clientId: CLIENT_ID,
    selectedGuildId: '111111111111111111'
  });
  restartHarness.setStoredTokens({
    accessToken: 'tok',
    refreshToken: null,
    expiresAt: Number.MAX_SAFE_INTEGER,
    scope: 'manual'
  });
  restartHarness.setCachedGuilds([
    { id: '111111111111111111', name: 'Persisted', icon: null, administrator: true }
  ]);
  const selectedAfterRestart = await restartHarness.controller.handleMessage({
    type: 'selectGuild',
    guildId: '111111111111111111'
  });
  expect(
    selectedAfterRestart.ok
      && selectedAfterRestart.type === 'selectGuild'
      && selectedAfterRestart.state.selectedGuild?.name
  ).toBe('Persisted');

  // 3. Single-flight signIn prevents duplicate OAuth popups.
  let authLaunches = 0;
  let resolveAuth: ((url: string) => void) | undefined;
  let notifyAuthStarted: (() => void) | undefined;
  const authStarted = new Promise<void>((done) => {
    notifyAuthStarted = done;
  });
  const signInHarness = createHarness(
    async (url) => tick(defaultApiFetch(url)),
    { serverUrl: 'https://botge.example.com', clientId: CLIENT_ID, selectedGuildId: '' },
    {
      launchAuthFlow: async (): Promise<string> => {
        authLaunches += 1;
        await Promise.resolve();
        return new Promise<string>((done) => {
          resolveAuth = done;
          notifyAuthStarted?.();
        });
      }
    }
  );
  const firstSignIn = signInHarness.controller.handleMessage({ type: 'signIn' });
  const secondSignIn = signInHarness.controller.handleMessage({ type: 'signIn' });
  await authStarted;
  expect(authLaunches).toBe(1);
  resolveAuth?.(`${REDIRECT_URI}?error=access_denied`);
  const [r1, r2] = await Promise.all([firstSignIn, secondSignIn]);
  expect(r1.ok).toBe(false);
  expect(r2.ok).toBe(false);

  // 4. Catalog cache TTL expires after 60 seconds.
  let catalogCalls = 0;
  const ttlHarness = createHarness(
    async (url) => {
      if (url.endsWith('/app/v1/catalog')) {
        catalogCalls += 1;
      }
      return tick(defaultApiFetch(url));
    },
    {
      serverUrl: 'https://botge.example.com',
      clientId: CLIENT_ID,
      selectedGuildId: '111111111111111111'
    }
  );
  ttlHarness.setStoredTokens({
    accessToken: 'tok',
    refreshToken: null,
    expiresAt: Number.MAX_SAFE_INTEGER,
    scope: 'manual'
  });
  await ttlHarness.controller.handleMessage({ type: 'getContentStatus', emoteId: VALID_EMOTE_ID });
  expect(catalogCalls).toBe(1);
  await ttlHarness.controller.handleMessage({ type: 'getContentStatus', emoteId: VALID_EMOTE_ID });
  expect(catalogCalls).toBe(1);
  ttlHarness.setNow(1_061);
  await ttlHarness.controller.handleMessage({ type: 'getContentStatus', emoteId: VALID_EMOTE_ID });
  expect(catalogCalls).toBe(2);

  // 5. Revoked host permission returns clear forbidden error; transient 409 does not pollute lastError.
  const permHarness = createHarness(
    async (url) => tick(defaultApiFetch(url)),
    {
      serverUrl: 'https://botge.example.com',
      clientId: CLIENT_ID,
      selectedGuildId: '111111111111111111'
    },
    { hasHostPermission: async (): Promise<boolean> => tick(false) }
  );
  permHarness.setStoredTokens({
    accessToken: 'tok',
    refreshToken: null,
    expiresAt: Number.MAX_SAFE_INTEGER,
    scope: 'manual'
  });
  const permRes = await permHarness.controller.handleMessage({ type: 'readCatalog' });
  expect(permRes.ok).toBe(false);
  if (!permRes.ok) {
    expect(permRes.kind).toBe('forbidden');
    expect(permRes.message).toContain('Host permission');
  }

  const conflictHarness = createHarness(
    async (url) =>
      url.endsWith('/app/v1/emotes') ?
        tick(new Response(JSON.stringify({ message: 'Duplicate' }), { status: 409 }))
      : tick(defaultApiFetch(url)),
    {
      serverUrl: 'https://botge.example.com',
      clientId: CLIENT_ID,
      selectedGuildId: '111111111111111111'
    }
  );
  conflictHarness.setStoredTokens({
    accessToken: 'tok',
    refreshToken: null,
    expiresAt: Number.MAX_SAFE_INTEGER,
    scope: 'manual'
  });
  const conflictRes = await conflictHarness.controller.handleMessage({
    type: 'addEmote',
    emoteId: VALID_EMOTE_ID
  });
  expect(conflictRes.ok).toBe(false);
  const stateAfterConflict = await conflictHarness.controller.handleMessage({ type: 'getState' });
  expect(
    stateAfterConflict.ok
      && stateAfterConflict.type === 'getState'
      && stateAfterConflict.state.lastError
  ).toBeNull();
});
