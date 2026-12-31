import { expect, test } from 'vitest';

import { BotgeApiClient, BotgeApiError, SevenTvApiClient } from '../src/shared/api.ts';

const EMPTY_FILTER = { query: '', tagsInput: '', motion: 'any', overlay: 'any' } as const;

type TestResponseInit = Readonly<{ status?: number; headers?: Readonly<Record<string, string>> }>;

async function respond(body: string | null, init: TestResponseInit): Promise<Response> {
  await Promise.resolve();
  return new Response(body, init);
}

test('BotgeApiClient sends bearer requests and parses valid responses', async () => {
  const seen: { url: string; auth: string | null; body: string | undefined }[] = [];
  const client = new BotgeApiClient('https://botge.example.com/', async (url, init) => {
    const headers = new Headers(
      init?.headers === undefined ? undefined : Object.entries(init.headers)
    );
    seen.push({
      url,
      auth: headers.get('Authorization'),
      body: typeof init?.body === 'string' ? init.body : undefined
    });
    if (url.endsWith('/guilds')) {
      return respond(
        JSON.stringify({ guilds: [{ id: '1', name: 'Alpha', icon: null, administrator: true }] }),
        { status: 200 }
      );
    }
    if (url.endsWith('/catalog')) {
      return respond(
        JSON.stringify({
          message: 'ok',
          emotes: [],
          canManageEmotes: true,
          canComposeDiscovery: false
        }),
        { status: 200 }
      );
    }
    if (url.endsWith('/emotes')) {
      return respond(JSON.stringify({ message: 'Added!', added: true }), { status: 201 });
    }
    return respond(JSON.stringify({ message: 'Removed.', removed: true }), { status: 200 });
  });

  expect((await client.listGuilds('tok')).guilds).toHaveLength(1);
  expect((await client.readCatalog('tok', '1')).canManageEmotes).toBe(true);
  expect((await client.addEmote('tok', '1', '0123456789abcdef01234567')).added).toBe(true);
  expect((await client.removeEmote('tok', '1', '0123456789abcdef01234567')).removed).toBe(true);
  expect(
    seen.every(
      (call: Readonly<{ url: string; auth: string | null; body: string | undefined }>) =>
        call.auth === 'Bearer tok'
    )
  ).toBe(true);
  expect(seen[0]?.url).toBe('https://botge.example.com/app/v1/guilds');
});

test('BotgeApiClient maps every HTTP and transport failure to BotgeApiError', async () => {
  const cases = [
    { status: 400, body: { message: 'Bad' }, kind: 'invalid_input' },
    { status: 401, body: { message: 'Expired', code: 'oauth_expired' }, kind: 'oauth_expired' },
    { status: 403, body: { message: 'Denied' }, kind: 'forbidden' },
    { status: 404, body: { message: 'Missing' }, kind: 'not_found' },
    { status: 409, body: { message: 'Conflict' }, kind: 'conflict' },
    { status: 429, body: { message: 'Slow down' }, kind: 'rate_limited' },
    { status: 502, body: { message: 'Down' }, kind: 'unavailable' },
    { status: 418, body: { message: 'Teapot' }, kind: 'malformed' }
  ] as const;

  for (const item of cases) {
    const client = new BotgeApiClient('https://botge.example.com', async () =>
      respond(JSON.stringify(item.body), { status: item.status })
    );
    await expect(client.listGuilds('tok')).rejects.toMatchObject({ kind: item.kind });
  }

  const networkClient = new BotgeApiClient('https://botge.example.com', async () => {
    await Promise.resolve();
    throw new TypeError('offline');
  });
  await expect(networkClient.listGuilds('tok')).rejects.toMatchObject({ kind: 'network' });

  const badErrorJson = new BotgeApiClient('https://botge.example.com', async () =>
    respond('not-json', { status: 500 })
  );
  await expect(badErrorJson.listGuilds('tok')).rejects.toMatchObject({
    kind: 'unavailable',
    message: 'Botge returned HTTP 500.'
  });

  const badOkJson = new BotgeApiClient('https://botge.example.com', async () =>
    respond('not-json', { status: 200 })
  );
  await expect(badOkJson.listGuilds('tok')).rejects.toMatchObject({ kind: 'malformed' });

  const emptyOk = new BotgeApiClient('https://botge.example.com', async () =>
    respond('', { status: 200 })
  );
  await expect(emptyOk.listGuilds('tok')).rejects.toMatchObject({ kind: 'malformed' });

  expect(new BotgeApiError('network', 'boom').name).toBe('BotgeApiError');
});

test('SevenTvApiClient parses valid pages and maps failures', async () => {
  const okClient = new SevenTvApiClient('https://7tv.io/v4/gql', async () =>
    respond(JSON.stringify({ data: { emotes: { search: { pageCount: 1, items: [] } } } }), {
      status: 200
    })
  );
  expect(await okClient.fetchDiscoveryPage('trending', 1, EMPTY_FILTER)).toEqual({
    pageCount: 1,
    emotes: []
  });

  const netClient = new SevenTvApiClient('https://7tv.io/v4/gql', async () => {
    await Promise.resolve();
    throw new Error('offline');
  });
  await expect(netClient.fetchDiscoveryPage('trending', 1, EMPTY_FILTER)).rejects.toMatchObject({
    kind: 'network'
  });

  const downClient = new SevenTvApiClient('https://7tv.io/v4/gql', async () =>
    respond('down', { status: 503 })
  );
  await expect(downClient.fetchDiscoveryPage('trending', 1, EMPTY_FILTER)).rejects.toMatchObject({
    kind: 'unavailable'
  });

  const badJsonClient = new SevenTvApiClient('https://7tv.io/v4/gql', async () =>
    respond('{bad', { status: 200 })
  );
  await expect(badJsonClient.fetchDiscoveryPage('trending', 1, EMPTY_FILTER)).rejects.toMatchObject(
    { kind: 'malformed' }
  );

  const gqlErrClient = new SevenTvApiClient('https://7tv.io/v4/gql', async () =>
    respond(JSON.stringify({ errors: [{ message: 'fail' }] }), { status: 200 })
  );
  await expect(gqlErrClient.fetchDiscoveryPage('trending', 1, EMPTY_FILTER)).rejects.toMatchObject({
    kind: 'malformed'
  });
});

test('clients reject oversized Content-Length and streaming bodies over 4 MiB', async () => {
  const oversizedHeader = new BotgeApiClient('https://botge.example.com', async () =>
    respond('{}', { status: 200, headers: { 'Content-Length': String(5 * 1024 * 1024) } })
  );
  await expect(oversizedHeader.listGuilds('tok')).rejects.toMatchObject({
    kind: 'malformed',
    message: 'Server response exceeded maximum allowed size.'
  });

  const bigChunk = new Uint8Array(4 * 1024 * 1024 + 16);
  const oversizedStream = new SevenTvApiClient('https://7tv.io/v4/gql', async () => {
    await Promise.resolve();
    return new Response(bigChunk, { status: 200 });
  });
  await expect(
    oversizedStream.fetchDiscoveryPage('trending', 1, EMPTY_FILTER)
  ).rejects.toMatchObject({
    kind: 'malformed',
    message: 'Server response exceeded maximum allowed size.'
  });

  // Null-body response falls back cleanly to text().
  const nullBodyClient = new BotgeApiClient('https://botge.example.com', async () =>
    respond(null, { status: 204 })
  );
  await expect(nullBodyClient.listGuilds('tok')).rejects.toMatchObject({ kind: 'malformed' });

  // Oversized Content-Length on 7TV client propagates BotgeApiError directly.
  const oversizedSevenTv = new SevenTvApiClient('https://7tv.io/v4/gql', async () =>
    respond('{}', { status: 200, headers: { 'Content-Length': String(5 * 1024 * 1024) } })
  );
  await expect(
    oversizedSevenTv.fetchDiscoveryPage('trending', 1, EMPTY_FILTER)
  ).rejects.toMatchObject({ kind: 'malformed' });
});
