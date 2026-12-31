import { readFile } from 'node:fs/promises';
import { resolve } from 'node:path';

import { expect, test } from 'vitest';

import {
  buildSevenTvDiscoveryRequest,
  filterCatalogEmotes,
  isValidBearerToken,
  isValidDiscordClientId,
  isValidSevenTvId,
  normalizeServerUrl,
  parseAddEmoteResponse,
  parseApiErrorBody,
  parseCatalogPage,
  parseGuildsResponse,
  parseRemoveEmoteResponse,
  parseSevenTvEmoteUrl,
  parseSevenTvPage,
  resolveCdnImageUrl,
  splitTagTerms
} from '../src/shared/validation.ts';

const FIXTURES_ROOT: string = resolve(import.meta.dirname, '../../tests/fixtures');

async function loadFixtureJson(relativePath: string): Promise<unknown> {
  const raw = await readFile(resolve(FIXTURES_ROOT, relativePath), 'utf8');
  const parsed: unknown = JSON.parse(raw);
  return parsed;
}

test('parses shared Botge wire fixtures verbatim', async () => {
  const guilds = parseGuildsResponse(await loadFixtureJson('wire/guilds.json'));
  expect(guilds.guilds).toHaveLength(2);
  expect(guilds.guilds[0]).toEqual({
    id: '111111111111111111',
    name: 'Alpha',
    icon: 'https://cdn.discordapp.com/icons/111111111111111111/abcdef.png',
    administrator: true
  });
  expect(guilds.guilds[1]?.icon).toBeNull();

  const catalog = parseCatalogPage(await loadFixtureJson('wire/catalog-page.json'));
  expect(catalog.canManageEmotes).toBe(true);
  expect(catalog.canComposeDiscovery).toBe(false);
  expect(catalog.emotes).toHaveLength(2);
  expect(catalog.emotes[0]?.sevenTVId).toBe('0123456789abcdef01234567');
  expect(catalog.emotes[1]?.preview).toBeUndefined();
});

test('parses shared 7TV discovery fixture to match expected output', async () => {
  const rawPage = await loadFixtureJson('discovery/seventv-page.json');
  const expected = await loadFixtureJson('discovery/seventv-page.expected.json');
  expect(parseSevenTvPage(rawPage)).toEqual(expected);
});

test('validates 7TV IDs and emote URLs', () => {
  expect(isValidSevenTvId('0123456789abcdef01234567')).toBe(true);
  expect(isValidSevenTvId('01JABCDEFGHJKMNPQRSTVWXYZ0')).toBe(true);
  expect(isValidSevenTvId('bad-id')).toBe(false);
  expect(isValidSevenTvId('0123456789abcdef0123456z')).toBe(false);

  expect(parseSevenTvEmoteUrl('https://7tv.app/emotes/0123456789abcdef01234567')).toBe(
    '0123456789abcdef01234567'
  );
  expect(parseSevenTvEmoteUrl('https://7tv.app/emotes/01JABCDEFGHJKMNPQRSTVWXYZ0/edit')).toBe(
    '01JABCDEFGHJKMNPQRSTVWXYZ0'
  );
  expect(parseSevenTvEmoteUrl('https://7tv.app/emotes/not-valid')).toBeNull();
  expect(parseSevenTvEmoteUrl('https://example.com/emotes/0123456789abcdef01234567')).toBeNull();
  expect(parseSevenTvEmoteUrl('http://7tv.app/emotes/0123456789abcdef01234567')).toBeNull();
  expect(parseSevenTvEmoteUrl('not a url')).toBeNull();
});

test('normalizes server URLs and enforces HTTPS or loopback HTTP', () => {
  expect(normalizeServerUrl('https://botge.example.com/')).toEqual({
    baseUrl: 'https://botge.example.com',
    originPattern: 'https://botge.example.com/*'
  });
  expect(normalizeServerUrl('https://botge.example.com/sub///')).toEqual({
    baseUrl: 'https://botge.example.com/sub',
    originPattern: 'https://botge.example.com/*'
  });
  expect(normalizeServerUrl('http://127.0.0.1:8080/')).toEqual({
    baseUrl: 'http://127.0.0.1:8080',
    originPattern: 'http://127.0.0.1/*'
  });
  expect(normalizeServerUrl('http://localhost:3000')).toEqual({
    baseUrl: 'http://localhost:3000',
    originPattern: 'http://localhost/*'
  });
  expect(normalizeServerUrl('xmrewy-instance.tail2633c5.ts.net')).toEqual({
    baseUrl: 'https://xmrewy-instance.tail2633c5.ts.net',
    originPattern: 'https://xmrewy-instance.tail2633c5.ts.net/*'
  });
  expect(normalizeServerUrl('https://xmrewy-instance.tail2633c5.ts.net/app/v1/')).toEqual({
    baseUrl: 'https://xmrewy-instance.tail2633c5.ts.net',
    originPattern: 'https://xmrewy-instance.tail2633c5.ts.net/*'
  });
  expect(normalizeServerUrl('https://botge.example.com/sub/app/v1')).toEqual({
    baseUrl: 'https://botge.example.com/sub',
    originPattern: 'https://botge.example.com/*'
  });
  expect(() => normalizeServerUrl('  ')).toThrow('Enter your Botge server URL.');
  expect(() => normalizeServerUrl('not-a-url')).toThrow('valid Botge server URL');
  expect(() => normalizeServerUrl('http://botge.example.com')).toThrow('must use HTTPS');
  expect(() => normalizeServerUrl('https://user:pass@botge.example.com')).toThrow('credentials');
  expect(() => normalizeServerUrl('https://botge.example.com?foo=1')).toThrow('query parameters');
  expect(() => normalizeServerUrl('https://botge.example.com#hash')).toThrow('fragments');
});

test('validates Discord client IDs, bearer tokens, and CDN image paths', () => {
  expect(isValidDiscordClientId('123456789012345678')).toBe(true);
  expect(isValidDiscordClientId('12345')).toBe(false);
  expect(isValidBearerToken('abcDEF_123-456.789~+/=')).toBe(true);
  expect(isValidBearerToken('')).toBe(false);
  expect(isValidBearerToken('bad token with spaces')).toBe(false);

  expect(resolveCdnImageUrl('/7tv-cdn/emote/abc/2x.webp')).toBe(
    'https://cdn.7tv.app/emote/abc/2x.webp'
  );
  expect(resolveCdnImageUrl('/7tv-cdn/')).toBeNull();
  expect(resolveCdnImageUrl('/7tv-cdn/../secret')).toBeNull();
  expect(resolveCdnImageUrl('/7tv-cdn/a\\b')).toBeNull();
  expect(resolveCdnImageUrl('/7tv-cdn/has space')).toBeNull();
  expect(resolveCdnImageUrl('https://evil.example/a.png')).toBeNull();
  expect(resolveCdnImageUrl('/7tv-cdn/emote/%zz')).toBe('https://cdn.7tv.app/emote/%zz');
});

test('filters catalog emotes and builds discovery queries', () => {
  const emotes = [
    {
      name: 'KEKW',
      source: '7TV',
      image: '/7tv-cdn/emote/1/2x.webp',
      animated: true,
      overlaying: false,
      tags: ['laugh', 'frog'],
      added: true
    },
    {
      name: 'hat',
      source: '7TV',
      image: '/7tv-cdn/emote/2/2x.webp',
      animated: false,
      overlaying: true,
      tags: ['cosmetic'],
      added: false
    }
  ] as const;

  expect(splitTagTerms(' laugh, , frog ')).toEqual(['laugh', 'frog']);
  expect(
    filterCatalogEmotes(emotes, {
      query: 'kek',
      tagsInput: 'frog',
      motion: 'animated',
      overlay: 'regular'
    })
  ).toHaveLength(1);
  expect(
    filterCatalogEmotes(emotes, {
      query: '',
      tagsInput: '',
      motion: 'static',
      overlay: 'overlaying'
    })
  ).toHaveLength(1);
  expect(
    filterCatalogEmotes(emotes, { query: '', tagsInput: '', motion: 'static', overlay: 'regular' })
  ).toHaveLength(0);
  expect(
    filterCatalogEmotes(emotes, {
      query: '',
      tagsInput: '',
      motion: 'animated',
      overlay: 'overlaying'
    })
  ).toHaveLength(0);

  const req = buildSevenTvDiscoveryRequest('top', 2, {
    query: ' cat ',
    tagsInput: 'dance, cute',
    motion: 'animated',
    overlay: 'overlaying'
  });
  expect(req['variables']).toMatchObject({
    query: 'cat',
    page: 2,
    sort: { sortBy: 'TOP_ALL_TIME', order: 'DESCENDING' },
    filters: { nsfw: false, animated: true, defaultZeroWidth: true },
    tags: { match: 'ALL', tags: ['dance', 'cute'] }
  });

  const defaultReq = buildSevenTvDiscoveryRequest('trending', 1, {
    query: '',
    tagsInput: '',
    motion: 'static',
    overlay: 'regular'
  });
  expect(defaultReq['variables']).toMatchObject({
    sort: { sortBy: 'TRENDING_WEEKLY', order: 'DESCENDING' },
    filters: { nsfw: false, animated: false, defaultZeroWidth: false },
    tags: null
  });

  const anyReq = buildSevenTvDiscoveryRequest('trending', 1, {
    query: '',
    tagsInput: '',
    motion: 'any',
    overlay: 'any'
  });
  expect(anyReq['variables']).toMatchObject({
    filters: { nsfw: false, animated: null, defaultZeroWidth: null }
  });
});

test('rejects malformed payloads cleanly across all parsers', () => {
  expect(() => parseGuildsResponse(null)).toThrow('Malformed Botge guilds response.');
  expect(() => parseGuildsResponse({ guilds: [null] })).toThrow('Malformed guild entry');
  expect(() => parseGuildsResponse({ guilds: [{ id: '1' }] })).toThrow('Malformed guild fields');
  expect(() => parseCatalogPage([])).toThrow('Malformed Botge catalog response.');
  expect(() => parseCatalogPage({ message: 'ok', emotes: [] })).toThrow(
    'Malformed Botge catalog fields'
  );
  expect(() =>
    parseCatalogPage({
      message: 'ok',
      emotes: ['bad'],
      canManageEmotes: true,
      canComposeDiscovery: false
    })
  ).toThrow('Malformed emote entry');
  expect(() =>
    parseCatalogPage({
      message: 'ok',
      emotes: [{ name: 'x', tags: [123] }],
      canManageEmotes: true,
      canComposeDiscovery: false
    })
  ).toThrow('Malformed emote fields');
  expect(() => parseAddEmoteResponse({})).toThrow('Malformed Botge add-emote response.');
  expect(parseAddEmoteResponse({ message: 'Added.', added: true })).toEqual({
    message: 'Added.',
    added: true
  });
  expect(() => parseRemoveEmoteResponse({})).toThrow('Malformed Botge remove-emote response.');
  expect(parseRemoveEmoteResponse({ message: 'Removed.', removed: true })).toEqual({
    message: 'Removed.',
    removed: true
  });
  expect(parseApiErrorBody(null)).toBeNull();
  expect(parseApiErrorBody({ message: '   ' })).toBeNull();
  expect(parseApiErrorBody({ message: 'Expired', code: 'oauth_expired' })).toEqual({
    message: 'Expired',
    code: 'oauth_expired'
  });
  expect(() => parseSevenTvPage(null)).toThrow('Malformed 7TV response.');
  expect(() => parseSevenTvPage({ errors: [] })).toThrow('7TV returned an error response.');
  expect(() => parseSevenTvPage({ data: {} })).toThrow('Malformed 7TV response.');
  expect(() =>
    parseSevenTvPage({ data: { emotes: { search: { pageCount: -1, items: [] } } } })
  ).toThrow('Malformed 7TV response.');
  const dropped = parseSevenTvPage({
    data: {
      emotes: {
        search: {
          pageCount: 1,
          items: [
            { id: '0123456789abcdef01234567', defaultName: 'noFlags', images: [] },
            {
              id: '0123456789abcdef01234568',
              defaultName: 'dupTags',
              flags: { animated: false, nsfw: false, private: false, publicListed: true },
              images: [null, { url: 'https://cdn.7tv.app/emote/0123456789abcdef01234568/2x.webp' }],
              tags: 'not-array'
            }
          ]
        }
      }
    }
  });
  expect(dropped.emotes).toHaveLength(1);
  expect(dropped.emotes[0]?.tags).toEqual([]);
});
