import { readFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

import { expect, test } from 'vitest';

import { parseDiscoveryPage } from '../../src/catalog/seventv.ts';

/** The shared 7TV discovery fixture that every client parses, with its expected result. */
const FIXTURES = join(dirname(fileURLToPath(import.meta.url)), '../../../tests/fixtures/discovery');

function fixture(name: string): unknown {
  return JSON.parse(readFileSync(join(FIXTURES, `${name}.json`), 'utf8')) as unknown;
}

test('parses the shared 7TV discovery fixture like every native client', () => {
  const parsed = parseDiscoveryPage(fixture('seventv-page'), true);
  expect({
    pageCount: parsed.pageCount,
    emotes: parsed.emotes.map((emote) => ({
      id: emote.sevenTVId,
      name: emote.name,
      image: emote.image,
      preview: emote.preview ?? null,
      animated: emote.animated,
      overlay: emote.overlaying ?? false,
      tags: emote.tags ?? []
    }))
  }).toEqual(fixture('seventv-page.expected'));
});
