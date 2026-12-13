import { expect, test } from 'vitest';

import {
  groupEmoteLayers,
  isComposeToken,
  MAX_EMOTE_COMPOSE_INPUTS
} from '../../src/composer/compose-layout.ts';

test('groups ordered layers into columns preserving starting indices', () => {
  expect(MAX_EMOTE_COMPOSE_INPUTS).toBe(32);

  type Layer = Readonly<{ name: string; overlay: boolean }>;
  const overlay = (item: Layer): boolean => item.overlay;

  expect(groupEmoteLayers<Layer>([], overlay)).toEqual([]);
  expect(groupEmoteLayers<Layer>([{ name: 'Base', overlay: false }], overlay)).toEqual([
    { start: 0, layers: [{ name: 'Base', overlay: false }] }
  ]);
  expect(
    groupEmoteLayers<Layer>(
      [
        { name: 'Hat', overlay: true },
        { name: 'Base', overlay: false },
        { name: 'Sparkles', overlay: true },
        { name: 'Glasses', overlay: true },
        { name: 'Other', overlay: false }
      ],
      overlay
    )
  ).toEqual([
    { start: 0, layers: [{ name: 'Hat', overlay: true }] },
    {
      start: 1,
      layers: [
        { name: 'Base', overlay: false },
        { name: 'Sparkles', overlay: true },
        { name: 'Glasses', overlay: true }
      ]
    },
    { start: 4, layers: [{ name: 'Other', overlay: false }] }
  ]);
});

test('validates compose tokens against length and whitespace rules', () => {
  expect(isComposeToken('Wave')).toBe(true);
  expect(isComposeToken('ab')).toBe(true);
  for (const invalid of ['', 'a', 'Two Words', 'Tab\tHere', 'Line\nBreak', null, 42] as const) {
    expect(isComposeToken(invalid)).toBe(false);
  }
});
