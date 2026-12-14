import { expect, test } from 'vitest';

import { isSevenTVEmoteId } from '../../src/catalog/seventv-id.ts';

test('accepts 24-char hex and 26-char alphanumeric 7TV IDs only', () => {
  expect(isSevenTVEmoteId('0123456789abcdef01234567')).toBe(true);
  expect(isSevenTVEmoteId('0123456789ABCDEF01234567')).toBe(true);
  expect(isSevenTVEmoteId('01J0ABCDEFGHJKMNPQRSTVWXYZ')).toBe(true);
  expect(isSevenTVEmoteId('demo0000000000000000000001')).toBe(true);

  for (const invalid of [
    '',
    '0123456789abcdef0123456', // 23 chars
    '0123456789abcdef0123456g', // non-hex in 24-char ID
    '0123456789abcdef012345678', // 25 chars
    '0123456789abcdef0123456789a', // 27 chars
    '01J0ABCDEFGHJKMNPQRSTVWXY_', // underscore
    '01J0ABCDEFGHJKMNPQRSTVWX Y', // space
    null,
    undefined,
    1234567890
  ] as const) {
    expect(isSevenTVEmoteId(invalid)).toBe(false);
  }
});
