import { expect, test } from 'vitest';

import { isRecord, requireValue } from '../src/validation.ts';

test('isRecord accepts plain and null-prototype objects only', () => {
  expect(isRecord({ a: 1 })).toBe(true);
  expect(isRecord(Object.create(null))).toBe(true);
  for (const value of [null, undefined, [], ['a'], 'object', 42, true] as const) {
    expect(isRecord(value)).toBe(false);
  }
});

test('requireValue preserves falsy values and rejects nullish values', () => {
  expect(requireValue(0, 'zero')).toBe(0);
  expect(requireValue('', 'empty')).toBe('');
  expect(requireValue(false, 'false')).toBe(false);
  expect(() => requireValue(null, 'Missing element.')).toThrow('Missing element.');
  expect(() => requireValue(undefined, 'Missing config.')).toThrow('Missing config.');
});
