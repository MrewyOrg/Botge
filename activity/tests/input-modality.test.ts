// @vitest-environment jsdom

import { afterEach, expect, test } from 'vitest';

import { trackInputModality } from '../src/input-modality.ts';

let dispose: (() => void) | undefined;

afterEach(() => {
  dispose?.();
  dispose = undefined;
  delete document.documentElement.dataset['input'];
});

test('records the latest input method before other handlers run', () => {
  dispose = trackInputModality();
  const root = document.documentElement;
  expect(root.dataset['input']).toBeUndefined();

  let seen: string | undefined;
  document.body.addEventListener('pointerdown', () => {
    seen = root.dataset['input'];
  });
  document.body.dispatchEvent(new Event('pointerdown', { bubbles: true }));
  expect(seen).toBe('pointer');

  document.body.dispatchEvent(new KeyboardEvent('keydown', { bubbles: true, key: 'Tab' }));
  expect(root.dataset['input']).toBe('keyboard');
  document.body.dispatchEvent(new Event('pointerdown', { bubbles: true }));
  expect(root.dataset['input']).toBe('pointer');

  dispose();
  dispose = undefined;
  delete root.dataset['input'];
  document.body.dispatchEvent(new KeyboardEvent('keydown', { bubbles: true, key: 'Tab' }));
  expect(root.dataset['input']).toBeUndefined();
});
