// @vitest-environment jsdom

import { afterEach, beforeEach, expect, test, vi } from 'vitest';

import { createFilterPanel } from '../../src/catalog/filter-panel.ts';
import { requireValue } from '../../src/validation.ts';
import { resetActivityDocument } from '../fixtures/dom.ts';

function element(selector: string): HTMLElement {
  return requireValue(document.querySelector<HTMLElement>(selector), `Missing ${selector}`);
}

function field(selector: string): HTMLInputElement | HTMLSelectElement {
  return requireValue(
    document.querySelector<HTMLInputElement | HTMLSelectElement>(selector),
    `Missing ${selector}`
  );
}

function clearAction(): HTMLButtonElement {
  return requireValue(
    document.querySelector<HTMLButtonElement>('#clear-filters'),
    'Missing clear filters'
  );
}

const panels: ReturnType<typeof createFilterPanel>[] = [];

function createTrackedFilterPanel(): ReturnType<typeof createFilterPanel> {
  const panel = createFilterPanel();
  panels.push(panel);
  return panel;
}

beforeEach(() => {
  resetActivityDocument();
});

afterEach(() => {
  for (const panel of panels) panel.dispose();
  panels.length = 0;
  vi.unstubAllGlobals();
});

test('expands the secondary filters and counts active fields', () => {
  const filters = createTrackedFilterPanel();
  expect(element('#advanced-filters').hidden).toBe(true);
  expect(element('#filter-count').hidden).toBe(true);
  expect(clearAction().disabled).toBe(true);

  element('#filters-toggle').click();
  expect(element('#advanced-filters').hidden).toBe(false);
  expect(element('#filters-toggle').getAttribute('aria-expanded')).toBe('true');

  field('#motion').value = 'animated';
  field('#tag-search').value = 'dance';
  filters.update();
  expect(element('#filter-count').textContent).toBe('2');
  expect(clearAction().disabled).toBe(false);

  element('#filters-toggle').click();
  expect(element('#advanced-filters').hidden).toBe(true);

  // Clearing without a connected handler still resets the fields.
  clearAction().click();
  expect(field('#motion').value).toBe('');
  expect(element('#filter-count').hidden).toBe(true);
});

test('clears the secondary fields but keeps the search text', () => {
  const filters = createTrackedFilterPanel();
  const onClear = vi.fn();
  filters.connectClear(onClear);

  field('#search').value = 'wave';
  field('#overlay-filter').value = 'overlaying';
  filters.update();
  element('#clear-filters').click();

  expect(onClear).toHaveBeenCalledOnce();
  expect(field('#overlay-filter').value).toBe('');
  expect(field('#search').value).toBe('wave');
  expect(element('#filter-count').hidden).toBe(true);
});

test('starts with static emotes for reduced motion and allows clearing the filter', () => {
  const matchMedia = vi.fn(() => ({ matches: true }) as const);
  vi.stubGlobal('matchMedia', matchMedia);
  createTrackedFilterPanel();

  expect(matchMedia).toHaveBeenCalledWith('(prefers-reduced-motion: reduce)');
  expect(field('#motion').value).toBe('static');
  expect(element('#filter-count').textContent).toBe('1');
  clearAction().click();
  expect(field('#motion').value).toBe('');
});

test('focuses search on slash outside fields and stops listening on dispose', () => {
  const filters = createTrackedFilterPanel();
  const search = field('#search');
  const focus = vi.spyOn(search, 'focus');

  const outside = new KeyboardEvent('keydown', { bubbles: true, cancelable: true, key: '/' });
  expect(document.body.dispatchEvent(outside)).toBe(false);
  expect(focus).toHaveBeenCalledOnce();

  focus.mockClear();
  for (const init of [
    { key: '/', ctrlKey: true },
    { key: '/', metaKey: true },
    { key: '/', altKey: true },
    { key: 'a' }
  ] as const) {
    const ignored = new KeyboardEvent('keydown', { bubbles: true, cancelable: true, ...init });
    expect(document.body.dispatchEvent(ignored)).toBe(true);
  }
  const tagInput = field('#tag-search');
  expect(
    tagInput.dispatchEvent(
      new KeyboardEvent('keydown', { bubbles: true, cancelable: true, key: '/' })
    )
  ).toBe(true);
  expect(focus).not.toHaveBeenCalled();

  filters.dispose();
  expect(
    document.body.dispatchEvent(
      new KeyboardEvent('keydown', { bubbles: true, cancelable: true, key: '/' })
    )
  ).toBe(true);
  expect(focus).not.toHaveBeenCalled();
});
