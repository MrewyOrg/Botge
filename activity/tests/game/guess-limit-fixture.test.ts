import { readFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

import { expect, test } from 'vitest';

import { type GamePhase, limitedGuess } from '../../src/game/game-state.ts';

/** The shared guess-limit cases that every client and the server's hint builder check. */
const FIXTURE = join(
  dirname(fileURLToPath(import.meta.url)),
  '../../../tests/fixtures/game/guess-limit.json'
);

type GuessLimitCase = {
  readonly about: string;
  readonly phase: GamePhase;
  readonly hint: string;
  readonly text: string;
  readonly expected: string;
};

function field(value: object, key: string): string {
  const found: unknown = Reflect.get(value, key);
  if (typeof found !== 'string') throw new TypeError(`Fixture field ${key} is not a string.`);
  return found;
}

function guessLimitCases(): readonly GuessLimitCase[] {
  const parsed: unknown = JSON.parse(readFileSync(FIXTURE, 'utf8'));
  const cases: unknown =
    typeof parsed === 'object' && parsed !== null ? Reflect.get(parsed, 'cases') : undefined;
  if (!Array.isArray(cases)) throw new TypeError('The fixture has no cases.');
  return cases.map((entry: unknown) => {
    if (typeof entry !== 'object' || entry === null)
      throw new TypeError('A case is not an object.');
    const phase = field(entry, 'phase');
    if (phase !== 'round' && phase !== 'reveal') throw new TypeError(`Unexpected phase ${phase}.`);
    return {
      about: field(entry, 'about'),
      phase,
      hint: field(entry, 'hint'),
      text: field(entry, 'text'),
      expected: field(entry, 'expected')
    };
  });
}

const cases = guessLimitCases();

test.each(cases)('$about', ({ phase, hint, text, expected }) => {
  expect(limitedGuess({ phase, hint }, text)).toBe(expected);
});

test('leaves the guess alone without a state or a hint', () => {
  expect(limitedGuess(undefined, 'catJAM')).toBe('catJAM');
  expect(limitedGuess({ phase: 'round' }, 'catJAM')).toBe('catJAM');
});
