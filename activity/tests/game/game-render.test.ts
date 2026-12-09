import { expect, test } from 'vitest';

import { describeState, playerLabel } from '../../src/game/game-render.ts';
import type { GamePhase, GameState } from '../../src/game/game-state.ts';

function state(phase: GamePhase, extra: Omit<Partial<GameState>, 'phase'> = {}): GameState {
  return { phase, round: 0, rounds: 0, roundMs: 20_000, players: [], guesses: [], ...extra };
}

const names = (id: string): string => {
  if (id === 'me') return 'You';
  if (id === 'ada') return 'Ada';
  return `Player ${id.slice(-4)}`;
};

test('names the local player, a known participant, or a short fallback', () => {
  const lookup = (id: string): string | undefined => (id === '1234567890' ? 'Ada' : undefined);
  expect(playerLabel('me', 'me', lookup)).toBe('You');
  expect(playerLabel('1234567890', 'me', lookup)).toBe('Ada');
  expect(playerLabel('99998888', 'me', lookup)).toBe('Player 8888');
  expect(playerLabel('me', undefined, lookup)).toBe('Player me');
});

test('describes each phase from the room state alone', () => {
  expect(describeState(state('lobby', { notice: 'Add more emotes.' } as const), names)).toBe(
    'Add more emotes.'
  );
  expect(describeState(state('lobby', { players: [{ id: 'me', score: 0 }] } as const), names)).toBe(
    'You are the only player here. Start whenever you like.'
  );
  expect(
    describeState(
      state('lobby', {
        players: [
          { id: 'me', score: 0 },
          { id: 'ada', score: 0 }
        ]
      } as const),
      names
    )
  ).toBe('2 players are here. Anyone can start.');
  expect(describeState(state('loading'), names)).toBe('Picking emotes…');
  expect(describeState(state('ready'), names)).toBe('Get ready…');
  expect(describeState(state('round'), names)).toBe('Type the name of this emote.');

  const reveal = state('reveal', { answer: 'Wave', points: 4, winner: 'me' } as const);
  expect(describeState(reveal, names)).toBe('You got it: Wave (+4).');
  expect(
    describeState(state('reveal', { answer: 'Wave', points: 1, winner: 'ada' } as const), names)
  ).toBe('Ada got it: Wave (+1).');
  expect(describeState(state('reveal', { answer: 'Wave' } as const), names)).toBe(
    'Time is up. It was Wave.'
  );
  // Missing answer and points still name the winner.
  expect(describeState(state('reveal', { winner: 'ada' } as const), names)).toBe(
    'Ada got it:  (+0).'
  );

  expect(describeState(state('final'), names)).toBe('Match over. Nobody scored.');
  expect(describeState(state('final', { players: [{ id: 'me', score: 0 }] } as const), names)).toBe(
    'Match over. Nobody scored.'
  );
  expect(
    describeState(
      state('final', {
        players: [
          { id: 'ada', score: 5 },
          { id: 'me', score: 5 }
        ]
      } as const),
      names
    )
  ).toBe('Match over. It is a tie.');
  expect(describeState(state('final', { players: [{ id: 'me', score: 5 }] } as const), names)).toBe(
    'Match over. You win.'
  );
  expect(
    describeState(state('final', { players: [{ id: 'ada', score: 5 }] } as const), names)
  ).toBe('Match over. Ada wins.');
});
