/* Validates guessing game messages and defines the connection shared by the server and the demo. */

import type { DeepReadonly } from 'ts-essentials';

import { limitedGuessWasm, parseGameMessageWasm } from '../wasm-core.ts';

/** Where a room is in its match. */
export type GamePhase = 'lobby' | 'loading' | 'ready' | 'round' | 'reveal' | 'final';

/**
 * A room as every player sees it.
 *
 * @remarks
 * `image` is an opaque token, resolved to a URL by the connection; it arrives with the ready
 * beat so the picture can load before the round timer starts. `hint` is the name with hidden
 * letters as underscores, present while the round is open. `guesses` are the round's recent
 * wrong guesses, oldest first. `answer`, `winner`, and `points` appear only during the reveal. `remainingMs` counts from the moment the state was
 * sent, so the page never compares its clock with the server's.
 */
export type GameState = DeepReadonly<{
  phase: GamePhase;
  round: number;
  rounds: number;
  roundMs: number;
  players: { id: string; score: number }[];
  guesses: { id: string; text: string }[];
  image?: string;
  hint?: string;
  remainingMs?: number;
  answer?: string;
  winner?: string;
  points?: number;
  notice?: string;
}>;

/**
 * `typed` cut to the hint's length while a round is open, since a longer guess cannot match;
 * otherwise `typed` unchanged. Lengths count Unicode scalars, as the server builds the hint, so
 * an emoji or a combining accent is one character on every client.
 *
 * @param state - The room state, if any.
 * @param typed - The typed guess.
 * @returns The guess the field keeps.
 */
export function limitedGuess(
  state: Pick<GameState, 'phase' | 'hint'> | undefined,
  typed: string
): string {
  return limitedGuessWasm(state, typed);
}

/** A message from the room: its new state, a wrong guess, or a failure to join. */
export type GameMessage =
  | { readonly type: 'state'; readonly state: GameState }
  | { readonly type: 'wrong' }
  | { readonly type: 'error'; readonly message: string };

/** A message to the room. */
export type GameCommand =
  { readonly type: 'start' } | { readonly type: 'guess'; readonly text: string };

/** An open room connection. */
export type GameConnection = {
  /** The local player's ID, as it appears in {@link GameState} players. */
  readonly userId: string;
  /** Resolves a state's image token to a URL the page can load. */
  readonly imageUrl: (token: string) => string;
  readonly send: (command: GameCommand) => void;
  readonly close: () => void;
};

/** Callbacks a connection invokes until it closes. */
export type GameEvents = {
  readonly onMessage: (message: GameMessage) => void;
  /** Called once when the connection ends for any reason other than `close()`. */
  readonly onClose: () => void;
};

/**
 * Opens a room connection.
 *
 * @throws `Error` with a displayable message when the room cannot be joined.
 */
export type ConnectGame = (events: GameEvents) => Promise<GameConnection>;

/**
 * Validates one decoded room message.
 *
 * @param value - Untrusted JSON from the room connection.
 * @returns The message, or `undefined` when its shape is not recognized.
 */
export function parseGameMessage(value: unknown): GameMessage | undefined {
  return parseGameMessageWasm(value);
}
