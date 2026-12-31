/* Opens the guessing game's room and retries a lost connection via `WasmGuessState`. */

import { isRecord } from '../validation.ts';
import { WasmGuessState } from '../wasm-core.ts';
import type { ConnectGame, GameConnection, GameMessage, GameState } from './game-state.ts';

/** What the page does when the room sends a message or the socket changes. */
type SessionHandlers = {
  /** A new room state arrived. */
  readonly onState: (state: GameState) => void;
  /** The room rejected the latest guess. */
  readonly onWrong: () => void;
  /**
   * The room reported a failure and will close.
   * @param message - The reason the room gave.
   */
  readonly onError: (message: string) => void;
  /**
   * The page is idle, with a button that connects again.
   * @param feedback - Status text that explains why.
   */
  readonly onDisconnect: (feedback: string) => void;
  /** An automatic reconnect is waiting. */
  readonly onReconnecting: () => void;
  /** The connection resolved. A state may already be on screen. */
  readonly onJoined: () => void;
  /**
   * A join attempt has started.
   * @param reconnecting - `true` when this attempt follows a lost connection.
   */
  readonly onJoining: (reconnecting: boolean) => void;
};

/**
 * Joins a room and reconnects when the socket drops.
 *
 * @remarks
 * A lost connection is retried three times with growing waits (1s, 2s, 4s) via `WasmGuessState`.
 * After that, or when the room gave a reason for closing, the page is left idle so the player can
 * connect again. Call `listen` before `open`.
 *
 * @param connect - Opens a room.
 * @returns Controls for opening the room and reading the connection once it resolves.
 */
export function createGameSession(connect: ConnectGame): {
  /**
   * Connects on the first call. Later calls do nothing while a connection is open, in progress,
   * or already scheduled.
   */
  readonly open: () => void;
  /** The open room, once `connect` has resolved. */
  readonly connection: () => GameConnection | undefined;
  /**
   * Registers handlers for room messages and the socket lifetime.
   * @param next - Callbacks invoked until the page is discarded.
   */
  readonly listen: (next: SessionHandlers) => void;
  /** Stops pending reconnects and closes any active connection. */
  readonly dispose: () => void;
} {
  const guessState = new WasmGuessState(3);
  let handlers!: SessionHandlers;
  let connection: GameConnection | undefined;
  let connecting = false;
  let disposed = false;
  let retry: ReturnType<typeof setTimeout> | undefined;

  function receive(generation: bigint, message: GameMessage): void {
    if (disposed || generation !== guessState.generation) return;
    const raw = guessState.on_message(generation, JSON.stringify(message));
    const parsed: unknown = JSON.parse(raw);
    if (!isRecord(parsed) || parsed['ok'] !== true) return;
    switch (message.type) {
      case 'state':
        handlers.onState(message.state);
        break;
      case 'wrong':
        handlers.onWrong();
        break;
      case 'error':
        handlers.onError(message.message);
        break;
    }
  }

  function disconnected(feedback: string): void {
    connection = undefined;
    clearTimeout(retry);
    retry = undefined;
    handlers.onDisconnect(feedback);
  }

  const reconnectRef: { fn?: () => void } = {};

  function scheduleOrDisconnect(delay: bigint | undefined, fallback: string): void {
    if (delay === undefined) {
      disconnected(guessState.notice ?? fallback);
      return;
    }
    handlers.onReconnecting();
    retry = setTimeout(() => {
      retry = undefined;
      if (!disposed) reconnectRef.fn?.();
    }, Number(delay));
  }

  function join(reconnecting: boolean): void {
    if (!reconnecting) guessState.begin_join('activity-room');
    const attemptGen = guessState.generation;
    connecting = true;
    handlers.onJoining(reconnecting);
    void connect({
      onMessage(message): void {
        receive(attemptGen, message);
      },
      onClose(): void {
        connection = undefined;
        if (disposed) return;
        if (attemptGen !== guessState.generation) {
          const reason = guessState.notice;
          if (reason !== undefined) disconnected(reason);
          return;
        }
        const delay = guessState.on_disconnect(attemptGen, 'The game connection closed.');
        scheduleOrDisconnect(delay, 'The game connection closed.');
      }
    })
      .then(
        (opened) => {
          if (disposed) {
            opened.close();
            return;
          }
          connection = opened;
          guessState.joined('activity-room', opened.userId);
          handlers.onJoined();
        },
        (error: unknown) => {
          if (disposed) return;
          const message = error instanceof Error ? error.message : 'Could not join the game.';
          if (reconnecting) {
            const delay = guessState.on_disconnect(attemptGen, 'The game connection closed.');
            scheduleOrDisconnect(delay, 'The game connection closed.');
          } else {
            guessState.join_failed(message);
            disconnected(message);
          }
        }
      )
      .finally(() => {
        connecting = false;
      });
  }

  reconnectRef.fn = (): void => {
    join(true);
  };

  return {
    open(): void {
      if (disposed || connection !== undefined || connecting || retry !== undefined) return;
      join(false);
    },
    connection(): GameConnection | undefined {
      return connection;
    },
    listen(next: SessionHandlers): void {
      handlers = next;
    },
    dispose(): void {
      if (disposed) return;
      disposed = true;
      clearTimeout(retry);
      retry = undefined;
      guessState.leave();
      guessState.free();
      const active = connection;
      connection = undefined;
      active?.close();
    }
  };
}
