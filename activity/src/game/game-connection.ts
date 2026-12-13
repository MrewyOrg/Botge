/* Opens the guessing game's room and retries a lost connection. */

import type { ConnectGame, GameConnection, GameMessage, GameState } from './game-state.ts';

/** Waits before each automatic reconnect; after the last one the page offers a button. */
const RECONNECT_DELAYS_MS: readonly number[] = [1000, 2000, 4000] as const;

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
 * A lost connection is retried three times with growing waits. After that, or when the room gave
 * a reason for closing, the page is left idle so the player can connect again. A state can arrive
 * before `connect` resolves; `onJoined` runs once the connection is stored so the page can draw
 * it with the player's ID. Call `listen` before `open`.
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
  let handlers!: SessionHandlers;
  let connection: GameConnection | undefined;
  let connecting = false;
  let disposed = false;
  let failure: string | undefined;
  let retry: ReturnType<typeof setTimeout> | undefined;
  let attempts = 0;

  function receive(message: GameMessage): void {
    if (disposed) return;
    switch (message.type) {
      case 'state':
        attempts = 0;
        handlers.onState(message.state);
        break;
      case 'wrong':
        handlers.onWrong();
        break;
      case 'error':
        // The room closes the connection after an error; keep its reason for the close handler.
        failure = message.message;
        handlers.onError(message.message);
        break;
    }
  }

  /** Leaves the session idle and tells the page to offer a reconnect button. */
  function disconnected(feedback: string): void {
    connection = undefined;
    clearTimeout(retry);
    retry = undefined;
    attempts = 0;
    handlers.onDisconnect(feedback);
  }

  /** Schedules the next automatic reconnect, or gives up once every wait has been used. */
  function reconnectLater(rejoin: () => void): void {
    const delay = RECONNECT_DELAYS_MS[attempts];
    if (delay === undefined) {
      disconnected('The game connection closed.');
      return;
    }
    attempts += 1;
    handlers.onReconnecting();
    retry = setTimeout(() => {
      retry = undefined;
      rejoin();
    }, delay);
  }

  /** Joins the room. A reconnect that fails is retried; a first join that fails is reported. */
  function join(reconnecting: boolean): void {
    const rejoin = (): void => {
      join(true);
    };
    connecting = true;
    failure = undefined;
    handlers.onJoining(reconnecting);
    void connect({
      onMessage: receive,
      onClose(): void {
        connection = undefined;
        if (disposed) return;
        if (failure === undefined) reconnectLater(rejoin);
        else disconnected(failure);
      }
    })
      .then(
        (opened) => {
          if (disposed) {
            opened.close();
            return;
          }
          connection = opened;
          // A state can arrive before the connection is returned; draw it with the player's ID.
          handlers.onJoined();
        },
        (error: unknown) => {
          if (disposed) return;
          if (reconnecting) reconnectLater(rejoin);
          else disconnected(error instanceof Error ? error.message : 'Could not join the game.');
        }
      )
      .finally(() => {
        connecting = false;
      });
  }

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
      disposed = true;
      clearTimeout(retry);
      retry = undefined;
      const active = connection;
      connection = undefined;
      active?.close();
    }
  };
}
