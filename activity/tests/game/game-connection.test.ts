import { afterEach, expect, test, vi } from 'vitest';

import { createGameSession } from '../../src/game/game-connection.ts';
import type { GameConnection, GameEvents, GameMessage } from '../../src/game/game-state.ts';

const activeSessions: ReturnType<typeof createGameSession>[] = [];

function stateMessage(): GameMessage {
  return {
    type: 'state',
    state: {
      phase: 'lobby',
      round: 0,
      rounds: 0,
      roundMs: 20_000,
      players: [{ id: 'me', score: 0 }],
      guesses: []
    }
  };
}

afterEach(() => {
  for (const session of activeSessions) session.dispose();
  activeSessions.length = 0;
  vi.useRealTimers();
});

test('notifies when state arrives before connect resolves and ignores duplicate opens', async () => {
  const pending = Promise.withResolvers<GameConnection>();
  let events: GameEvents | undefined;
  const connect = vi.fn(async (next: GameEvents) => {
    events = next;
    return await pending.promise;
  });
  const session = createGameSession(connect);
  activeSessions.push(session);

  const calls: string[] = [];
  session.listen({
    onState(): void {
      calls.push('state');
    },
    onWrong(): void {
      calls.push('wrong');
    },
    onError(message): void {
      calls.push(`error:${message}`);
    },
    onDisconnect(feedback): void {
      calls.push(`disconnect:${feedback}`);
    },
    onReconnecting(): void {
      calls.push('reconnecting');
    },
    onJoined(): void {
      calls.push('joined');
    },
    onJoining(reconnecting): void {
      calls.push(`joining:${String(reconnecting)}`);
    }
  });

  session.open();
  session.open();
  expect(connect).toHaveBeenCalledTimes(1);
  expect(session.connection()).toBeUndefined();

  events?.onMessage(stateMessage());
  const connection: GameConnection = {
    userId: 'me',
    imageUrl: (token) => `/image/${token}`,
    send: vi.fn(),
    close: vi.fn()
  };
  pending.resolve(connection);
  await Promise.resolve();
  await Promise.resolve();
  expect(session.connection()).toBe(connection);
  expect(calls).toEqual(['joining:false', 'state', 'joined']);
  session.open();
  expect(connect).toHaveBeenCalledTimes(1);
});

test('retries lost connections with backoff, resets after a state, and halts on error or dispose', async () => {
  vi.useFakeTimers();
  let attempt = 0;
  let events: GameEvents | undefined;
  const closeSpy = vi.fn();
  const session = createGameSession(async (next) => {
    attempt += 1;
    events = next;
    if (attempt >= 2 && attempt <= 5)
      return await Promise.reject(new Error(`Fail ${String(attempt)}`));
    return await Promise.resolve({
      userId: 'me',
      imageUrl: (token) => token,
      send: vi.fn(),
      close: closeSpy
    });
  });
  activeSessions.push(session);

  const calls: string[] = [];
  session.listen({
    onState(): void {
      calls.push('state');
    },
    onWrong(): void {
      calls.push('wrong');
    },
    onError(message): void {
      calls.push(`error:${message}`);
    },
    onDisconnect(feedback): void {
      calls.push(`disconnect:${feedback}`);
    },
    onReconnecting(): void {
      calls.push('reconnecting');
    },
    onJoined(): void {
      calls.push('joined');
    },
    onJoining(reconnecting): void {
      calls.push(`joining:${String(reconnecting)}`);
    }
  });

  attempt = 0;
  session.open();
  await vi.advanceTimersByTimeAsync(0);
  expect(session.connection()).toBeDefined();
  events?.onClose();
  expect(session.connection()).toBeUndefined();
  session.open();

  for (const delay of [1000, 2000, 4000] as const) {
    await vi.advanceTimersByTimeAsync(delay);
  }
  expect(calls.at(-1)).toBe('disconnect:The game connection closed.');

  attempt = 0;
  session.open();
  await vi.advanceTimersByTimeAsync(0);
  events?.onMessage(stateMessage());
  events?.onMessage({ type: 'wrong' });
  events?.onMessage({ type: 'error', message: 'Full room.' });
  events?.onClose();
  expect(calls.slice(-3)).toEqual(['wrong', 'error:Full room.', 'disconnect:Full room.']);

  attempt = 0;
  session.open();
  await vi.advanceTimersByTimeAsync(0);
  session.dispose();
  expect(closeSpy).toHaveBeenCalledOnce();
  events?.onClose();
  await vi.advanceTimersByTimeAsync(10_000);
  expect(session.connection()).toBeUndefined();
});

function rejectWithValue(reject: (reason: unknown) => void, value: unknown): void {
  reject(value);
}

test('uses a fallback message when a non-Error rejection terminates the initial join', async () => {
  const session = createGameSession(
    async () =>
      await new Promise<GameConnection>((_resolve, reject) => {
        rejectWithValue(reject, 'non-error');
      })
  );
  activeSessions.push(session);
  const disconnects: string[] = [];
  session.listen({
    onState: vi.fn(),
    onWrong: vi.fn(),
    onError: vi.fn(),
    onDisconnect(feedback): void {
      disconnects.push(feedback);
    },
    onReconnecting: vi.fn(),
    onJoined: vi.fn(),
    onJoining: vi.fn()
  });

  session.open();
  await Promise.resolve();
  await Promise.resolve();
  expect(disconnects).toEqual(['Could not join the game.']);
});

test('ignores late resolve, reject, messages, and open calls after dispose', async () => {
  const firstPending = Promise.withResolvers<GameConnection>();
  let firstEvents: GameEvents | undefined;
  let calls = 0;
  const onState = vi.fn();
  const onJoined = vi.fn();
  const first = createGameSession(async (next) => {
    calls += 1;
    firstEvents = next;
    return await firstPending.promise;
  });
  activeSessions.push(first);
  first.listen({
    onState,
    onWrong: vi.fn(),
    onError: vi.fn(),
    onDisconnect: vi.fn(),
    onReconnecting: vi.fn(),
    onJoined,
    onJoining: vi.fn()
  });

  first.open();
  first.dispose();
  first.open();
  expect(calls).toBe(1);

  firstEvents?.onMessage(stateMessage());
  expect(onState).not.toHaveBeenCalled();

  const lateClose = vi.fn();
  firstPending.resolve({
    userId: 'me',
    imageUrl: (token) => token,
    send: vi.fn(),
    close: lateClose
  });
  await Promise.resolve();
  await Promise.resolve();
  expect(lateClose).toHaveBeenCalledOnce();
  expect(onJoined).not.toHaveBeenCalled();

  const secondPending = Promise.withResolvers<GameConnection>();
  const onDisconnect = vi.fn();
  const onReconnecting = vi.fn();
  const second = createGameSession(async () => await secondPending.promise);
  activeSessions.push(second);
  second.listen({
    onState: vi.fn(),
    onWrong: vi.fn(),
    onError: vi.fn(),
    onDisconnect,
    onReconnecting,
    onJoined: vi.fn(),
    onJoining: vi.fn()
  });

  second.open();
  second.dispose();
  secondPending.reject(new Error('late reject'));
  await Promise.resolve();
  await Promise.resolve();
  expect(onDisconnect).not.toHaveBeenCalled();
  expect(onReconnecting).not.toHaveBeenCalled();
});
