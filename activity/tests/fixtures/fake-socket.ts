/* Shared mock WebSocket implementation for Activity connection tests. */

import { requireValue } from '../../src/validation.ts';

/** Records sent frames and lets tests drive socket lifecycle and incoming messages. */
export class FakeSocket extends EventTarget {
  public static readonly OPEN = 1 as const;
  public static readonly CLOSED = 3 as const;
  public static readonly created: FakeSocket[] = [];
  public readonly sent: string[] = [];
  public readonly url: string;
  public readyState = 0;
  public closed = false;

  public constructor(url: string) {
    super();
    this.url = url;
    FakeSocket.created.push(this);
  }

  /** Clears recorded sockets before installing `FakeSocket` as global `WebSocket`. */
  public static reset(): void {
    FakeSocket.created.length = 0;
  }

  /** Returns the most recently constructed socket instance. */
  public static latest(): FakeSocket {
    return requireValue(FakeSocket.created.at(-1), 'No socket was opened');
  }

  /** Records an outgoing text frame. */
  public send(data: string): void {
    this.sent.push(data);
  }

  /** Transitions the socket to `CLOSED` and emits `close`. */
  public close(): void {
    this.readyState = FakeSocket.CLOSED;
    this.closed = true;
    this.dispatchEvent(new Event('close'));
  }

  /** Transitions the socket to `OPEN` and emits `open`. */
  public open(): void {
    this.readyState = FakeSocket.OPEN;
    this.dispatchEvent(new Event('open'));
  }

  /** Emits a raw `message` event payload. */
  public receive(data: unknown): void {
    this.dispatchEvent(new MessageEvent('message', { data }));
  }

  /** Emits a JSON `{ type }` control message for watcher sockets. */
  public receiveEvent(type: string): void {
    this.receive(JSON.stringify({ type }));
  }
}
