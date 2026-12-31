/* Keeps a ticketed WebSocket open so the server catalog reloads when Botge reports a change. */

import { isRecord } from '../validation.ts';
import { unwrapWatchEffects, WasmWatchReducer } from '../wasm-core.ts';

/** Inputs for {@link watchCatalog}. */
export type CatalogWatchOptions = {
  /** Requests a one-use ticket from the `catalog/watch` route. */
  readonly watch: () => Promise<unknown>;
  /** Reloads the catalog. */
  readonly onChange: () => void;
  /** The watch endpoint; defaults to this page's API mapping. */
  readonly socketUrl?: string;
};

/** Stops a running watch. */
export type CatalogWatch = { readonly stop: () => void };

function parseWatchInput(data: unknown): string {
  if (typeof data !== 'string') return JSON.stringify({ type: 'malformed_frame' });
  let message: unknown;
  try {
    message = JSON.parse(data);
  } catch {
    return JSON.stringify({ type: 'malformed_frame' });
  }
  if (!isRecord(message)) return JSON.stringify({ type: 'malformed_frame' });
  switch (message['type']) {
    case 'watching':
      return JSON.stringify({ type: 'frame_watching' });
    case 'changed':
      return JSON.stringify({ type: 'frame_changed' });
    case 'error':
      return JSON.stringify({
        type: 'frame_error',
        message: typeof message['message'] === 'string' ? message['message'] : ''
      });
    default:
      return JSON.stringify({ type: 'malformed_frame' });
  }
}

/**
 * Watches the server catalog and calls `onChange` whenever Botge reports that it changed.
 *
 * @param options - Ticket request, change callback and optional endpoint.
 * @returns A handle that stops the watch and closes its connection.
 */
export function watchCatalog(options: CatalogWatchOptions): CatalogWatch {
  const socketUrl = options.socketUrl ?? `wss://${location.host}/botge-api/catalog/ws`;
  const reducer = new WasmWatchReducer();
  let stopped = false;
  let socket: WebSocket | undefined;
  let timer: ReturnType<typeof setTimeout> | undefined;

  const callbacks: { fetch?: () => void; retry?: () => void } = {};

  function scheduleRetry(delayMs: number): void {
    timer = setTimeout(() => {
      callbacks.retry?.();
    }, delayMs);
  }

  function applyEffects(rawTransition: string): void {
    for (const eff of unwrapWatchEffects(rawTransition)) {
      if (eff['effect'] === 'fetch_ticket') {
        callbacks.fetch?.();
      } else if (eff['effect'] === 'send_watch') {
        socket?.send(JSON.stringify({ type: 'watch', ticket: eff['ticket'] }));
      } else if (eff['effect'] === 'close_socket') {
        const current = socket;
        socket = undefined;
        current?.close();
      } else if (eff['effect'] === 'refresh_catalog') {
        options.onChange();
      } else if (eff['effect'] === 'schedule_retry' && typeof eff['delay_ms'] === 'number') {
        scheduleRetry(eff['delay_ms']);
      }
    }
  }

  callbacks.retry = (): void => {
    if (!stopped) applyEffects(reducer.step(JSON.stringify({ type: 'retry_timer_fired' })));
  };

  async function fetchTicket(): Promise<void> {
    let issued: unknown;
    try {
      issued = await options.watch();
    } catch {
      if (!stopped) applyEffects(reducer.step(JSON.stringify({ type: 'ticket_transient_error' })));
      return;
    }
    if (stopped) return;
    if (!isRecord(issued) || typeof issued['ticket'] !== 'string') {
      applyEffects(reducer.step(JSON.stringify({ type: 'ticket_rejected_auth' })));
      return;
    }
    const { ticket } = issued;
    applyEffects(reducer.step(JSON.stringify({ type: 'ticket_issued', ticket })));
    const current = new WebSocket(socketUrl);
    socket = current;
    current.addEventListener('open', () => {
      applyEffects(reducer.step(JSON.stringify({ type: 'socket_open' })));
    });
    current.addEventListener('message', (event: Readonly<Pick<MessageEvent, 'data'>>) => {
      applyEffects(reducer.step(parseWatchInput(event.data)));
    });
    current.addEventListener('close', () => {
      if (socket === current) {
        socket = undefined;
        applyEffects(reducer.step(JSON.stringify({ type: 'socket_closed' })));
      }
    });
  }

  callbacks.fetch = (): void => {
    void fetchTicket();
  };

  applyEffects(reducer.step(JSON.stringify({ type: 'start' })));
  return {
    stop(): void {
      if (stopped) return;
      stopped = true;
      clearTimeout(timer);
      applyEffects(reducer.step(JSON.stringify({ type: 'stop' })));
      reducer.free();
    }
  };
}
