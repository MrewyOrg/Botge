/**
 * Shadow-DOM "Add to Botge" control mounted on `https://7tv.app/emotes/<id>` pages.
 *
 * Communicates strictly via typed runtime messages and never reads bearer tokens.
 */

import type { DeepReadonly } from 'ts-essentials';

import type { ContentEmoteStatus, ExtensionRequest, ExtensionResponse } from '../shared/types.ts';

const SEVENTV_HEX_ID_PATTERN = /^[0-9a-fA-F]{24}$/u;
const SEVENTV_ALNUM_ID_PATTERN = /^[0-9a-zA-Z]{26}$/u;
const SEVENTV_EMOTE_PATH_PATTERN = /^\/emotes\/(?<emoteId>[0-9a-zA-Z]{24,26})(?:\/.*)?$/u;

function parseSevenTvEmoteUrl(rawUrl: string): string | null {
  let parsed: URL;
  try {
    parsed = new URL(rawUrl);
  } catch {
    return null;
  }
  if (parsed.protocol !== 'https:' || parsed.hostname !== '7tv.app') {
    return null;
  }
  const emoteId = SEVENTV_EMOTE_PATH_PATTERN.exec(parsed.pathname)?.groups?.['emoteId'];
  if (
    emoteId === undefined
    || (!SEVENTV_HEX_ID_PATTERN.test(emoteId) && !SEVENTV_ALNUM_ID_PATTERN.test(emoteId))
  ) {
    return null;
  }
  return emoteId;
}

const HOST_ATTRIBUTE = 'data-botge-extension-root' as const;

const SHADOW_STYLES = `
  :host {
    position: fixed;
    right: 20px;
    bottom: 20px;
    z-index: 2147483000;
    font-family: system-ui, -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif;
  }
  .card {
    display: flex;
    flex-direction: column;
    gap: 6px;
    min-width: 196px;
    max-width: 280px;
    padding: 10px 12px;
    border-radius: 10px;
    border: 1px solid #35363f;
    background: #16171d;
    color: #f4f5f7;
    box-shadow: 0 10px 28px rgba(0, 0, 0, 0.45);
    font-size: 13px;
  }
  .header {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
    font-weight: 700;
    font-size: 12px;
    color: #c5c8d4;
  }
  button {
    appearance: none;
    border: 0;
    border-radius: 7px;
    padding: 8px 12px;
    font-size: 13px;
    font-weight: 600;
    cursor: pointer;
    background: #5865f2;
    color: #ffffff;
  }
  button:hover:not(:disabled) {
    background: #4752c4;
  }
  button:disabled {
    cursor: default;
    background: #2f313a;
    color: #c5c8d4;
  }
  .status {
    margin: 0;
    font-size: 12px;
    color: #aeb3c2;
    line-height: 1.35;
  }
  .status.added {
    color: #6ce59c;
  }
  .status.error {
    color: #ff8e8e;
  }
` as const;

/** Environment dependencies injected into {@link mountSevenTvIntegration}. */
export type SevenTvMountEnv = DeepReadonly<{
  doc: Pick<
    Document,
    | 'createElement'
    | 'querySelectorAll'
    | 'addEventListener'
    | 'removeEventListener'
    | 'visibilityState'
  > & { body: Pick<HTMLElement, 'append'> };
  win: Pick<Window, 'location' | 'addEventListener' | 'removeEventListener'>;
  sendMessage: (request: ExtensionRequest) => Promise<ExtensionResponse>;
  subscribeInvalidation?: (onInvalidate: () => void) => () => void;
}>;

/** Disposable handle returned by {@link mountSevenTvIntegration}. */
export type SevenTvMountHandle = Readonly<{ refresh: () => Promise<void>; dispose: () => void }>;

/**
 * Mounts an idempotent Shadow-DOM Botge action card onto 7TV emote pages and tracks SPA routes.
 *
 * @param env - Document, window, typed runtime message sender, and optional invalidation hook.
 * @returns Handle allowing manual refresh or teardown.
 */
export function mountSevenTvIntegration(env: SevenTvMountEnv): SevenTvMountHandle {
  let currentEmoteId: string | null = null;
  let lastHref = '';
  let host: HTMLDivElement | null = null;
  let refreshSequence = 0;

  const removeHost = (): void => {
    if (host !== null) {
      host.remove();
      host = null;
    }
    const stale = env.doc.querySelectorAll(`[${HOST_ATTRIBUTE}]`);
    for (const node of stale) {
      node.remove();
    }
  };

  const syncRoute = async (forceRefresh = false): Promise<void> => {
    const { href } = env.win.location;
    lastHref = href;
    const emoteId = parseSevenTvEmoteUrl(href);
    if (emoteId === null) {
      currentEmoteId = null;
      removeHost();
      return;
    }
    if (!forceRefresh && emoteId === currentEmoteId && host?.isConnected === true) {
      return;
    }
    currentEmoteId = emoteId;
    refreshSequence += 1;
    const sequence = refreshSequence;
    removeHost();

    const container = env.doc.createElement('div');
    container.setAttribute(HOST_ATTRIBUTE, emoteId);
    const shadow = container.attachShadow({ mode: 'open' });

    const style = env.doc.createElement('style');
    style.textContent = SHADOW_STYLES;
    const card = env.doc.createElement('div');
    card.className = 'card';

    const header = env.doc.createElement('div');
    header.className = 'header';
    header.textContent = 'Botge';

    const button = env.doc.createElement('button');
    button.type = 'button';

    const statusEl = env.doc.createElement('p');
    statusEl.className = 'status';
    statusEl.setAttribute('role', 'status');
    statusEl.textContent = 'Checking server catalog…';

    const setButtonState = (text: string, disabled: boolean): void => {
      button.textContent = text;
      button.disabled = disabled;
    };
    const setStatus = (text: string, tone: 'neutral' | 'added' | 'error'): void => {
      statusEl.textContent = text;
      statusEl.className = tone === 'neutral' ? 'status' : `status ${tone}`;
    };
    const renderStatusState = (status: ContentEmoteStatus): void => {
      if (!status.configured) {
        setButtonState('Set up Botge', true);
        setStatus('Configure your Botge server URL in extension options.', 'neutral');
        return;
      }
      if (!status.signedIn) {
        setButtonState('Sign in required', true);
        setStatus('Sign in with Discord from the Botge extension popup.', 'neutral');
        return;
      }
      if (status.error !== null) {
        setButtonState('Unavailable', true);
        setStatus(status.error, 'error');
        return;
      }
      const guildLabel = status.guildName ?? 'server';
      if (status.inCatalog) {
        setButtonState(`In ${guildLabel}`, true);
        setStatus(`Already in ${guildLabel}.`, 'added');
        return;
      }
      if (!status.canManageEmotes) {
        setButtonState(`Add to ${guildLabel}`, true);
        setStatus(`You do not have permission to add emotes in ${guildLabel}.`, 'neutral');
        return;
      }
      setButtonState(`Add to ${guildLabel}`, false);
      setStatus('Ready to add to your active Botge server.', 'neutral');
    };

    setButtonState('Checking…', true);

    let activeGuildName = 'server';

    button.addEventListener('click', (): void => {
      if (button.disabled) {
        return;
      }
      setButtonState('Adding…', true);
      setStatus('Adding emote to Botge…', 'neutral');
      void env.sendMessage({ type: 'addEmote', emoteId }).then(
        (response: ExtensionResponse): void => {
          if (sequence !== refreshSequence) {
            return;
          }
          if (response.ok && response.type === 'addEmote') {
            setButtonState(`In ${activeGuildName}`, true);
            setStatus(response.result.message, 'added');
          } else {
            setButtonState(`Add to ${activeGuildName}`, false);
            setStatus(response.ok ? 'Unexpected extension response.' : response.message, 'error');
          }
        },
        (): void => {
          if (sequence !== refreshSequence) {
            return;
          }
          setButtonState(`Add to ${activeGuildName}`, false);
          setStatus('Could not reach the Botge extension.', 'error');
        }
      );
    });

    card.append(header, button, statusEl);
    shadow.append(style, card);
    env.doc.body.append(container);
    host = container;

    let response: ExtensionResponse;
    try {
      response = await env.sendMessage({ type: 'getContentStatus', emoteId });
    } catch {
      if (sequence === refreshSequence) {
        setButtonState('Unavailable', true);
        setStatus('Could not reach the Botge extension.', 'error');
      }
      return;
    }
    if (sequence !== refreshSequence) {
      return;
    }
    if (!response.ok || response.type !== 'getContentStatus') {
      setButtonState('Unavailable', true);
      setStatus(response.ok ? 'Unexpected extension response.' : response.message, 'error');
      return;
    }
    activeGuildName = response.status.guildName ?? 'server';
    renderStatusState(response.status);
  };

  const handleRouteEvent = (): void => {
    void syncRoute();
  };

  const handleVisibilityChange = (): void => {
    if (env.doc.visibilityState === 'visible' && currentEmoteId !== null) {
      void syncRoute(true);
    }
  };

  const unsubscribeInvalidation =
    env.subscribeInvalidation?.((): void => {
      if (currentEmoteId !== null) {
        void syncRoute(true);
      }
    }) ?? null;

  env.win.addEventListener('popstate', handleRouteEvent);
  env.doc.addEventListener('visibilitychange', handleVisibilityChange);
  const observer = new MutationObserver((): void => {
    if (
      env.win.location.href === lastHref
      && (currentEmoteId === null || host?.isConnected === true)
    ) {
      return;
    }
    void syncRoute();
  });
  for (const bodyNode of env.doc.querySelectorAll('body')) {
    observer.observe(bodyNode, { childList: true, subtree: true });
  }

  void syncRoute();

  return {
    refresh: async (): Promise<void> => syncRoute(false),
    dispose(): void {
      observer.disconnect();
      env.win.removeEventListener('popstate', handleRouteEvent);
      env.doc.removeEventListener('visibilitychange', handleVisibilityChange);
      unsubscribeInvalidation?.();
      removeHost();
      currentEmoteId = null;
    }
  };
}
