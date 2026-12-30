/**
 * Content-script entry point injected into `https://7tv.app/*`.
 */

import { mountSevenTvIntegration } from './seventv-mount.ts';
import { sendExtensionMessage } from '../shared/runtime.ts';

/**
 * Subscribes to `chrome.storage.onChanged` for Botge auth/settings updates.
 *
 * @param onInvalidate - Callback invoked when settings or tokens change in local storage.
 * @returns Cleanup callback removing the listener.
 */
export function subscribeStorageInvalidation(onInvalidate: () => void): () => void {
  const listener = (changes: Readonly<Record<string, unknown>>, areaName: string): void => {
    if (
      areaName === 'local'
      && (Object.hasOwn(changes, 'botge_settings') || Object.hasOwn(changes, 'botge_tokens'))
    ) {
      onInvalidate();
    }
  };
  chrome.storage.onChanged.addListener(listener);
  return (): void => {
    chrome.storage.onChanged.removeListener(listener);
  };
}

mountSevenTvIntegration({
  doc: document,
  win: window,
  sendMessage: sendExtensionMessage,
  subscribeInvalidation: subscribeStorageInvalidation
});
