/**
 * Chrome extension options page entry point.
 */

import './options.scss';
import { sendExtensionMessage } from '../shared/runtime.ts';
import { whenWasmReady } from '../shared/wasm-core.ts';
import { mountOptionsApp } from './app.ts';

whenWasmReady((): void => {
  void mountOptionsApp({
    doc: document,
    sendMessage: sendExtensionMessage,
    requestHostPermission: async (originPattern: string): Promise<boolean> =>
      chrome.permissions.request({ origins: [originPattern] }),
    copyText: async (text: string): Promise<void> => navigator.clipboard.writeText(text)
  });
});
