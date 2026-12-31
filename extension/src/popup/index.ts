/**
 * Chrome extension popup entry point.
 */

import './popup.scss';
import { sendExtensionMessage } from '../shared/runtime.ts';
import { whenWasmReady } from '../shared/wasm-core.ts';
import { mountPopupApp } from './app.ts';

whenWasmReady((): void => {
  void mountPopupApp({
    doc: document,
    sendMessage: sendExtensionMessage,
    openOptionsPage: (): void => {
      void chrome.runtime.openOptionsPage();
    },
    copyText: async (text: string): Promise<void> => navigator.clipboard.writeText(text)
  });
});
