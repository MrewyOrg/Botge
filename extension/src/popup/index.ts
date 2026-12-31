/**
 * Chrome extension popup entry point.
 */

import './popup.scss';
import { mountPopupApp } from './app.ts';
import { sendExtensionMessage } from '../shared/runtime.ts';

void mountPopupApp({
  doc: document,
  sendMessage: sendExtensionMessage,
  openOptionsPage: (): void => {
    void chrome.runtime.openOptionsPage();
  },
  copyText: async (text: string): Promise<void> => navigator.clipboard.writeText(text)
});
