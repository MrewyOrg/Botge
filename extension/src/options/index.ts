/**
 * Chrome extension options page entry point.
 */

import './options.scss';
import { mountOptionsApp } from './app.ts';
import { sendExtensionMessage } from '../shared/runtime.ts';

void mountOptionsApp({
  doc: document,
  sendMessage: sendExtensionMessage,
  requestHostPermission: async (originPattern: string): Promise<boolean> =>
    chrome.permissions.request({ origins: [originPattern] }),
  copyText: async (text: string): Promise<void> => navigator.clipboard.writeText(text)
});
