/**
 * Chrome MV3 background service worker entry point.
 */

import { BackgroundController, parseExtensionRequest } from './controller.ts';
import { createChromePorts } from './ports.ts';
import type { ExtensionRequest, ExtensionResponse } from '../shared/types.ts';

/**
 * Authorizes a validated runtime message based on Chrome's sender metadata.
 *
 * Extension pages (`popup.html`, `options.html`) may send any request. Content scripts running on
 * `https://7tv.app/*` may only query status or add an emote to the active guild (never supplying
 * a caller-controlled `guildId` or invoking auth/settings actions).
 *
 * @param request - Validated extension request payload.
 * @param sender - Chrome message sender metadata.
 * @param extensionId - Current extension runtime ID.
 * @param extensionOriginPrefix - URL prefix returned by `chrome.runtime.getURL('')`.
 * @returns `true` when the sender is permitted to invoke `request`.
 */
export function isAllowedSenderRequest(
  request: ExtensionRequest,
  sender: Readonly<{ id?: string; url?: string; tab?: object }>,
  extensionId: string,
  extensionOriginPrefix: string
): boolean {
  if (sender.id !== extensionId || typeof sender.url !== 'string') {
    return false;
  }
  // Extension pages (popup.html, options.html in a tab) share the chrome-extension://<id>/ origin.
  if (sender.url.startsWith(extensionOriginPrefix)) {
    return true;
  }
  if (sender.tab !== undefined && sender.url.startsWith('https://7tv.app/')) {
    return (
      request.type === 'getContentStatus'
      || (request.type === 'addEmote' && request.guildId === undefined)
    );
  }
  return false;
}

/**
 * Attaches the background message listener to the Chrome runtime.
 *
 * @param controller - Controller instance handling all extension requests.
 */
export function registerBackgroundListener(controller: Readonly<BackgroundController>): void {
  chrome.runtime.onMessage.addListener(
    (
      message: unknown,
      sender: Readonly<{ id?: string; url?: string; tab?: object }>,
      sendResponse: (response: ExtensionResponse) => void
    ): boolean => {
      const request = parseExtensionRequest(message);
      if (request === null) {
        sendResponse({ ok: false, kind: 'invalid_input', message: 'Invalid extension message.' });
        return false;
      }
      if (!isAllowedSenderRequest(request, sender, chrome.runtime.id, chrome.runtime.getURL(''))) {
        sendResponse({
          ok: false,
          kind: 'forbidden',
          message: 'Request not permitted from this page.'
        });
        return false;
      }
      void controller.handleMessage(request).then(sendResponse);
      return true;
    }
  );
}

registerBackgroundListener(new BackgroundController(createChromePorts()));
