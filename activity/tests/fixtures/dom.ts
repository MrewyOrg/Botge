/* Shared cached DOM fixture for jsdom Activity tests. */

import html from '../../index.html?raw';

let cachedBodyHtml: string | undefined;

/** Replaces `document.body.innerHTML` with a fresh copy of `activity/index.html`. */
export function resetActivityDocument(): void {
  cachedBodyHtml ??= new DOMParser().parseFromString(html, 'text/html').body.innerHTML;
  document.body.innerHTML = cachedBodyHtml;
}
