# Botge Chrome Extension

Manifest V3 Chrome extension for browsing your Discord server's Botge emote catalog, searching 7TV
public discovery, and adding emotes directly from `https://7tv.app/emotes/<id>`.

## Real login setup (Chrome)

1. Build the unpacked extension:

   ```bash
   npm run build -w extension
   ```

2. Open `chrome://extensions`, enable **Developer mode**, click **Load unpacked**, and select
   `extension/dist`.
3. Open the extension's **Settings** page (from the popup or extension details).
4. Copy the displayed **Discord OAuth2 Redirect URI**
   (`https://<extension-id>.chromiumapp.org/callback`) and add it under **Discord Developer Portal →
   OAuth2 → Redirects** for your Botge application.
5. Make sure your Botge server has `BOTGE_APP_API=true` enabled.
6. Enter your Botge server URL (for example `https://botge.example.com`) and Discord Application ID,
   click **Save settings** (approve the host-permission prompt for your server origin), then click
   **Sign in with Discord**.

Authentication uses Discord OAuth2 PKCE (`S256`, `scope=identify`, no `client_secret`) via
`chrome.identity.launchWebAuthFlow`. Bearer tokens remain strictly in the background service worker
and `chrome.storage.local`; the `7tv.app` content script never accesses tokens directly.

## Checks & tests

- Build & HTML validation: `npm run check:markup -w extension`
- Unit, jsdom, and contract fixture tests (90% per-file V8 coverage):
  `npm run test:coverage -w extension`
- Real headless-Chromium MV3 E2E tests:

  ```bash
  npx playwright-core install chromium
  npm run test:e2e -w extension
  ```
