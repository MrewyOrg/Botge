import { expect, test } from 'vitest';

import { buildManifest } from '../src/manifest.ts';

test('buildManifest emits a least-privilege Chrome MV3 manifest', () => {
  const manifest = buildManifest('7.6.1');
  expect(manifest.manifest_version).toBe(3);
  expect(manifest.version).toBe('7.6.1');
  expect(manifest.permissions).toEqual(['identity', 'storage']);
  expect(manifest.host_permissions).toEqual([
    'https://discord.com/*',
    'https://7tv.io/*',
    'https://cdn.7tv.app/*'
  ]);
  expect(manifest.host_permissions).not.toContain('<all_urls>');
  expect(manifest.optional_host_permissions).toEqual([
    'https://*/*',
    'http://127.0.0.1/*',
    'http://localhost/*'
  ]);
  expect(manifest.background).toEqual({ service_worker: 'background.js', type: 'module' });
  expect(manifest.content_scripts).toEqual([
    { matches: ['https://7tv.app/*'], js: ['content-seventv.js'], run_at: 'document_idle' }
  ]);
  expect(manifest.content_security_policy.extension_pages).toBe(
    "script-src 'self' 'wasm-unsafe-eval'; object-src 'none'"
  );
  expect(manifest.options_page).toBe('options.html');
  expect(manifest.action.default_popup).toBe('popup.html');
});
