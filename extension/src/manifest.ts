/**
 * Typed Chrome Manifest V3 builder for the Botge extension.
 */

export type ChromeManifestV3 = Readonly<{
  manifest_version: 3;
  name: string;
  description: string;
  version: string;
  permissions: readonly string[];
  host_permissions: readonly string[];
  optional_host_permissions: readonly string[];
  background: Readonly<{ service_worker: string; type: 'module' }>;
  content_scripts: readonly Readonly<{
    matches: readonly string[];
    js: readonly string[];
    run_at: 'document_idle';
  }>[];
  action: Readonly<{
    default_popup: string;
    default_title: string;
    default_icon: Readonly<Record<'128', string>>;
  }>;
  icons: Readonly<Record<'128', string>>;
  options_page: string;
  content_security_policy: Readonly<{ extension_pages: string }>;
}>;

const EXTENSION_NAME = 'Botge for Chrome' as const;
const EXTENSION_DESCRIPTION =
  'Browse your Discord server Botge catalog and add 7TV emotes directly from 7tv.app.' as const;
const ICON_PATH = 'icons/icon-128.png' as const;
const CSP_POLICY = "script-src 'self' 'wasm-unsafe-eval'; object-src 'none'" as const;

/**
 * Builds the least-privilege Chrome Manifest V3 descriptor for a given semver version string.
 *
 * @param version - Extension version sourced from the root package manifest.
 * @returns Immutable Chrome Manifest V3 JSON object.
 */
export function buildManifest(version: string): ChromeManifestV3 {
  return {
    manifest_version: 3,
    name: EXTENSION_NAME,
    description: EXTENSION_DESCRIPTION,
    version,
    permissions: ['identity', 'storage'] as const,
    host_permissions: [
      'https://discord.com/*',
      'https://7tv.io/*',
      'https://cdn.7tv.app/*'
    ] as const,
    optional_host_permissions: ['https://*/*', 'http://127.0.0.1/*', 'http://localhost/*'] as const,
    background: { service_worker: 'background.js', type: 'module' },
    content_scripts: [
      {
        matches: ['https://7tv.app/*'] as const,
        js: ['content-seventv.js'] as const,
        run_at: 'document_idle'
      }
    ] as const,
    action: {
      default_popup: 'popup.html',
      default_title: 'Botge Emotes',
      default_icon: { '128': ICON_PATH }
    },
    icons: { '128': ICON_PATH },
    options_page: 'options.html',
    content_security_policy: { extension_pages: CSP_POLICY }
  };
}
