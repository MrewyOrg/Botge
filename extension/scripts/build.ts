import { copyFile, mkdir, readFile, writeFile } from 'node:fs/promises';
import { dirname, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

import { build } from 'vite';

import { buildManifest } from '../src/manifest.ts';

const EXTENSION_ROOT: string = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const REPO_ROOT: string = resolve(EXTENSION_ROOT, '..');
const DIST_DIR: string = resolve(EXTENSION_ROOT, 'dist');
const TARGET_BROWSER = 'chrome126' as const;

async function readRootVersion(): Promise<string> {
  const raw = await readFile(resolve(REPO_ROOT, 'package.json'), 'utf8');
  const parsed: unknown = JSON.parse(raw);
  if (
    typeof parsed === 'object'
    && parsed !== null
    && 'version' in parsed
    && typeof parsed.version === 'string'
    && parsed.version.length > 0
  ) {
    return parsed.version;
  }
  throw new Error('Root package.json is missing a valid version string.');
}

async function runBuild(): Promise<void> {
  const version = await readRootVersion();

  await build({
    configFile: false,
    root: EXTENSION_ROOT,
    base: './',
    build: {
      outDir: DIST_DIR,
      emptyOutDir: true,
      target: TARGET_BROWSER,
      rolldownOptions: {
        input: {
          popup: resolve(EXTENSION_ROOT, 'popup.html'),
          options: resolve(EXTENSION_ROOT, 'options.html')
        }
      }
    }
  });

  await build({
    configFile: false,
    root: EXTENSION_ROOT,
    build: {
      outDir: DIST_DIR,
      emptyOutDir: false,
      target: TARGET_BROWSER,
      lib: {
        entry: resolve(EXTENSION_ROOT, 'src/background/index.ts'),
        formats: ['es'] as const,
        fileName: (): string => 'background.js'
      },
      rolldownOptions: { output: { codeSplitting: false } }
    }
  });

  await build({
    configFile: false,
    root: EXTENSION_ROOT,
    build: {
      outDir: DIST_DIR,
      emptyOutDir: false,
      target: TARGET_BROWSER,
      lib: {
        entry: resolve(EXTENSION_ROOT, 'src/content/seventv.ts'),
        name: 'BotgeSevenTvContent',
        formats: ['iife'] as const,
        fileName: (): string => 'content-seventv.js'
      },
      rolldownOptions: { output: { codeSplitting: false } }
    }
  });

  const iconsDir = resolve(DIST_DIR, 'icons');
  await mkdir(iconsDir, { recursive: true });
  await copyFile(
    resolve(REPO_ROOT, 'activity/src/assets/botge-icon.png'),
    resolve(iconsDir, 'icon-128.png')
  );
  await copyFile(
    resolve(REPO_ROOT, 'crates/botge-client-wasm/pkg/botge_client_wasm_bg.wasm'),
    resolve(DIST_DIR, 'botge_client_wasm_bg.wasm')
  );
  await writeFile(
    resolve(DIST_DIR, 'manifest.json'),
    `${JSON.stringify(buildManifest(version), null, 2)}\n`,
    'utf8'
  );
}

await runBuild();
