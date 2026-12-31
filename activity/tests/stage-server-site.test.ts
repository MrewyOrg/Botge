import { mkdir, mkdtemp, readFile, rm, symlink, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { brotliDecompressSync, gunzipSync } from 'node:zlib';

import { expect, test } from 'vitest';

import { stageServerSite } from '../scripts/stage-server-site.ts';

async function createBuild(input: string, script: string): Promise<void> {
  await mkdir(join(input, '.vite'), { recursive: true });
  await mkdir(join(input, 'assets'), { recursive: true });
  await writeFile(
    join(input, '.vite/manifest.json'),
    JSON.stringify({
      'index.html': {
        file: script,
        dynamicImports: ['lazy'],
        assets: ['assets/core-abcdefgh.wasm']
      },
      'lazy': { file: 'assets/lazy-abcdefgh.js' }
    } as const)
  );
  await writeFile(
    join(input, 'index.html'),
    `<!-- staged --><p>Botge</p><script type="module" src="./${script}"></script>`
  );
  await writeFile(join(input, 'catalog.json'), '[]');
  await writeFile(join(input, script), 'export const original = true;');
  await writeFile(join(input, 'assets/lazy-abcdefgh.js'), 'export const lazy = true;');
  await writeFile(join(input, 'assets/core-abcdefgh.wasm'), 'wasm-bytes');
}

test('stages only approved files and removes stale URLs on replacement', async () => {
  const directory = await mkdtemp(join(tmpdir(), 'botge-stage-test-'));
  try {
    const input = join(directory, 'build');
    const output = join(directory, 'site');
    const oldScript = 'assets/app-abcdefgh.js' as const;
    const newScript = 'assets/app-87654321.js' as const;
    await createBuild(input, oldScript);
    for (const file of [
      '.env',
      '.assetsignore',
      '_headers',
      'catalog.json.gz',
      'assets/app-abcdefgh.js.map'
    ] as const) {
      await writeFile(join(input, file), 'private fixture');
    }
    const totals = await stageServerSite(input, output);
    expect(totals.identity).toBeGreaterThan(0);
    const original = await readFile(join(output, 'identity', oldScript));
    expect(gunzipSync(await readFile(join(output, 'gzip', oldScript)))).toEqual(original);
    expect(brotliDecompressSync(await readFile(join(output, 'br', oldScript)))).toEqual(original);
    const manifest = await readFile(join(output, 'manifest.json'), 'utf8');
    expect(manifest).toContain('"assets/core-abcdefgh.wasm":{"mime":"application/wasm"');
    for (const file of [
      '.env',
      '.assetsignore',
      '_headers',
      'catalog.json.gz',
      'assets/app-abcdefgh.js.map'
    ] as const) {
      expect(manifest).not.toContain(file);
    }

    await writeFile(
      join(input, 'index.html'),
      '<script src="./assets/missing-abcdefgh.js"></script>'
    );
    await expect(stageServerSite(input, output)).rejects.toThrow('unstaged asset');
    expect(await readFile(join(output, 'manifest.json'), 'utf8')).toBe(manifest);

    await createBuild(input, newScript);
    await rm(join(input, oldScript));
    await rm(join(input, 'assets/lazy-abcdefgh.js'));
    await expect(stageServerSite(input, output)).rejects.toThrow('lazy-abcdefgh.js');
    expect(await readFile(join(output, 'manifest.json'), 'utf8')).toBe(manifest);

    await createBuild(input, newScript);
    await stageServerSite(input, output);
    const replacement = await readFile(join(output, 'manifest.json'), 'utf8');
    expect(replacement).toContain(newScript);
    expect(replacement).not.toContain(oldScript);
    await expect(readFile(join(output, 'identity', oldScript))).rejects.toMatchObject({
      code: 'ENOENT'
    } as const);
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});

test('rejects invalid Vite manifests, unsafe HTML links, and build symlinks', async () => {
  const directory = await mkdtemp(join(tmpdir(), 'botge-stage-invalid-'));
  try {
    const input = join(directory, 'build');
    const output = join(directory, 'site');
    const script = 'assets/app-abcdefgh.js' as const;
    await createBuild(input, script);

    await writeFile(join(input, '.vite/manifest.json'), '{}');
    await expect(stageServerSite(input, output)).rejects.toThrow('no index.html entry');

    await writeFile(join(input, '.vite/manifest.json'), JSON.stringify({ 'index.html': 42 }));
    await expect(stageServerSite(input, output)).rejects.toThrow('Invalid entry in Vite manifest');

    await writeFile(
      join(input, '.vite/manifest.json'),
      JSON.stringify({ 'index.html': { file: script, css: [123] } })
    );
    await expect(stageServerSite(input, output)).rejects.toThrow(
      'Invalid references in Vite manifest'
    );

    await writeFile(
      join(input, '.vite/manifest.json'),
      JSON.stringify({ 'index.html': { file: 'assets/unfingerprinted.js' } })
    );
    await expect(stageServerSite(input, output)).rejects.toThrow('Unexpected Vite output');

    await writeFile(
      join(input, '.vite/manifest.json'),
      JSON.stringify({ 'index.html': { file: 'assets/app-abcdefgh.exe' } })
    );
    await expect(stageServerSite(input, output)).rejects.toThrow('Unexpected Vite output');

    await writeFile(
      join(input, '.vite/manifest.json'),
      JSON.stringify({ 'index.html': { file: script, imports: ['missing-chunk'] } })
    );
    await expect(stageServerSite(input, output)).rejects.toThrow('Missing Vite manifest entry');

    await createBuild(input, script);
    await writeFile(join(input, 'index.html'), '<base href="https://example.invalid/" />');
    await expect(stageServerSite(input, output)).rejects.toThrow('override the asset base');

    await writeFile(
      join(input, 'index.html'),
      '<link rel="stylesheet" href="https://cdn.example.invalid/style.css" />'
    );
    await expect(stageServerSite(input, output)).rejects.toThrow('unstaged asset');

    await createBuild(input, script);
    const linked = join(input, 'assets/linked-abcdefgh.js');
    await symlink(join(input, 'catalog.json'), linked);
    await writeFile(
      join(input, '.vite/manifest.json'),
      JSON.stringify({ 'index.html': { file: 'assets/linked-abcdefgh.js' } })
    );
    await writeFile(
      join(input, 'index.html'),
      '<script type="module" src="./assets/linked-abcdefgh.js"></script>'
    );
    await expect(stageServerSite(input, output)).rejects.toThrow('Symlink in build output');
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});
