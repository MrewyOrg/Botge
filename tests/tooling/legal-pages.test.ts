import { spawnSync } from 'node:child_process';
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

import { expect, test } from 'vitest';

const CHECK_TIMEOUT_MS = 30_000 as const;

const repoRoot = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const docsDirectory = resolve(repoRoot, 'docs');
const script = resolve(repoRoot, 'docs/scripts/check-legal-pages.ts');

const RAW_PAGES = [
  'TERMS.md',
  'PRIVACY.md',
  'APP_TERMS.md',
  'APP_PRIVACY.md',
  'ANDROID_TERMS.md',
  'ANDROID_PRIVACY.md',
  'WINDOWS_TERMS.md',
  'WINDOWS_PRIVACY.md'
] as const;

const SITE_PAGES = [
  'src/content/docs/legal/terms.md',
  'src/content/docs/legal/privacy.md',
  'src/content/docs/legal/app-terms.md',
  'src/content/docs/legal/app-privacy.md',
  'src/content/docs/legal/android-terms.md',
  'src/content/docs/legal/android-privacy.md',
  'src/content/docs/legal/windows-terms.md',
  'src/content/docs/legal/windows-privacy.md'
] as const;

type CommandResult = { readonly status: number; readonly stdout: string; readonly stderr: string };

function runLegal(directory: string, args: readonly string[] = []): CommandResult {
  const result = spawnSync(process.execPath, [script, '--directory', directory, ...args], {
    cwd: repoRoot,
    encoding: 'utf8'
  });
  return { status: result.status ?? 1, stdout: result.stdout, stderr: result.stderr };
}

function legalFixture(): string {
  const directory = mkdtempSync(join(tmpdir(), 'botge-legal-'));
  for (const relative of [...RAW_PAGES, ...SITE_PAGES]) {
    const target = join(directory, relative);
    mkdirSync(dirname(target), { recursive: true });
    cpSync(join(docsDirectory, relative), target);
  }
  return directory;
}

test('committed legal pages match the generator', { timeout: CHECK_TIMEOUT_MS }, () => {
  const result = runLegal(docsDirectory);
  expect(result.status).toBe(0);
  expect(result.stdout).toContain('Generated legal pages are up to date.');
});

test('a stale, missing, or extra legal page fails the check', { timeout: CHECK_TIMEOUT_MS }, () => {
  const directory = legalFixture();
  try {
    expect(runLegal(directory).status).toBe(0);

    const terms = join(directory, 'src/content/docs/legal/terms.md');
    writeFileSync(terms, 'stale\n', 'utf8');
    const stale = runLegal(directory);
    expect(stale.status).toBe(1);
    expect(stale.stderr).toContain('src/content/docs/legal/terms.md');

    rmSync(terms);
    expect(runLegal(directory).stderr).toContain('Missing generated page');

    mkdirSync(dirname(terms), { recursive: true });
    writeFileSync(terms, 'stale\n', 'utf8');
    writeFileSync(join(directory, 'src/content/docs/legal/extra.md'), '# Extra\n', 'utf8');
    writeFileSync(join(directory, 'NOTES.md'), '# Notes\n', 'utf8');
    const inventory = runLegal(directory).stderr;
    expect(inventory).toContain('extra.md');
    expect(inventory).toContain('docs/NOTES.md');
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
});

test(
  'writing the pages rewrites raw links and refreshes stale output',
  { timeout: CHECK_TIMEOUT_MS },
  () => {
    const directory = legalFixture();
    try {
      const rawTerms = join(directory, 'TERMS.md');
      const siteTerms = join(directory, 'src/content/docs/legal/terms.md');
      writeFileSync(
        rawTerms,
        `${readFileSync(rawTerms, 'utf8').trimEnd()}\n\nUnique generator sentence. See the [privacy notice](PRIVACY.md#data-received-and-stored), [MIT](../LICENSE.txt), [PRIVACY.md](PRIVACY.md), and the [hosting terms](TERMS.md).\n`,
        'utf8'
      );
      expect(runLegal(directory).status).toBe(1);

      const wrote = runLegal(directory, ['--write']);
      expect(wrote.status).toBe(0);
      expect(wrote.stdout).toContain('src/content/docs/legal/terms.md');
      const rendered = readFileSync(siteTerms, 'utf8');
      expect(rendered).toContain('Unique generator sentence.');
      expect(rendered).toContain(
        '[privacy notice](/Botge/legal/privacy/#data-received-and-stored)'
      );
      expect(rendered).toContain('[MIT](https://github.com/MrewyOrg/Botge/blob/main/LICENSE.txt)');
      expect(rendered).toContain('[Privacy Policy](/Botge/legal/privacy/)');
      expect(rendered).toContain('[hosting terms](/Botge/legal/terms/)');
      expect(rendered).not.toContain('(PRIVACY.md');
      expect(rendered).not.toContain('../LICENSE.txt');
      expect(rendered).not.toContain('# Terms of Service and hosting guidance');
      expect(runLegal(directory).status).toBe(0);

      writeFileSync(
        rawTerms,
        `${readFileSync(rawTerms, 'utf8').trimEnd()}\n\nSee [other](OTHER.md).\n`,
        'utf8'
      );
      const rejected = runLegal(directory, ['--write']);
      expect(rejected.status).not.toBe(0);
      expect(rejected.stderr).toContain('OTHER.md');
    } finally {
      rmSync(directory, { recursive: true, force: true });
    }
  }
);
