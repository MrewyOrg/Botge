import { spawnSync } from 'node:child_process';
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

import { expect, test } from 'vitest';

import {
  legalPageDrift,
  runLegalCli,
  unexpectedLegalFiles,
  writeLegalPages
} from '../../docs/scripts/check-legal-pages.ts';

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

async function runCli(
  directory: string,
  extraArgs: readonly string[] = []
): Promise<CommandResult> {
  const out: string[] = [];
  const err: string[] = [];
  const status = await runLegalCli(['--directory', directory, ...extraArgs], {
    log(line): void {
      out.push(line);
    },
    error(line): void {
      err.push(line);
    }
  });
  return { status, stdout: out.join('\n'), stderr: err.join('\n') };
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

test('committed legal pages match the generator CLI', { timeout: CHECK_TIMEOUT_MS }, () => {
  const result = spawnSync(process.execPath, [script, '--directory', docsDirectory], {
    cwd: repoRoot,
    encoding: 'utf8'
  });
  expect(result.status).toBe(0);
  expect(result.stdout).toContain('Generated legal pages are up to date.');
});

test(
  'a stale, missing, or extra legal page fails the check',
  { timeout: CHECK_TIMEOUT_MS },
  async () => {
    const directory = legalFixture();
    try {
      expect(await runCli(directory)).toMatchObject({
        status: 0,
        stdout: 'Generated legal pages are up to date.'
      });

      const terms = join(directory, 'src/content/docs/legal/terms.md');
      writeFileSync(terms, Array.from({ length: 20 }, (_, i) => `stale ${String(i)}`).join('\n'));
      const stale = await runCli(directory);
      expect(stale.status).toBe(1);
      expect(stale.stderr).toContain('src/content/docs/legal/terms.md');
      expect(stale.stderr).toContain('  ...');

      rmSync(terms);
      expect((await legalPageDrift(directory)).join('\n')).toContain('Missing generated page');

      const rawTerms = join(directory, 'TERMS.md');
      const savedRawTerms = readFileSync(rawTerms, 'utf8');
      rmSync(rawTerms);
      expect(unexpectedLegalFiles(directory)).toContain('Missing raw legal file TERMS.md.');
      expect(await legalPageDrift(directory)).toContain('Missing raw legal file TERMS.md.');
      writeFileSync(rawTerms, savedRawTerms);

      mkdirSync(dirname(terms), { recursive: true });
      writeFileSync(terms, 'stale\n', 'utf8');
      writeFileSync(join(directory, 'src/content/docs/legal/extra.md'), '# Extra\n', 'utf8');
      writeFileSync(join(directory, 'NOTES.md'), '# Notes\n', 'utf8');
      const inventory = (await runCli(directory)).stderr;
      expect(inventory).toContain('extra.md');
      expect(inventory).toContain('docs/NOTES.md');

      rmSync(join(directory, 'src/content/docs/legal'), { recursive: true, force: true });
      expect(unexpectedLegalFiles(directory)).toContain('Missing docs/src/content/docs/legal.');
    } finally {
      rmSync(directory, { recursive: true, force: true });
    }
  }
);

test(
  'writing the pages rewrites raw links, refreshes stale output, and rejects bad raw markup',
  { timeout: CHECK_TIMEOUT_MS },
  async () => {
    const directory = legalFixture();
    try {
      const upToDate = await runCli(directory, ['--write']);
      expect(upToDate).toMatchObject({
        status: 0,
        stdout: 'Generated legal pages are up to date.'
      });

      const out: string[] = [];
      const err: string[] = [];
      expect(
        await runLegalCli([], {
          log(line): void {
            out.push(line);
          },
          error(line): void {
            err.push(line);
          }
        })
      ).toBe(0);
      expect(err).toEqual([]);
      expect(out.join('\n')).toContain('Generated legal pages are up to date.');

      const rawTerms = join(directory, 'TERMS.md');
      const siteTerms = join(directory, 'src/content/docs/legal/terms.md');
      writeFileSync(rawTerms, '# Short\n\nTiny.\n', 'utf8');
      writeFileSync(
        siteTerms,
        Array.from({ length: 14 }, (_, i) => `extra ${String(i)}`).join('\n'),
        'utf8'
      );
      expect((await legalPageDrift(directory)).join('\n')).toContain('  + ');
      writeFileSync(rawTerms, readFileSync(join(docsDirectory, 'TERMS.md'), 'utf8'), 'utf8');
      rmSync(siteTerms);
      expect(await writeLegalPages(directory)).toContain('src/content/docs/legal/terms.md');

      writeFileSync(
        rawTerms,
        `${readFileSync(rawTerms, 'utf8').trimEnd()}\n\nUnique generator sentence. See the [privacy notice](PRIVACY.md#data-received-and-stored), [MIT](../LICENSE.txt), [PRIVACY.md](PRIVACY.md), and the [hosting terms](TERMS.md).\n`,
        'utf8'
      );
      expect((await runCli(directory)).status).toBe(1);

      const wrote = await runCli(directory, ['--write']);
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
      expect(await writeLegalPages(directory)).toEqual([]);

      for (const [badContent, fragment] of [
        ['# Heading\r\n\r\nBody\r\n', 'CR line endings'],
        ['No heading\n\nBody\n', 'level-1 heading'],
        ['# Empty Heading\n\n   \n', 'no body'],
        ['# Heading\n\nSee [other](OTHER.md).\n', 'OTHER.md']
      ] as const) {
        writeFileSync(rawTerms, badContent, 'utf8');
        const drift = (await legalPageDrift(directory)).join('\n');
        expect(drift).toContain(fragment);
      }
      await expect(runCli(directory, ['--write'])).rejects.toThrow('OTHER.md');
    } finally {
      rmSync(directory, { recursive: true, force: true });
    }
  }
);
