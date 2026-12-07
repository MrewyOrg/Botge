import { readFileSync } from 'node:fs';
import { dirname, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

type LegalPair = { readonly label: string; readonly rawPath: string; readonly sitePath: string };

const scriptDir = dirname(fileURLToPath(import.meta.url));
const docsDir = resolve(scriptDir, '..');

const PAIRS: readonly LegalPair[] = [
  { label: 'Terms', rawPath: 'TERMS.md', sitePath: 'src/content/docs/legal/terms.md' },
  { label: 'Privacy', rawPath: 'PRIVACY.md', sitePath: 'src/content/docs/legal/privacy.md' },
  { label: 'App terms', rawPath: 'APP_TERMS.md', sitePath: 'src/content/docs/legal/app-terms.md' },
  {
    label: 'App privacy',
    rawPath: 'APP_PRIVACY.md',
    sitePath: 'src/content/docs/legal/app-privacy.md'
  },
  {
    label: 'Android app terms',
    rawPath: 'ANDROID_TERMS.md',
    sitePath: 'src/content/docs/legal/android-terms.md'
  },
  {
    label: 'Android app privacy',
    rawPath: 'ANDROID_PRIVACY.md',
    sitePath: 'src/content/docs/legal/android-privacy.md'
  },
  {
    label: 'Windows app terms',
    rawPath: 'WINDOWS_TERMS.md',
    sitePath: 'src/content/docs/legal/windows-terms.md'
  },
  {
    label: 'Windows app privacy',
    rawPath: 'WINDOWS_PRIVACY.md',
    sitePath: 'src/content/docs/legal/windows-privacy.md'
  }
];

function normalizeShared(content: string): string {
  return content
    .replaceAll('[privacy notice](PRIVACY.md)', '[privacy notice](/Botge/legal/privacy/)')
    .replaceAll(
      '[privacy notice](PRIVACY.md#data-received-and-stored)',
      '[privacy notice](/Botge/legal/privacy/#data-received-and-stored)'
    )
    .replaceAll('[PRIVACY.md](PRIVACY.md)', '[Privacy Policy](/Botge/legal/privacy/)')
    .replaceAll('[hosting terms](TERMS.md)', '[hosting terms](/Botge/legal/terms/)')
    .replaceAll(
      '[MIT](../LICENSE.txt)',
      '[MIT](https://github.com/MrewyOrg/Botge/blob/main/LICENSE.txt)'
    )
    .replace(/\s+/gu, ' ')
    .trim();
}

function normalizeRaw(content: string): string {
  const withoutTitle = content.replace(/^# [^\n]+\n+/u, '');
  return normalizeShared(withoutTitle);
}

function normalizeSite(content: string): string {
  const withoutFrontmatter = content.replace(/^---\n[\s\S]*?\n---\n+/u, '');
  return normalizeShared(withoutFrontmatter);
}

let failures = 0;

for (const pair of PAIRS) {
  const raw = normalizeRaw(readFileSync(resolve(docsDir, pair.rawPath), 'utf8'));
  const site = normalizeSite(readFileSync(resolve(docsDir, pair.sitePath), 'utf8'));

  if (raw !== site) {
    failures += 1;
    let firstDiff = 0;
    while (
      firstDiff < raw.length
      && firstDiff < site.length
      && raw[firstDiff] === site[firstDiff]
    ) {
      firstDiff += 1;
    }
    const rawSnippet = raw.slice(Math.max(0, firstDiff - 40), firstDiff + 80);
    const siteSnippet = site.slice(Math.max(0, firstDiff - 40), firstDiff + 80);
    console.error(
      `${pair.label} mismatch between ${pair.rawPath} and ${pair.sitePath} at char ${firstDiff}:\n`
        + `  raw : ${rawSnippet}\n`
        + `  site: ${siteSnippet}`
    );
  }
}

if (failures > 0) {
  process.exitCode = 1;
} else {
  console.log('Legal docs parity check passed.');
}
