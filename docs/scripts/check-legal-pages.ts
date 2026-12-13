import { existsSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, resolve } from 'node:path';
import { parseArgs } from 'node:util';
import { fileURLToPath } from 'node:url';

import { format, type Options, resolveConfig } from 'prettier';

/**
 * Starlight chrome for one legal document. The prose lives in `docs/<rawPath>`; this record
 * only supplies the page title, description, and sidebar order.
 */
type LegalPage = {
  readonly label: string;
  readonly rawPath: string;
  readonly sitePath: string;
  readonly title: string;
  readonly description: string;
  readonly order: number;
};

const LEGAL_PAGES = [
  {
    label: 'Terms',
    rawPath: 'TERMS.md',
    sitePath: 'src/content/docs/legal/terms.md',
    title: 'Terms of Service',
    description: 'Terms of Service and hosting guidance for Botge deployments.',
    order: 2
  },
  {
    label: 'Privacy',
    rawPath: 'PRIVACY.md',
    sitePath: 'src/content/docs/legal/privacy.md',
    title: 'Privacy Policy',
    description: 'Privacy Policy and deployment notice for Botge instances.',
    order: 3
  },
  {
    label: 'App terms',
    rawPath: 'APP_TERMS.md',
    sitePath: 'src/content/docs/legal/app-terms.md',
    title: 'App Terms of Service',
    description: 'Terms of Service for the Botge app for iPhone and Mac.',
    order: 4
  },
  {
    label: 'App privacy',
    rawPath: 'APP_PRIVACY.md',
    sitePath: 'src/content/docs/legal/app-privacy.md',
    title: 'App Privacy Policy',
    description: 'Privacy Policy for the Botge app for iPhone and Mac.',
    order: 5
  },
  {
    label: 'Android app terms',
    rawPath: 'ANDROID_TERMS.md',
    sitePath: 'src/content/docs/legal/android-terms.md',
    title: 'Android App Terms of Service',
    description: 'Terms of Service for the Botge app for Android.',
    order: 6
  },
  {
    label: 'Android app privacy',
    rawPath: 'ANDROID_PRIVACY.md',
    sitePath: 'src/content/docs/legal/android-privacy.md',
    title: 'Android App Privacy Policy',
    description: 'Privacy Policy for the Botge app for Android.',
    order: 7
  },
  {
    label: 'Windows app terms',
    rawPath: 'WINDOWS_TERMS.md',
    sitePath: 'src/content/docs/legal/windows-terms.md',
    title: 'Windows App Terms of Service',
    description: 'Terms of Service for the Botge app for Windows.',
    order: 8
  },
  {
    label: 'Windows app privacy',
    rawPath: 'WINDOWS_PRIVACY.md',
    sitePath: 'src/content/docs/legal/windows-privacy.md',
    title: 'Windows App Privacy Policy',
    description: 'Privacy Policy for the Botge app for Windows.',
    order: 9
  }
] as const satisfies readonly LegalPage[];

const SITE_INDEX = 'src/content/docs/legal/index.md' as const;
const DIFF_LIMIT = 12 as const;

/** Longer patterns first so a fragment link is not rewritten by its prefix. */
const LINK_REPLACEMENTS = [
  [
    '[privacy notice](PRIVACY.md#data-received-and-stored)',
    '[privacy notice](/Botge/legal/privacy/#data-received-and-stored)'
  ],
  ['[privacy notice](PRIVACY.md)', '[privacy notice](/Botge/legal/privacy/)'],
  ['[PRIVACY.md](PRIVACY.md)', '[Privacy Policy](/Botge/legal/privacy/)'],
  ['[hosting terms](TERMS.md)', '[hosting terms](/Botge/legal/terms/)'],
  ['[MIT](../LICENSE.txt)', '[MIT](https://github.com/MrewyOrg/Botge/blob/main/LICENSE.txt)']
] as const satisfies readonly (readonly [string, string])[];

const RAW_HEADING = /^# [^\n]+\n\n/u;

const scriptDir = dirname(fileURLToPath(import.meta.url));
const docsDir = resolve(scriptDir, '..');
const repoRoot = resolve(docsDir, '..');

function compareNames(left: string, right: string): number {
  if (left < right) {
    return -1;
  }
  if (left > right) {
    return 1;
  }
  return 0;
}

function markdownNames(directory: string): readonly string[] {
  return readdirSync(directory)
    .filter((name) => name.endsWith('.md'))
    .sort(compareNames);
}

function isSiteLink(target: string): boolean {
  return (
    target.startsWith('https://')
    || target.startsWith('http://')
    || target.startsWith('mailto:')
    || target.startsWith('/')
    || target.startsWith('#')
  );
}

function assertPlainYaml(value: string, field: string): void {
  if (/[:#'"\n]/u.test(value)) {
    throw new Error(
      `${field} must stay a plain YAML scalar so the generated frontmatter is stable.`
    );
  }
}

function legalBody(raw: string, label: string): string {
  if (raw.includes('\r')) {
    throw new Error(`${label} uses CR line endings. Keep the raw legal file LF.`);
  }
  const heading = RAW_HEADING.exec(raw);
  if (heading === null) {
    throw new Error(`${label} must start with a level-1 heading and a blank line.`);
  }
  const body = raw.slice(heading[0].length);
  if (body.trim() === '') {
    throw new Error(`${label} has no body after its heading.`);
  }
  return body;
}

function rewriteLegalLinks(body: string, label: string): string {
  let rewritten = body;
  for (const [from, to] of LINK_REPLACEMENTS) {
    rewritten = rewritten.replaceAll(from, to);
  }
  for (const match of rewritten.matchAll(/\]\((?<target>[^)]+)\)/gu)) {
    const target = match.groups?.['target'];
    if (target === undefined) {
      throw new Error(`${label} has a link the generator could not parse.`);
    }
    if (!isSiteLink(target)) {
      throw new Error(
        `${label} still links to ${target}. Add a site rewrite; raw files are not published as site URLs.`
      );
    }
  }
  return rewritten;
}

function frontmatter(page: LegalPage): string {
  assertPlainYaml(page.title, `${page.label} title`);
  assertPlainYaml(page.description, `${page.label} description`);
  return [
    '---',
    `title: ${page.title}`,
    `description: ${page.description}`,
    'sidebar:',
    `  order: ${String(page.order)}`,
    '---',
    '',
    ''
  ].join('\n');
}

let markdownFormat: Promise<Options> | undefined;

async function markdownOptions(): Promise<Options> {
  markdownFormat ??= (async (): Promise<Options> => {
    const configPath = resolve(repoRoot, 'prettier.config.ts');
    const resolved = await resolveConfig(configPath, { config: configPath });
    if (resolved === null) {
      return {};
    }
    return resolved;
  })();
  return markdownFormat;
}

async function formatMarkdown(source: string, sitePath: string): Promise<string> {
  const options = await markdownOptions();
  return format(source, { ...options, filepath: resolve(repoRoot, 'docs', sitePath) });
}

/** Build the committed Starlight page for one raw legal document. */
async function generatedLegalPage(raw: string, page: LegalPage): Promise<string> {
  const body = rewriteLegalLinks(legalBody(raw, page.label), page.label);
  return formatMarkdown(`${frontmatter(page)}${body}`, page.sitePath);
}

/** Reports raw/generated legal document mismatches. */
export function unexpectedLegalFiles(directory: string): readonly string[] {
  const rawExpected: ReadonlySet<string> = new Set(LEGAL_PAGES.map((page) => page.rawPath));
  const siteExpected: ReadonlySet<string> = new Set(LEGAL_PAGES.map((page) => page.sitePath));
  const failures: string[] = [];
  for (const name of markdownNames(directory)) {
    if (!rawExpected.has(name)) {
      failures.push(`docs/${name} is not a legal source. Add it to LEGAL_PAGES or move it.`);
    }
  }
  for (const page of LEGAL_PAGES) {
    if (!existsSync(resolve(directory, page.rawPath))) {
      failures.push(`Missing raw legal file ${page.rawPath}.`);
    }
  }
  const legalDir = resolve(directory, 'src/content/docs/legal');
  if (!existsSync(legalDir)) {
    failures.push('Missing docs/src/content/docs/legal.');
    return failures;
  }
  for (const name of markdownNames(legalDir)) {
    const relative = `src/content/docs/legal/${name}`;
    if (relative !== SITE_INDEX && !siteExpected.has(relative)) {
      failures.push(`${relative} is not generated from docs/*.md.`);
    }
  }
  return failures;
}

function driftMessage(path: string, committed: string, generated: string): string {
  const committedLines = committed.split('\n');
  const generatedLines = generated.split('\n');
  const count = Math.max(committedLines.length, generatedLines.length);
  const lines: string[] = [];
  for (let index = 0; index < count; index += 1) {
    const current = committedLines[index];
    const next = generatedLines[index];
    if (current === next) {
      continue;
    }
    if (lines.length >= DIFF_LIMIT) {
      lines.push('  ...');
      break;
    }
    lines.push(`  line ${String(index + 1)}`);
    lines.push(`  - ${current ?? ''}`);
    lines.push(`  + ${next ?? ''}`);
  }
  return `${path} does not match the page generated from docs/*.md:\n${lines.join('\n')}`;
}

/** Differences between committed site pages and the generator. Empty means up to date. */
export async function legalPageDrift(directory: string): Promise<readonly string[]> {
  const failures = [...unexpectedLegalFiles(directory)];
  for (const page of LEGAL_PAGES) {
    const rawPath = resolve(directory, page.rawPath);
    const sitePath = resolve(directory, page.sitePath);
    if (!existsSync(rawPath)) {
      continue;
    }
    if (!existsSync(sitePath)) {
      failures.push(`Missing generated page ${page.sitePath}.`);
      continue;
    }
    let generated: string;
    try {
      generated = await generatedLegalPage(readFileSync(rawPath, 'utf8'), page);
    } catch (error: unknown) {
      failures.push(error instanceof Error ? error.message : 'Unknown legal generation error.');
      continue;
    }
    const committed = readFileSync(sitePath, 'utf8');
    if (committed !== generated) {
      failures.push(driftMessage(page.sitePath, committed, generated));
    }
  }
  return failures;
}

/** Reads a UTF-8 file, or returns `null` when it does not exist, without a separate existence check. */
function readIfPresent(path: string): string | null {
  try {
    return readFileSync(path, 'utf8');
  } catch (error) {
    if (error instanceof Error && 'code' in error && error.code === 'ENOENT') {
      return null;
    }
    throw error;
  }
}

/** Regenerates stale or missing legal pages inside `directory` and returns updated site paths. */
export async function writeLegalPages(directory: string): Promise<readonly string[]> {
  const written: string[] = [];
  for (const page of LEGAL_PAGES) {
    const generated = await generatedLegalPage(
      readFileSync(resolve(directory, page.rawPath), 'utf8'),
      page
    );
    const sitePath = resolve(directory, page.sitePath);
    if (readIfPresent(sitePath) !== generated) {
      writeFileSync(sitePath, generated);
      written.push(page.sitePath);
    }
  }
  return written;
}

function runningAsScript(): boolean {
  const [, entry] = process.argv;
  if (entry === undefined) {
    return false;
  }
  return resolve(entry) === fileURLToPath(import.meta.url);
}

/** Output callbacks used by `runLegalCli`. */
export type LegalCliIo = Readonly<{ log: (line: string) => void; error: (line: string) => void }>;

/** Runs the legal page check or rewrite command and returns an exit status code. */
export async function runLegalCli(
  args: readonly string[],
  io: LegalCliIo = console
): Promise<number> {
  const { values } = parseArgs({
    args,
    options: { directory: { type: 'string' }, write: { type: 'boolean', default: false } },
    strict: true
  });
  const directory = values.directory ?? docsDir;
  const inventory = unexpectedLegalFiles(directory);
  if (inventory.length > 0) {
    io.error(inventory.join('\n'));
    return 1;
  }
  if (values.write) {
    const written = await writeLegalPages(directory);
    io.log(
      written.length === 0 ?
        'Generated legal pages are up to date.'
      : `Wrote ${written.join(', ')}.`
    );
    return 0;
  }
  const drift = await legalPageDrift(directory);
  if (drift.length > 0) {
    io.error(drift.join('\n\n'));
    io.error('Run npm run generate:legal -w docs and commit the generated pages.');
    return 1;
  }
  io.log('Generated legal pages are up to date.');
  return 0;
}

async function main(): Promise<void> {
  const code = await runLegalCli(process.argv.slice(2));
  if (code !== 0) {
    process.exitCode = code;
  }
}

if (runningAsScript()) {
  await main();
}
