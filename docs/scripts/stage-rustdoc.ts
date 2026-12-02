import { cpSync, existsSync, mkdirSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { dirname, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const PRIMARY_CRATES: readonly string[] = ['botge', 'botge_app', 'botge_domain'] as const;
const IGNORED_DIRS = new Set(['implementors', 'src', 'static.files', 'trait.impl', 'type.impl']);

const scriptDir = dirname(fileURLToPath(import.meta.url));
const docsDir = resolve(scriptDir, '..');
const sourceDir = resolve(docsDir, '..', 'target', 'doc');
const targetDir = resolve(docsDir, 'dist', 'api', 'rust');

if (!existsSync(sourceDir)) {
  throw new Error(`Missing rustdoc output at ${sourceDir}. Run cargo doc first.`);
}

rmSync(targetDir, { recursive: true, force: true });
mkdirSync(targetDir, { recursive: true });
cpSync(sourceDir, targetDir, { recursive: true });

const crates = readdirSync(targetDir)
  .filter((name) => !IGNORED_DIRS.has(name) && existsSync(resolve(targetDir, name, 'index.html')))
  .sort((a, b) => {
    const aRank = PRIMARY_CRATES.indexOf(a);
    const bRank = PRIMARY_CRATES.indexOf(b);
    if (aRank !== -1 || bRank !== -1) {
      if (aRank === -1) return 1;
      if (bRank === -1) return -1;
      return aRank - bRank;
    }
    return a.localeCompare(b);
  });

if (crates.length === 0) {
  throw new Error(`No crate index.html found in ${targetDir}.`);
}

const listItems = crates
  .map((crate) => `        <li><a href="./${crate}/index.html"><code>${crate}</code></a></li>`)
  .join('\n');

const indexHtml = `<!doctype html>
<html lang="en">
  <head>
    <meta charset="utf-8" />
    <meta name="viewport" content="width=device-width, initial-scale=1" />
    <title>Botge Rust API Reference</title>
    <style>
      :root {
        color-scheme: light dark;
        font-family: system-ui, -apple-system, sans-serif;
      }
      body {
        max-width: 48rem;
        margin: 2.5rem auto;
        padding: 0 1.25rem;
        line-height: 1.6;
      }
      nav {
        display: flex;
        gap: 1rem;
        margin-bottom: 1.5rem;
      }
      ul {
        columns: 2;
        gap: 1.5rem;
        padding-left: 1.25rem;
      }
      a {
        color: #5865f2;
      }
    </style>
  </head>
  <body>
    <nav>
      <a href="/Botge/">← Botge Docs</a>
      <a href="/Botge/api/activity/">Activity API</a>
    </nav>
    <h1>Botge Rust Workspace API</h1>
    <p>Generated with <code>cargo doc --workspace --no-deps --locked</code>.</p>
    <ul>
${listItems}
    </ul>
  </body>
</html>
`;

writeFileSync(resolve(targetDir, 'index.html'), indexHtml, 'utf8');
