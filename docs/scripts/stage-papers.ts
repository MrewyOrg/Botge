import { copyFileSync, existsSync, mkdirSync, rmSync, writeFileSync } from 'node:fs';
import { dirname, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

type PaperSpec = {
  readonly id:
    | 'quantum'
    | 'quantum2'
    | 'chemistry'
    | 'analysis'
    | 'analysis-book'
    | 'analysis2'
    | 'analysis2-book'
    | 'analysis3'
    | 'analysis3-book'
    | 'theorem'
    | 'robotics'
    | 'orbital'
    | 'pqc';
  readonly title: string;
  readonly stem: string;
  readonly darkRel: string;
  readonly sourceUrl: string;
};

const LIGHT_DIR_ENV = 'BOTGE_LIGHT_PDF_DIR' as const;
const DEFAULT_LIGHT_DIR = 'tmp/papers-light' as const;
const REQUIRE_LIGHT_ENV = 'BOTGE_REQUIRE_LIGHT_PDFS' as const;
const ENABLED_FLAG = '1' as const;

const PAPERS: readonly PaperSpec[] = [
  {
    id: 'quantum',
    title: 'Quantum Emotes Specification',
    stem: 'botge-quantum',
    darkRel: 'quantum/docs/botge-quantum.pdf',
    sourceUrl: 'https://github.com/MrewyOrg/Botge/blob/main/quantum/docs/botge-quantum.tex'
  } as const,
  {
    id: 'quantum2',
    title: 'Quantum Book Two: Spectral, Phase-Space & Semiclassical Analysis Specification',
    stem: 'botge-quantum2',
    darkRel: 'quantum2/docs/botge-quantum2.pdf',
    sourceUrl: 'https://github.com/MrewyOrg/Botge/blob/main/quantum2/docs/botge-quantum2.tex'
  } as const,
  {
    id: 'chemistry',
    title: 'Organic Chemistry Emotes Specification',
    stem: 'botge-chemistry',
    darkRel: 'chemistry/docs/botge-chemistry.pdf',
    sourceUrl: 'https://github.com/MrewyOrg/Botge/blob/main/chemistry/docs/botge-chemistry.tex'
  } as const,
  {
    id: 'analysis',
    title: 'Analysis, Lattice Gauge Theory & 2D Yang–Mills Specification',
    stem: 'botge-analysis',
    darkRel: 'analysis/docs/botge-analysis.pdf',
    sourceUrl: 'https://github.com/MrewyOrg/Botge/blob/main/analysis/docs/botge-analysis.tex'
  } as const,
  {
    id: 'analysis-book',
    title: 'Analysis Book One: Explanatory Companion Monograph',
    stem: 'botge-analysis-book',
    darkRel: 'analysis/docs/botge-analysis-book.pdf',
    sourceUrl: 'https://github.com/MrewyOrg/Botge/blob/main/analysis/docs/botge-analysis-book.tex'
  } as const,
  {
    id: 'analysis2',
    title: 'Analysis Book Two: Modern Hodge–Dirac & de Rham Theory Specification',
    stem: 'botge-analysis2',
    darkRel: 'analysis2/docs/botge-analysis2.pdf',
    sourceUrl: 'https://github.com/MrewyOrg/Botge/blob/main/analysis2/docs/botge-analysis2.tex'
  } as const,
  {
    id: 'analysis2-book',
    title: 'Analysis Book Two: Explanatory Companion Monograph',
    stem: 'botge-analysis2-book',
    darkRel: 'analysis2/docs/botge-analysis2-book.pdf',
    sourceUrl: 'https://github.com/MrewyOrg/Botge/blob/main/analysis2/docs/botge-analysis2-book.tex'
  } as const,
  {
    id: 'analysis3',
    title:
      'Analysis Book Three: Modern Harmonic Analysis & Paradifferential Calculus Specification',
    stem: 'botge-analysis3',
    darkRel: 'analysis3/docs/botge-analysis3.pdf',
    sourceUrl: 'https://github.com/MrewyOrg/Botge/blob/main/analysis3/docs/botge-analysis3.tex'
  } as const,
  {
    id: 'analysis3-book',
    title: 'Analysis Book Three: Explanatory Companion Monograph',
    stem: 'botge-analysis3-book',
    darkRel: 'analysis3/docs/botge-analysis3-book.pdf',
    sourceUrl: 'https://github.com/MrewyOrg/Botge/blob/main/analysis3/docs/botge-analysis3-book.tex'
  } as const,
  {
    id: 'theorem',
    title: 'The Botge Theorem: Multi-Scale Compositing on the n-Torus',
    stem: 'botge-theorem',
    darkRel: 'theorem/docs/botge-theorem.pdf',
    sourceUrl: 'https://github.com/MrewyOrg/Botge/blob/main/theorem/docs/botge-theorem.tex'
  } as const,
  {
    id: 'robotics',
    title: 'Robotics Compose Arm Specification',
    stem: 'botge-robotics',
    darkRel: 'robotics/docs/botge-robotics.pdf',
    sourceUrl: 'https://github.com/MrewyOrg/Botge/blob/main/robotics/docs/botge-robotics.tex'
  } as const,
  {
    id: 'orbital',
    title: 'Orbital Three-Body Dynamics Specification',
    stem: 'botge-orbital',
    darkRel: 'orbital/docs/botge-orbital.pdf',
    sourceUrl: 'https://github.com/MrewyOrg/Botge/blob/main/orbital/docs/botge-orbital.tex'
  } as const,
  {
    id: 'pqc',
    title: 'Post-Quantum Control-Plane Cryptography Specification',
    stem: 'botge-pqc',
    darkRel: 'pqc/docs/botge-pqc.pdf',
    sourceUrl: 'https://github.com/MrewyOrg/Botge/blob/main/pqc/docs/botge-pqc.tex'
  } as const
] as const;

const scriptDir = dirname(fileURLToPath(import.meta.url));
const docsDir = resolve(scriptDir, '..');
const repoRoot = resolve(docsDir, '..');
const targetDir = resolve(docsDir, 'dist', 'papers');
const lightDir = resolve(repoRoot, process.env[LIGHT_DIR_ENV] ?? DEFAULT_LIGHT_DIR);
const requireLight = process.env[REQUIRE_LIGHT_ENV] === ENABLED_FLAG;

rmSync(targetDir, { recursive: true, force: true });
mkdirSync(targetDir, { recursive: true });

type StagedPaper = { readonly spec: PaperSpec; readonly hasLight: boolean };

const stagedPapers: StagedPaper[] = [];

for (const paper of PAPERS) {
  const darkSrc = resolve(repoRoot, paper.darkRel);
  if (!existsSync(darkSrc)) {
    throw new Error(`Missing compiled dark PDF at ${darkSrc}. Run botge-dev quality latex first.`);
  }
  copyFileSync(darkSrc, resolve(targetDir, `${paper.stem}.pdf`));

  const lightName = `${paper.stem}-light.pdf`;
  const lightSrc = resolve(lightDir, lightName);
  const hasLight = existsSync(lightSrc);
  if (hasLight) {
    copyFileSync(lightSrc, resolve(targetDir, lightName));
  } else if (requireLight) {
    throw new Error(
      `Missing compiled light PDF at ${lightSrc}. Run botge-dev quality latex --light-out first.`
    );
  }

  stagedPapers.push({ spec: paper, hasLight });
}

const listItems = stagedPapers
  .map(({ spec, hasLight }) => {
    const links: string[] = [
      `<a href="./${spec.stem}.pdf">Dark PDF</a>`,
      ...(hasLight ? [`<a href="./${spec.stem}-light.pdf">Light PDF</a>`] : []),
      `<a href="${spec.sourceUrl}">LaTeX source</a>`
    ];
    return `      <li><strong>${spec.title}</strong> (${links.join(' · ')})</li>`;
  })
  .join('\n');

const indexHtml = `<!doctype html>
<html lang="en">
  <head>
    <meta charset="utf-8" />
    <meta name="viewport" content="width=device-width, initial-scale=1" />
    <title>Botge Formal Specifications</title>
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
        padding-left: 1.25rem;
      }
      li {
        margin-bottom: 0.75rem;
      }
      a {
        color: #5865f2;
      }
    </style>
  </head>
  <body>
    <nav>
      <a href="/Botge/">← Botge Docs</a>
      <a href="/Botge/science/">Science Overview</a>
    </nav>
    <h1>Botge Formal Science Specifications</h1>
    <p>Deterministic dark-mode and light-mode PDF builds of the formal Botge LaTeX specifications.</p>
    <ul>
${listItems}
    </ul>
  </body>
</html>
`;

writeFileSync(resolve(targetDir, 'index.html'), indexHtml, 'utf8');
