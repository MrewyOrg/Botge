import type { Configuration } from 'lint-staged';

const CORE_PROJECT = 'windows/Botge.Core/Botge.Core.csproj' as const;
const CORE_TESTS_PROJECT = 'windows/Botge.Core.Tests/Botge.Core.Tests.csproj' as const;
const APP_PROJECT = 'windows/Botge.App/Botge.App.csproj' as const;
const APP_TESTS_PROJECT = 'windows/Botge.App.Tests/Botge.App.Tests.csproj' as const;

const csharpProject = (relative: string): string | null => {
  if (
    relative.startsWith('windows/Botge.App/')
    || relative.startsWith('windows/Botge.App.Tests/')
  ) {
    if (process.platform !== 'win32') {
      return null;
    }
    return relative.startsWith('windows/Botge.App.Tests/') ? APP_TESTS_PROJECT : APP_PROJECT;
  }
  if (relative.startsWith('windows/Botge.Core.Tests/')) {
    return CORE_TESTS_PROJECT;
  }
  if (relative.startsWith('windows/Botge.Core/')) {
    return CORE_PROJECT;
  }
  return null;
};

/** Maps a staged path to the project `dotnet format` can compile. WinUI projects need Windows. */
const formatCSharp = (files: readonly string[]): readonly string[] => {
  const included = new Map<string, string[]>();
  for (const file of files) {
    const normalized = file.replaceAll('\\', '/');
    const marker = normalized.lastIndexOf('/windows/');
    if (marker < 0) {
      continue;
    }
    const relative = normalized.slice(marker + 1);
    const project = csharpProject(relative);
    if (project === null) {
      continue;
    }
    const projectDirectory = project.slice(0, project.lastIndexOf('/'));
    const prefix = `${projectDirectory}/`;
    if (!relative.startsWith(prefix)) {
      continue;
    }
    const current = included.get(project) ?? [];
    current.push(relative.slice(prefix.length));
    included.set(project, current);
  }
  const commands: string[] = [];
  for (const [project, paths] of included) {
    commands.push(`dotnet format ${project} --include ${paths.join(' ')} --verbosity minimal`);
  }
  return commands;
};

const configuration: Configuration = {
  '*.ts': ['prettier --write', 'eslint --flag unstable_native_nodejs_ts_config --concurrency=auto'],
  '*.html': [
    'prettier --write',
    'eslint --flag unstable_native_nodejs_ts_config --concurrency=auto'
  ],
  '*.scss': ['prettier --write', 'stylelint --max-warnings 0'],
  '*.md': ['prettier --write', 'markdownlint-cli2'],
  // Format only the staged Rust files. rustfmt normally follows module declarations.
  '*.rs': ['rustfmt --config skip_children=true'],
  '*.go': 'gofmt -w',
  '*.py': ['.venv/bin/python -m ruff format', '.venv/bin/python -m ruff check'],
  // The iOS tools are pinned in ios/Tools; run `.venv/bin/botge-dev ios setup` once to link them.
  '*.swift': ['ios/Tools/bin/swiftformat', '.venv/bin/botge-dev ios lint'],
  // `dotnet format` uses windows/.editorconfig. The WinUI projects do not compile on macOS.
  '*.cs': formatCSharp,
  '*.rego': 'regal lint',
  // lint-qsharp.ts takes the project directory, not individual `.qs` file paths.
  '*.qs': (): string => 'node quantum/lint-qsharp.ts',
  // chktex reads ./.chktexrc from the repository root on its own.
  '*.tex': 'chktex -eall -n22 -n30 -q',
  '*.lean': '.venv/bin/botge-dev proofs scan-lean',
  '!(*.ts|*.html|*.scss|*.md|*.rs|*.go|*.py|*.swift|*.cs|*.rego|*.qs|*.tex|*.lean|*.webp|*.png|*.pdf)':
    ['prettier --write --ignore-unknown']
};

export default configuration;
