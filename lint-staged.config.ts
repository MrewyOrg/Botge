import type { Configuration } from 'lint-staged';

const IS_WINDOWS = process.platform === 'win32';
const VENV_BIN = IS_WINDOWS ? ('.venv/Scripts' as const) : ('.venv/bin' as const);
const EXE = IS_WINDOWS ? ('.exe' as const) : ('' as const);
const VENV_PYTHON = `${VENV_BIN}/python${EXE}` as const;
const BOTGE_DEV = `${VENV_BIN}/botge-dev${EXE}` as const;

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
  '*.py': [`${VENV_PYTHON} -m ruff format`, `${VENV_PYTHON} -m ruff check`],
  // The iOS tools are pinned in ios/Tools; run `botge-dev ios setup` once to link them.
  '*.swift': ['ios/Tools/bin/swiftformat', `${BOTGE_DEV} ios lint`],
  // `dotnet format` uses windows/.editorconfig. The WinUI projects do not compile on macOS.
  '*.cs': `${BOTGE_DEV} windows format`,
  '*.rego': 'regal lint',
  // lint-qsharp.ts takes the project directory, not individual `.qs` file paths.
  '*.qs': (): string => 'node quantum/lint-qsharp.ts',
  // chktex reads ./.chktexrc from the repository root on its own.
  '*.tex': 'chktex -eall -n22 -n30 -q',
  '*.lean': `${BOTGE_DEV} proofs scan-lean`,
  '!(*.ts|*.html|*.scss|*.md|*.rs|*.go|*.py|*.swift|*.cs|*.rego|*.qs|*.tex|*.lean|*.webp|*.png|*.pdf)':
    ['prettier --write --ignore-unknown']
};

export default configuration;
