import type { Configuration } from 'lint-staged';

/** Builds the lint-staged command map for the target platform. */
export function createConfiguration(platform: NodeJS.Platform = process.platform): Configuration {
  const isWindows = platform === ('win32' as const);
  const venvBin = isWindows ? ('.venv/Scripts' as const) : ('.venv/bin' as const);
  const exe = isWindows ? ('.exe' as const) : ('' as const);
  const venvPython = `${venvBin}/python${exe}` as const;
  const botgeDev = `${venvBin}/botge-dev${exe}` as const;

  return {
    '*.ts': [
      'prettier --write',
      'eslint --flag unstable_native_nodejs_ts_config --concurrency=auto'
    ],
    '*.html': [
      'prettier --write',
      'eslint --flag unstable_native_nodejs_ts_config --concurrency=auto'
    ],
    '*.scss': ['prettier --write', 'stylelint --max-warnings 0'],
    '*.md': ['prettier --write', 'markdownlint-cli2'],
    // Format only the staged Rust files. rustfmt normally follows module declarations.
    '*.rs': ['rustfmt --config skip_children=true'],
    '*.go': 'gofmt -w',
    '*.py': [`${venvPython} -m ruff format`, `${venvPython} -m ruff check`],
    // The iOS tools are pinned in ios/Tools; run `botge-dev ios setup` once to link them.
    '*.swift': ['ios/Tools/bin/swiftformat', `${botgeDev} ios lint`],
    // `dotnet format` uses windows/.editorconfig. The WinUI projects do not compile on macOS.
    '*.cs': `${botgeDev} windows format`,
    '*.rego': 'regal lint',
    // lint-qsharp.ts takes the project directory, not individual `.qs` file paths.
    '*.qs': (): string => 'node quantum/lint-qsharp.ts',
    // chktex reads ./.chktexrc from the repository root on its own.
    '*.tex': 'chktex -eall -n22 -n30 -q',
    '*.lean': `${botgeDev} proofs scan-lean`,
    '!(*.ts|*.html|*.scss|*.md|*.rs|*.go|*.py|*.swift|*.cs|*.rego|*.qs|*.tex|*.lean|*.webp|*.png|*.pdf)':
      ['prettier --write --ignore-unknown']
  };
}

const configuration: Configuration = createConfiguration();

export default configuration;
