import { expect, test } from 'vitest';

import commitlint from '../../commitlint.config.ts';
import staged, { createConfiguration } from '../../lint-staged.config.ts';
import formatting from '../../prettier.config.ts';
import styles from '../../stylelint.config.ts';

test('commit messages require a meaningful subject and warn on style', () => {
  expect(commitlint.rules).toMatchObject({
    'scope-empty': [1, 'never'],
    'subject-case': [1, 'never', ['sentence-case', 'start-case', 'pascal-case', 'upper-case']],
    'body-max-line-length': [1, 'always', 100],
    'footer-max-line-length': [1, 'always', 100],
    'subject-min-length': [2, 'always', 3],
    'header-max-length': [2, 'always', 100]
  });
});

test('commit checks skip only Dependabot commits and listed merged commits', () => {
  const [ignore] = commitlint.ignores ?? [];
  const body = `chore(deps): bump a pinned workflow\n\nUpdates it from ${'a'.repeat(40)} to ${'b'.repeat(40)}`;
  expect(ignore?.(`${body}\n\nSigned-off-by: dependabot[bot] <support@github.com>`)).toBe(true);
  expect(
    ignore?.(
      'chore(deps): bump the docker-images group across 2 directories with 5 updates (#294)\n\nBumps the docker-images group with 2 updates.'
    )
  ).toBe(true);
  expect(
    ignore?.(
      'chore(deps-dev): bump the npm-dependencies group across 1 directory with 5 updates (#292)\n\nBumps the npm-dependencies group with 5 updates.'
    )
  ).toBe(true);
  expect(
    ignore?.(
      'Bump the nuget-dependencies group with 4 updates (#357)\n\nUpdated\n[coverlet.collector](https://github.com/coverlet-coverage/coverlet) from 6.0.4 to 10.1.1.'
    )
  ).toBe(true);
  expect(
    ignore?.(
      'Bump the nuget-dependencies group with 4 updates (#357)\n\nUpdated [coverlet.collector](https://github.com/coverlet-coverage/coverlet) from 6.0.4 to 10.1.1.'
    )
  ).toBe(true);
  expect(
    ignore?.('Bump the nuget-dependencies group with 4 updates (#357)\n\nManual update.')
  ).toBe(false);
  expect(ignore?.(`${body}\n\nSigned-off-by: Someone <someone@example.com>`)).toBe(false);
  expect(ignore?.(`${body} dependabot[bot]`)).toBe(false);
  expect(ignore?.('chore(deps): bump dependencies\n\nManual update.')).toBe(false);
  expect(
    ignore?.(
      'ci(rust): run the test suite on the stable production toolchain (#314)\n\nBody\nfunctions: pass.'
    )
  ).toBe(true);
  expect(ignore?.('ci(rust): run the test suite on the stable production toolchain')).toBe(false);
  expect(
    ignore?.(
      'chore(release): bump Botge to 7.3.0, sync main, and refresh docs (#358)\n\n## Summary\n- item'
    )
  ).toBe(true);
  expect(ignore?.('chore(release): bump Botge to 7.3.0, sync main, and refresh docs')).toBe(false);
  expect(
    ignore?.(
      'chore(proofs): harden Lean and LaTeX checks, add 5-kernel verification, and refresh science docs (#409)\n\n## Summary\n- item'
    )
  ).toBe(true);
  expect(
    ignore?.(
      'chore(proofs): harden Lean and LaTeX checks, add 5-kernel verification, and refresh science docs'
    )
  ).toBe(false);
  expect(
    ignore?.(
      'feat(quantum): add Part II Talbot revivals, metaplectic proofs, and /quantum-emote subcommands (#437)\n\n## Summary\n- item'
    )
  ).toBe(true);
  expect(
    ignore?.(
      'feat(quantum): add Part II Talbot revivals, metaplectic proofs, and /quantum-emote subcommands'
    )
  ).toBe(false);
});

test('staged Rust and Go format only the selected files', () => {
  expect(staged).toMatchObject({
    '*.rs': ['rustfmt --config skip_children=true'],
    '*.ts': expect.arrayContaining(['prettier --write']) as unknown,
    '*.go': 'gofmt -w',
    '!(*.ts|*.html|*.scss|*.md|*.rs|*.go|*.py|*.swift|*.cs|*.rego|*.qs|*.tex|*.lean|*.webp|*.png|*.pdf)':
      expect.arrayContaining(['prettier --write --ignore-unknown']) as unknown
  });
});

test('staged Rego, Q#, LaTeX, and Lean files run their dedicated checks', () => {
  expect(staged).toMatchObject({
    '*.rego': 'regal lint',
    '*.tex': 'chktex -eall -n22 -n30 -q',
    '*.lean': '.venv/bin/botge-dev proofs scan-lean'
  });
  expect(typeof staged).toBe('object');
  if (typeof staged !== 'function') {
    const qsharpTask = staged['*.qs'];
    expect(typeof qsharpTask).toBe('function');
    if (typeof qsharpTask === 'function') {
      expect(qsharpTask(['quantum/src/BotgeQuantum.qs'])).toBe('node quantum/lint-qsharp.ts');
    }
  }
});

test('staged C# is formatted through the Windows CLI helper', () => {
  expect(staged).toMatchObject({ '*.cs': '.venv/bin/botge-dev windows format' });
});

test('lint-staged resolves Windows and POSIX virtualenv tool paths', () => {
  expect(createConfiguration('win32')).toMatchObject({
    '*.py': ['.venv/Scripts/python.exe -m ruff format', '.venv/Scripts/python.exe -m ruff check'],
    '*.swift': ['ios/Tools/bin/swiftformat', '.venv/Scripts/botge-dev.exe ios lint'],
    '*.cs': '.venv/Scripts/botge-dev.exe windows format',
    '*.lean': '.venv/Scripts/botge-dev.exe proofs scan-lean'
  });
  expect(createConfiguration('linux')).toMatchObject({
    '*.py': ['.venv/bin/python -m ruff format', '.venv/bin/python -m ruff check'],
    '*.swift': ['ios/Tools/bin/swiftformat', '.venv/bin/botge-dev ios lint'],
    '*.cs': '.venv/bin/botge-dev windows format',
    '*.lean': '.venv/bin/botge-dev proofs scan-lean'
  });
});

test('staged Swift is formatted and linted with the pinned iOS tools', () => {
  expect(staged).toMatchObject({
    '*.swift': ['ios/Tools/bin/swiftformat', '.venv/bin/botge-dev ios lint']
  });
});

test('staged HTML and SCSS are linted after formatting', () => {
  expect(staged).toMatchObject({
    '*.html': [
      'prettier --write',
      'eslint --flag unstable_native_nodejs_ts_config --concurrency=auto'
    ],
    '*.scss': ['prettier --write', 'stylelint --max-warnings 0']
  });
});

test('stylesheets ban IDs and require explained, scoped disables across the partials', () => {
  expect(styles).toMatchObject({
    extends: ['stylelint-config-standard-scss'],
    reportDescriptionlessDisables: true,
    reportInvalidScopeDisables: true,
    reportNeedlessDisables: true,
    reportUnscopedDisables: true,
    rules: { 'selector-max-id': 0, 'declaration-no-important': true }
  });
  // Tokens defined in one partial are known in the others.
  expect(styles.referenceFiles).toEqual([
    expect.objectContaining({ files: ['activity/src/**/*.scss'] }) as unknown
  ]);
});

test('formatting preserves the shared TypeScript and documentation conventions', () => {
  expect(formatting).toMatchObject({
    tabWidth: 2,
    singleQuote: true,
    semi: true,
    endOfLine: 'lf',
    proseWrap: 'always'
  });
});
