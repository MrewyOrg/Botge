import { RuleConfigSeverity, type UserConfig } from '@commitlint/types';

/** Dependabot signs off every commit it writes; nobody else uses this identity. */
const DEPENDABOT_SIGN_OFF = /^Signed-off-by: dependabot\[bot\] <support@github\.com>$/mu;

/** GitHub merge commits for Dependabot PRs reuse the PR title and body without the sign-off. */
const DEPENDABOT_MERGE_COMMIT = /^chore\(deps(?:-dev)?\): bump .+ \(#\d+\)\r?\n\r?\nBumps /u;

/**
 * Squash commits already on `dev` whose messages cannot be rewritten. #314 wraps "benchmark
 * functions: pass." so commitlint reads `functions:` as a footer token without a leading blank.
 */
const MERGED_HEADERS: ReadonlySet<string> = new Set([
  'ci(rust): run the test suite on the stable production toolchain (#314)'
] as const);

const userConfig: Readonly<UserConfig> = {
  extends: ['@commitlint/config-conventional'],
  formatter: '@commitlint/format',
  // Dependabot writes its own messages. Lines naming long dependencies or commit hashes without a
  // link exceed the length rules, and Dependabot cannot be told to wrap them. Merged commits on
  // `dev` cannot be reworded either.
  ignores: [
    (message: string): boolean =>
      DEPENDABOT_SIGN_OFF.test(message)
      || DEPENDABOT_MERGE_COMMIT.test(message)
      || MERGED_HEADERS.has(message.split(/\r?\n/u, 1)[0] ?? '')
  ],
  rules: {
    'scope-empty': [RuleConfigSeverity.Error, 'never'],
    'scope-case': [RuleConfigSeverity.Error, 'always', 'kebab-case'],
    'header-trim': [RuleConfigSeverity.Error, 'always'],
    'header-max-length': [RuleConfigSeverity.Error, 'always', 100],
    'subject-min-length': [RuleConfigSeverity.Error, 'always', 3],
    'body-leading-blank': [RuleConfigSeverity.Error, 'always'],
    'body-max-line-length': [RuleConfigSeverity.Error, 'always', 100],
    'footer-leading-blank': [RuleConfigSeverity.Error, 'always'],
    'footer-max-line-length': [RuleConfigSeverity.Error, 'always', 100]
  },
  helpUrl:
    'https://github.com/conventional-changelog/commitlint/blob/master/%40commitlint/config-conventional/README.md'
};

export default userConfig;
