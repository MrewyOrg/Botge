import { RuleConfigSeverity, type UserConfig } from '@commitlint/types';

/** Dependabot signs off every commit it writes; nobody else uses this identity. */
const DEPENDABOT_SIGN_OFF = /^Signed-off-by: dependabot\[bot\] <support@github\.com>$/mu;

/** GitHub merge commits for Dependabot PRs reuse the PR title and body without the sign-off. */
const DEPENDABOT_MERGE_COMMIT =
  /^(?:chore\(deps(?:-dev)?\): bump|Bump) .+ \(#\d+\)\r?\n\r?\n(?:Bumps |Updated\s+\[)/u;

/**
 * The squash commit already on `dev` whose message cannot be rewritten. #314 wraps "benchmark
 * functions: pass." so commitlint reads `functions:` as a footer token without a leading blank.
 */
const MERGED_314 =
  /^ci\(rust\): run the test suite on the stable production toolchain \(#314\)(?:\r?\n|$)/u;

/**
 * The merge commit already on `dev` whose message cannot be rewritten. #358 wraps its PR body
 * into the merge commit in a way commitlint parses as a footer without a leading blank.
 */
const MERGED_358 =
  /^chore\(release\): bump Botge to 7\.3\.0, sync main, and refresh docs \(#358\)(?:\r?\n|$)/u;

/**
 * The squash commit already on `dev` whose message cannot be rewritten. #409 had a 97-character PR
 * title and GitHub appended ` (#409)` on merge, reaching 103 characters over `header-max-length`.
 */
const MERGED_409 =
  /^chore\(proofs\): harden Lean and LaTeX checks, add 5-kernel verification, and refresh science docs \(#409\)(?:\r?\n|$)/u;

/**
 * The merge commit already on `dev` whose message cannot be rewritten. #437 had a 94-character PR
 * title and GitHub appended ` (#437)` on merge, reaching 101 characters over `header-max-length`.
 */
const MERGED_437 =
  /^feat\(quantum\): add Part II Talbot revivals, metaplectic proofs, and \/quantum-emote subcommands \(#437\)(?:\r?\n|$)/u;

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
      || MERGED_314.test(message)
      || MERGED_358.test(message)
      || MERGED_409.test(message)
      || MERGED_437.test(message)
  ],
  // A missing scope, the subject's case and long body or footer lines only warn: merge commits on
  // `dev` take their text from PR titles and bodies, and a release PR lints every one of them.
  rules: {
    'scope-empty': [RuleConfigSeverity.Warning, 'never'],
    'subject-case': [
      RuleConfigSeverity.Warning,
      'never',
      ['sentence-case', 'start-case', 'pascal-case', 'upper-case']
    ],
    'scope-case': [RuleConfigSeverity.Error, 'always', 'kebab-case'],
    'header-trim': [RuleConfigSeverity.Error, 'always'],
    'header-max-length': [RuleConfigSeverity.Error, 'always', 100],
    'subject-min-length': [RuleConfigSeverity.Error, 'always', 3],
    'body-leading-blank': [RuleConfigSeverity.Error, 'always'],
    'body-max-line-length': [RuleConfigSeverity.Warning, 'always', 100],
    'footer-leading-blank': [RuleConfigSeverity.Error, 'always'],
    'footer-max-line-length': [RuleConfigSeverity.Warning, 'always', 100]
  },
  helpUrl:
    'https://github.com/conventional-changelog/commitlint/blob/master/%40commitlint/config-conventional/README.md'
};

export default userConfig;
