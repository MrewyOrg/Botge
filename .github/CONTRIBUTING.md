# Contributing

Start with the [Architecture & Development docs](https://mrewyorg.github.io/Botge/development/) for
setup and source contracts. Use a separate Discord test application. Never commit credentials or
runtime data.

Branch from the latest `dev` using a commitlint type prefix (`feat/`, `fix/`, `refactor/`, `docs/`,
`ci/`, `chore/`) and open the PR against `dev`. The `CI` check must pass before merge; PRs merge
with a merge commit and the branch is deleted. Promotion to `main` comes only from the same
repository's `dev` branch and requires validation, CodeQL, and production approval before merge.
Nobody pushes to `dev` or `main` directly, maintainers included; rulesets have no bypass actors.

Git hooks run a subset of the checks automatically:

- [.husky/commit-msg](../.husky/commit-msg)
- [.husky/pre-commit](../.husky/pre-commit)

The pre-commit hook formats and lints staged files and builds the Activity. It does not run the
complete Rust and TypeScript test suites. Run the checks appropriate to the change from
[AGENTS.md](../AGENTS.md) and record results or limitations in the PR. CI is authoritative; local
hooks supplement it. Dependency vulnerabilities need a fix or a reviewed, time-bounded exception.
