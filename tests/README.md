# Tests and checks

Cross-language tests, coverage gates, and tooling suites.

## Quick commands

```sh
.venv/bin/botge-dev doctor
npm run check
.venv/bin/botge-dev rust static
.venv/bin/botge-dev windows test
```

`botge-dev windows test` runs `Botge.Core.Tests` (and `Botge.App.Tests` on Windows) and fails under
90% line coverage per class or 90% line and branch coverage per project. The WinUI window build runs
on Windows CI.

## Documentation

- [Testing & Tooling Guide](https://mrewyorg.github.io/Botge/development/testing-and-tooling/)
- [Resource Usage & Benchmarks](https://mrewyorg.github.io/Botge/hosting/resource-usage/)
