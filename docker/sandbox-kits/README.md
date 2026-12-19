# Docker Sandbox Kits

Composable Docker Sandbox Kit v3 (`kind: mixin`) overlays matching Botge's
`.vscode/profiles/*.code-profile` verticals. Each kit builds to a collision-free `FROM scratch`
overlay carrying its install script, POSIX `/etc/profile.d/` hook, network policy, and agent
context. Only `core` also bundles the pinned `uv` binary.

All five kits explicitly deny live Discord endpoints (`discord.com`, `discordapp.com`, `discord.gg`)
at runtime so autonomous agents cannot contact Discord APIs by accident.

| Kit        | VS Code profile         | Toolchains installed                                |
| ---------- | ----------------------- | --------------------------------------------------- |
| `core`     | `core.code-profile`     | Rust (nightly + stable), Node, uv/Python, Go, Opus  |
| `mobile`   | `mobile.code-profile`   | JDK 21, Android command-line tools (`ios/` docs)    |
| `proofs`   | `proofs.code-profile`   | Lean 4 (`elan`), TeX Live, Poppler PDF tools        |
| `windows`  | `windows.code-profile`  | Pinned .NET SDK (`Botge.Core` Linux tests/format)   |
| `security` | `security.code-profile` | ShellCheck, Regal, `actionlint`, OPA, opt-in CodeQL |

## Usage

Run any vertical locally with the free `sbx` CLI (do not use paid cloud sandboxes):

```sh
sbx run sbx/antigravity:latest --kit ./docker/sandbox-kits/core
sbx run claude --kit ./docker/sandbox-kits/core
```

Stack multiple verticals on one workload. The non-core kits declare `integrates:` on `core` so
`core` always composes first when included:

```sh
sbx run codex --kit ./docker/sandbox-kits/core --kit ./docker/sandbox-kits/proofs
```

To install the optional CodeQL CLI bundle inside a sandbox created with `security`, run:

```sh
sudo INSTALL_CODEQL=1 /usr/local/libexec/botge-sandbox/install-security.sh
```

## Local validation

Validate a kit locally without pushing to a registry using Buildx and `kit-tck`:

```sh
docker buildx create --name kit-builder --driver docker-container --bootstrap
docker buildx build --builder kit-builder docker/sandbox-kits/core \
  -f docker/sandbox-kits/core/core.yaml \
  --platform linux/amd64 \
  -t ghcr.io/mrewyorg/botge-sandbox-core:7.5.0 \
  --output type=oci,dest=/tmp/botge-sandbox-core,tar=false
kit-tck validate --layout /tmp/botge-sandbox-core 7.5.0
```

## Platform limitations

- **iOS / macOS (`ios/`):** Xcode 27 builds, simulator runs, and Lockdown tests require native
  macOS. Only `botge-dev ios swift-docs` runs inside the Linux `mobile` sandbox.
- **Windows WinUI 3 (`windows/Botge.App`):** WinUI 3 and MSIX packaging require native Windows 11
  and the Windows App SDK. Only pure .NET `Botge.Core` checks run inside the Linux `windows`
  sandbox.

## Cost policy

These kits are repo-local and validated in CI via Buildx dry-run + `kit-tck` without publishing to a
registry. Local `sbx` execution is free; avoid paid cloud sandboxes (`sbx flex` / `sbx+`) per
Botge's cost policy.
