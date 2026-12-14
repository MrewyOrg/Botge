# Homebrew packages for a fresh Mac. Run `brew bundle` (for Windows, use `winget.json`), then
# follow docs/src/content/docs/development/testing-and-tooling.md and `.venv/bin/botge-dev doctor`.
# Versions that must match exactly come from the repository's own pins, not from here:
# rustup reads rust-toolchain.toml, fnm reads .nvmrc, elan reads lean-toolchain, and doctor
# checks Go against the go directive in activity/server/go.mod.

# Rust bot: toolchain manager and the native libraries the bot links and renders with.
brew "rustup"
brew "pkgconf"
brew "opus"
# The plain `ffmpeg` formula omits libwebp, which the render fixtures encode with. ffmpeg-full is
# keg-only, so link it; run `brew unlink ffmpeg` first if the plain formula is installed.
brew "ffmpeg-full", link: true

# Node (fnm installs the .nvmrc version) and the Activity server (Go).
brew "fnm"
brew "go"
brew "gopls"
brew "golangci-lint"
brew "govulncheck"

# Lean proofs and LaTeX PDF checks.
brew "elan-init"
brew "poppler"

# Policy, shell and workflow linters used by lint-staged and botge-dev quality.
brew "opa"
brew "regal"
brew "shellcheck"
brew "actionlint"

# Android: JDK 21 for the Gradle toolchain (the build never downloads one) and the SDK tools.
cask "temurin@21"
cask "android-commandlinetools"

# Windows companion core library tests and C# formatting (optional on macOS; SDK version pinned in windows/global.json).
# brew "dotnet" (or install .NET SDK 11.0.100 from dotnet.microsoft.com)
