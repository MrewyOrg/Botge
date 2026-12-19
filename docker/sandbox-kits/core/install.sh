#!/usr/bin/env bash
set -euo pipefail

PATH="/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin:${PATH:-}"
export PATH

RUST_NIGHTLY='nightly-2026-12-04'
RUST_STABLE='1.100.1'
CARGO_LLVM_COV_VERSION='0.9.3'
CARGO_HACK_VERSION='0.6.47'
CARGO_UDEPS_VERSION='0.1.61'
NODE_VERSION='26.14.0'
PYTHON_VERSION='3.15.2'
GO_VERSION='1.27.5'
GOLANGCI_LINT_VERSION='2.15.0'
GOLANGCI_LINT_SHA256_AMD64='9b7fe6a6bf6334b98decf8d86b11415ea7889afdabdd1959fdce23af2a9ebcea'
FFMPEG_RELEASE='autobuild-2026-11-30-12-45'
FFMPEG_BUILD_PREFIX='ffmpeg-n9.1-7-gb19b76de55'
FFMPEG_SHA256_AMD64='bf268ec74d429d326b1aabcce78012d463f383ada0a2d1c438f9343a753cb1d6'
FFMPEG_SHA256_ARM64='73e935cda863b75a3b6d7ff9e4ce69c6a07620de345f6bca4d4a1052ae011f34'

tmp_dir="$(mktemp -d)"
trap 'rm -rf "${tmp_dir}"' EXIT

machine="$(uname -m)"
case "${machine}" in
  x86_64 | amd64)
    arch='amd64'
    node_arch='x64'
    ffmpeg_plat='linux64'
    ffmpeg_sha256="${FFMPEG_SHA256_AMD64}"
    ;;
  aarch64 | arm64)
    arch='arm64'
    node_arch='arm64'
    ffmpeg_plat='linuxarm64'
    ffmpeg_sha256="${FFMPEG_SHA256_ARM64}"
    ;;
  *)
    printf 'Unsupported architecture: %s\n' "${machine}" >&2
    exit 1
    ;;
esac

if command -v apt-get > /dev/null 2>&1; then
  DEBIAN_FRONTEND=noninteractive apt-get update -o Acquire::Retries=2
  DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    build-essential ca-certificates curl git libopus-dev libssl-dev pkg-config xz-utils
  rm -rf /var/lib/apt/lists/*
fi

mkdir -p /opt/botge/rust/rustup /opt/botge/rust/cargo /opt/botge/node /opt/botge/go

# Rust (nightly + stable + test tools).
export RUSTUP_HOME='/opt/botge/rust/rustup'
export CARGO_HOME='/opt/botge/rust/cargo'
if [[ ! -x "${CARGO_HOME}/bin/rustup" ]]; then
  curl -fsSL --retry 3 https://sh.rustup.rs -o "${tmp_dir}/rustup-init.sh"
  sh "${tmp_dir}/rustup-init.sh" -y --no-modify-path --default-toolchain none --profile minimal
fi
"${CARGO_HOME}/bin/rustup" toolchain install "${RUST_NIGHTLY}" --no-self-update --profile minimal \
  --component clippy,rustfmt,llvm-tools-preview,miri,rust-src
"${CARGO_HOME}/bin/rustup" toolchain install "${RUST_STABLE}" --no-self-update --profile minimal
"${CARGO_HOME}/bin/rustup" default "${RUST_NIGHTLY}"
for crate_spec in \
  "cargo-llvm-cov:${CARGO_LLVM_COV_VERSION}" \
  "cargo-hack:${CARGO_HACK_VERSION}" \
  "cargo-udeps:${CARGO_UDEPS_VERSION}"; do
  crate="${crate_spec%%:*}"
  version="${crate_spec#*:}"
  if [[ ! -x "${CARGO_HOME}/bin/${crate}" ]]; then
    "${CARGO_HOME}/bin/cargo" install --locked --root "${CARGO_HOME}" \
      --version "${version}" "${crate}"
  fi
done
chmod -R a+rwX /opt/botge/rust
for tool in rustup cargo rustc; do
  ln -sf "${CARGO_HOME}/bin/${tool}" "/usr/local/bin/${tool}"
done

# Node.js.
node_current=''
if [[ -x /opt/botge/node/bin/node ]]; then
  node_current="$(/opt/botge/node/bin/node --version)"
fi
if [[ "${node_current}" != "v${NODE_VERSION}" ]]; then
  node_archive="node-v${NODE_VERSION}-linux-${node_arch}.tar.xz"
  curl -fsSL --retry 3 -o "${tmp_dir}/${node_archive}" \
    "https://nodejs.org/dist/v${NODE_VERSION}/${node_archive}"
  rm -rf /opt/botge/node
  mkdir -p /opt/botge/node
  tar -xJf "${tmp_dir}/${node_archive}" -C /opt/botge/node --strip-components=1
fi
chmod -R a+rX /opt/botge/node
for tool in node npm npx; do
  ln -sf "/opt/botge/node/bin/${tool}" "/usr/local/bin/${tool}"
done

# Go, gopls, and golangci-lint.
go_current=''
if [[ -x /opt/botge/go/bin/go ]]; then
  go_current="$(/opt/botge/go/bin/go version)"
fi
if [[ "${go_current}" != "go version go${GO_VERSION} "* ]]; then
  go_archive="go${GO_VERSION}.linux-${arch}.tar.gz"
  curl -fsSL --retry 3 -o "${tmp_dir}/${go_archive}" "https://go.dev/dl/${go_archive}"
  rm -rf /opt/botge/go
  mkdir -p /opt/botge/go
  tar -xzf "${tmp_dir}/${go_archive}" -C /opt/botge/go --strip-components=1
fi
chmod -R a+rX /opt/botge/go
for tool in go gofmt; do
  ln -sf "/opt/botge/go/bin/${tool}" "/usr/local/bin/${tool}"
done

if [[ ! -x /usr/local/bin/gopls ]]; then
  GOPATH="${tmp_dir}/gopath" GOBIN=/usr/local/bin GOTOOLCHAIN=local \
    /opt/botge/go/bin/go install golang.org/x/tools/gopls@latest
  chmod 0755 /usr/local/bin/gopls
fi

if [[ ! -x /usr/local/bin/golangci-lint ]]; then
  golangci_archive="golangci-lint-${GOLANGCI_LINT_VERSION}-linux-${arch}.tar.gz"
  curl -fsSL --retry 3 -o "${tmp_dir}/${golangci_archive}" \
    "https://github.com/golangci/golangci-lint/releases/download/v${GOLANGCI_LINT_VERSION}/${golangci_archive}"
  if [[ "${arch}" == 'amd64' ]]; then
    printf '%s  %s\n' "${GOLANGCI_LINT_SHA256_AMD64}" "${tmp_dir}/${golangci_archive}" \
      | sha256sum -c -
  fi
  tar -xzf "${tmp_dir}/${golangci_archive}" -C "${tmp_dir}" \
    "golangci-lint-${GOLANGCI_LINT_VERSION}-linux-${arch}/golangci-lint"
  install -m 0755 \
    "${tmp_dir}/golangci-lint-${GOLANGCI_LINT_VERSION}-linux-${arch}/golangci-lint" \
    /usr/local/bin/golangci-lint
fi

# Python via bundled uv.
if command -v uv > /dev/null 2>&1; then
  UV_PYTHON_INSTALL_DIR=/opt/botge/python uv python install "${PYTHON_VERSION}"
  chmod -R a+rX /opt/botge/python
fi

# Pinned FFmpeg and FFprobe with libwebp support.
if [[ ! -x /usr/local/bin/ffmpeg ]] || [[ ! -x /usr/local/bin/ffprobe ]]; then
  ffmpeg_build="${FFMPEG_BUILD_PREFIX}-${ffmpeg_plat}-lgpl-9.1"
  ffmpeg_archive="${ffmpeg_build}.tar.xz"
  curl -fsSL --retry 3 -o "${tmp_dir}/${ffmpeg_archive}" \
    "https://github.com/FFmpeg-Builds/FFmpeg-Builds/releases/download/${FFMPEG_RELEASE}/${ffmpeg_archive}"
  printf '%s  %s\n' "${ffmpeg_sha256}" "${tmp_dir}/${ffmpeg_archive}" | sha256sum -c -
  tar -xJf "${tmp_dir}/${ffmpeg_archive}" -C "${tmp_dir}" \
    "${ffmpeg_build}/bin/ffmpeg" "${ffmpeg_build}/bin/ffprobe"
  install -m 0755 "${tmp_dir}/${ffmpeg_build}/bin/ffmpeg" /usr/local/bin/ffmpeg
  install -m 0755 "${tmp_dir}/${ffmpeg_build}/bin/ffprobe" /usr/local/bin/ffprobe
fi
