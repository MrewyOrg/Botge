#!/usr/bin/env bash
set -euo pipefail

PATH="/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin:${PATH:-}"
export PATH

ELAN_VERSION='4.5.0'
ELAN_SHA256_AMD64='797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4'
LEAN_TOOLCHAIN='leanprover/lean4:v4.36.0'

tmp_dir="$(mktemp -d)"
trap 'rm -rf "${tmp_dir}"' EXIT

machine="$(uname -m)"
case "${machine}" in
  x86_64 | amd64)
    elan_triple='x86_64-unknown-linux-gnu'
    ;;
  aarch64 | arm64)
    elan_triple='aarch64-unknown-linux-gnu'
    ;;
  *)
    printf 'Unsupported architecture: %s\n' "${machine}" >&2
    exit 1
    ;;
esac

if command -v apt-get > /dev/null 2>&1; then
  DEBIAN_FRONTEND=noninteractive apt-get update -o Acquire::Retries=2
  DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    ca-certificates chktex curl lacheck latexmk lmodern poppler-utils tar \
    texlive-latex-extra texlive-latex-recommended texlive-science
  rm -rf /var/lib/apt/lists/*
fi

export ELAN_HOME='/opt/botge/elan'
mkdir -p "${ELAN_HOME}"

if [[ ! -x "${ELAN_HOME}/bin/elan" ]]; then
  elan_archive="elan-${elan_triple}.tar.gz"
  curl -fsSL --retry 3 -o "${tmp_dir}/${elan_archive}" \
    "https://github.com/leanprover/elan/releases/download/v${ELAN_VERSION}/${elan_archive}"
  if [[ "${elan_triple}" == 'x86_64-unknown-linux-gnu' ]]; then
    printf '%s  %s\n' "${ELAN_SHA256_AMD64}" "${tmp_dir}/${elan_archive}" | sha256sum -c -
  fi
  tar -xzf "${tmp_dir}/${elan_archive}" -C "${tmp_dir}" elan-init
  "${tmp_dir}/elan-init" -y --default-toolchain none --no-modify-path
fi

"${ELAN_HOME}/bin/elan" toolchain install "${LEAN_TOOLCHAIN}"
"${ELAN_HOME}/bin/elan" default "${LEAN_TOOLCHAIN}"
chmod -R a+rwX "${ELAN_HOME}"

for tool in elan lake lean; do
  ln -sf "${ELAN_HOME}/bin/${tool}" "/usr/local/bin/${tool}"
done
