#!/usr/bin/env bash
set -euo pipefail

PATH="/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin:${PATH:-}"
export PATH

REGAL_VERSION='0.43.0'
ACTIONLINT_VERSION='1.7.12'
OPA_VERSION='1.12.2'

tmp_dir="$(mktemp -d)"
trap 'rm -rf "${tmp_dir}"' EXIT

machine="$(uname -m)"
case "${machine}" in
  x86_64 | amd64)
    arch='amd64'
    regal_arch='x86_64'
    ;;
  aarch64 | arm64)
    arch='arm64'
    regal_arch='arm64'
    ;;
  *)
    printf 'Unsupported architecture: %s\n' "${machine}" >&2
    exit 1
    ;;
esac

if command -v apt-get > /dev/null 2>&1; then
  DEBIAN_FRONTEND=noninteractive apt-get update -o Acquire::Retries=2
  DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    ca-certificates curl shellcheck tar
  rm -rf /var/lib/apt/lists/*
fi

if [[ ! -x /usr/local/bin/regal ]]; then
  curl -fsSL --retry 3 -o "${tmp_dir}/regal" \
    "https://github.com/open-policy-agent/regal/releases/download/v${REGAL_VERSION}/regal_Linux_${regal_arch}"
  install -m 0755 "${tmp_dir}/regal" /usr/local/bin/regal
fi

if [[ ! -x /usr/local/bin/actionlint ]]; then
  actionlint_archive="actionlint_${ACTIONLINT_VERSION}_linux_${arch}.tar.gz"
  curl -fsSL --retry 3 -o "${tmp_dir}/${actionlint_archive}" \
    "https://github.com/rhysd/actionlint/releases/download/v${ACTIONLINT_VERSION}/${actionlint_archive}"
  tar -xzf "${tmp_dir}/${actionlint_archive}" -C "${tmp_dir}" actionlint
  install -m 0755 "${tmp_dir}/actionlint" /usr/local/bin/actionlint
fi

if [[ ! -x /usr/local/bin/opa ]]; then
  curl -fsSL --retry 3 -o "${tmp_dir}/opa" \
    "https://github.com/open-policy-agent/opa/releases/download/v${OPA_VERSION}/opa_linux_${arch}_static"
  install -m 0755 "${tmp_dir}/opa" /usr/local/bin/opa
fi

# Opt-in CodeQL CLI installation keeps default sandbox creation fast.
if [[ "${INSTALL_CODEQL:-0}" == '1' ]] && [[ ! -x /opt/botge/codeql/codeql ]]; then
  codeql_arch='linux64'
  if [[ "${arch}" == 'arm64' ]]; then
    codeql_arch='linux-arm64'
  fi
  mkdir -p /opt/botge
  curl -fsSL --retry 3 -o "${tmp_dir}/codeql.tar.gz" \
    "https://github.com/github/codeql-action/releases/latest/download/codeql-bundle-${codeql_arch}.tar.gz"
  tar -xzf "${tmp_dir}/codeql.tar.gz" -C /opt/botge
  chmod -R a+rX /opt/botge/codeql
fi
