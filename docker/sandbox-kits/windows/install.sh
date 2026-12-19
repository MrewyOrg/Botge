#!/usr/bin/env bash
set -euo pipefail

PATH="/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin:${PATH:-}"
export PATH

DOTNET_SDK_VERSION='11.0.100'

tmp_dir="$(mktemp -d)"
trap 'rm -rf "${tmp_dir}"' EXIT

if command -v apt-get > /dev/null 2>&1; then
  DEBIAN_FRONTEND=noninteractive apt-get update -o Acquire::Retries=2
  DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    ca-certificates curl libicu-dev
  rm -rf /var/lib/apt/lists/*
fi

dotnet_root='/opt/botge/dotnet'
mkdir -p "${dotnet_root}"

dotnet_current=''
if [[ -x "${dotnet_root}/dotnet" ]]; then
  dotnet_current="$("${dotnet_root}/dotnet" --version 2> /dev/null || true)"
fi
if [[ "${dotnet_current}" != "${DOTNET_SDK_VERSION}" ]]; then
  curl -fsSL --retry 3 -o "${tmp_dir}/dotnet-install.sh" https://dot.net/v1/dotnet-install.sh
  chmod 0755 "${tmp_dir}/dotnet-install.sh"
  "${tmp_dir}/dotnet-install.sh" \
    --version "${DOTNET_SDK_VERSION}" \
    --install-dir "${dotnet_root}" \
    --no-path
fi

chmod -R a+rX "${dotnet_root}"
ln -sf "${dotnet_root}/dotnet" /usr/local/bin/dotnet
