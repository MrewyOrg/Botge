#!/usr/bin/env bash
set -euo pipefail

PATH="/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin:${PATH:-}"
export PATH

JDK_MAJOR='21'
ANDROID_CMDLINE_TOOLS_ARCHIVE='commandlinetools-linux-11076708_latest.zip'

tmp_dir="$(mktemp -d)"
trap 'rm -rf "${tmp_dir}"' EXIT

if command -v apt-get > /dev/null 2>&1; then
  DEBIAN_FRONTEND=noninteractive apt-get update -o Acquire::Retries=2
  DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    ca-certificates curl "openjdk-${JDK_MAJOR}-jdk" unzip
  rm -rf /var/lib/apt/lists/*
fi

android_home='/opt/botge/android-sdk'
cmdline_latest="${android_home}/cmdline-tools/latest"

if [[ ! -x "${cmdline_latest}/bin/sdkmanager" ]]; then
  curl -fsSL --retry 3 -o "${tmp_dir}/${ANDROID_CMDLINE_TOOLS_ARCHIVE}" \
    "https://dl.google.com/android/repository/${ANDROID_CMDLINE_TOOLS_ARCHIVE}"
  mkdir -p "${android_home}/cmdline-tools"
  unzip -q "${tmp_dir}/${ANDROID_CMDLINE_TOOLS_ARCHIVE}" -d "${tmp_dir}"
  rm -rf "${cmdline_latest}"
  mv "${tmp_dir}/cmdline-tools" "${cmdline_latest}"
fi

# Accept SDK licenses so Gradle/AGP can install missing platforms (e.g., compileSdk 37) on demand.
yes | "${cmdline_latest}/bin/sdkmanager" --sdk_root="${android_home}" --licenses > /dev/null || true
chmod -R a+rwX "${android_home}"
