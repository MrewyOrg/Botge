#!/bin/sh
export ANDROID_HOME=/opt/botge/android-sdk
export ANDROID_SDK_ROOT=/opt/botge/android-sdk
if [ -d /usr/lib/jvm ]; then
  for botge_jdk in /usr/lib/jvm/java-21-openjdk-*; do
    if [ -d "${botge_jdk}" ]; then
      export JAVA_HOME="${botge_jdk}"
      break
    fi
  done
fi
PATH="${ANDROID_HOME}/cmdline-tools/latest/bin:${ANDROID_HOME}/platform-tools:${PATH}"
export PATH
