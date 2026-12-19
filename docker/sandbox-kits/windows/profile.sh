#!/bin/sh
export DOTNET_ROOT=/opt/botge/dotnet
export DOTNET_CLI_TELEMETRY_OPTOUT=1
export DOTNET_NOLOGO=1
PATH="${DOTNET_ROOT}:${PATH}"
export PATH
