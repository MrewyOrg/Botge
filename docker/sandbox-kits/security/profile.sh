#!/bin/sh
if [ -d /opt/botge/codeql ]; then
  PATH="/opt/botge/codeql:${PATH}"
  export PATH
fi
