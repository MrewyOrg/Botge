#!/bin/sh
export RUSTUP_HOME=/opt/botge/rust/rustup
export CARGO_HOME=/opt/botge/rust/cargo
export GOTOOLCHAIN=local
export UV_PYTHON_INSTALL_DIR=/opt/botge/python
PATH="/opt/botge/rust/cargo/bin:/opt/botge/go/bin:/opt/botge/node/bin:${PATH}"
export PATH
