"""Build the Starlight documentation site and stage generated API references."""

import os
import shutil
from pathlib import Path
from typing import Annotated

import cyclopts

from botge_dev.client.bindings import ensure_wasm_built
from botge_dev.core.paths import repo_root
from botge_dev.core.process import require_tool, run

DOCS_ENV = {'ASTRO_TELEMETRY_DISABLED': '1'}


def _stage_api(
    root: Path,
    npm: str,
    node: str,
    cargo: str,
    *,
    env: dict[str, str],
) -> None:
    ensure_wasm_built(root)
    run((npm, 'run', 'api:activity', '-w', 'docs'), cwd=root, env=env)
    shutil.rmtree(root / 'target' / 'doc', ignore_errors=True)
    run((cargo, 'doc', '--workspace', '--no-deps', '--locked'), cwd=root, env=env)
    run((node, 'docs/scripts/stage-rustdoc.ts'), cwd=root, env=env)


def stage_command() -> None:
    """Build Starlight site, generate Activity TypeDoc and rustdoc, and stage API docs."""
    root = repo_root()
    npm = require_tool('npm')
    node = require_tool('node')
    cargo = require_tool('cargo')
    env = {**os.environ, **DOCS_ENV}
    run((npm, 'run', 'build', '-w', 'docs'), cwd=root, env=env)
    _stage_api(root, npm, node, cargo, env=env)


def check_command(
    *,
    api: Annotated[
        bool,
        cyclopts.Parameter(help='Also generate and stage TypeDoc and rustdoc API references.'),
    ] = False,
) -> None:
    """Run markdownlint, Starlight build with link validation, and optional API docs."""
    root = repo_root()
    npm = require_tool('npm')
    env = {**os.environ, **DOCS_ENV}
    run((npm, 'run', 'markdownlint'), cwd=root, env=env)
    run((npm, 'run', 'check:legal', '-w', 'docs'), cwd=root, env=env)
    run((npm, 'run', 'typecheck', '-w', 'docs'), cwd=root, env=env)
    run((npm, 'run', 'build', '-w', 'docs'), cwd=root, env=env)
    if api:
        node = require_tool('node')
        cargo = require_tool('cargo')
        _stage_api(root, npm, node, cargo, env=env)
