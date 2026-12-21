"""Run Ruff, Pyright, pytest, and branch-coverage gates for one science sidecar."""

from __future__ import annotations

import os
import subprocess
import sys
from dataclasses import dataclass
from typing import TYPE_CHECKING, Annotated

import cyclopts

from botge_dev.core.paths import repo_root
from botge_dev.quantum import qsharp_runner

if TYPE_CHECKING:
    from collections.abc import Sequence
    from pathlib import Path


@dataclass(frozen=True, slots=True)
class SidecarSpec:
    """File and test scope for one sidecar quality run."""

    name: str
    include_sprites: bool = False
    extra_lint_globs: tuple[str, ...] = ()
    has_qsharp: bool = False


SIDECARS: dict[str, SidecarSpec] = {
    'quantum': SidecarSpec(name='quantum', has_qsharp=True),
    'chemistry': SidecarSpec(
        name='chemistry',
        extra_lint_globs=('chemistry/proofs/certificate/*.py',),
    ),
    'analysis': SidecarSpec(name='analysis'),
    'robotics': SidecarSpec(name='robotics', include_sprites=True),
    'orbital': SidecarSpec(name='orbital', include_sprites=True),
}


def _expand_globs(root: Path, patterns: Sequence[str]) -> list[str]:
    files: list[str] = []
    for pattern in patterns:
        matches = sorted(root.glob(pattern))
        if not matches:
            msg = f'No files matched sidecar pattern: {pattern}'
            raise SystemExit(msg)
        files.extend(str(path.relative_to(root)) for path in matches)
    return files


def _run(
    command: Sequence[str],
    *,
    root: Path,
    env: dict[str, str] | None = None,
) -> None:
    result = subprocess.run(  # noqa: S603 - Repository-owned commands without shell.
        tuple(command),
        cwd=root,
        env=env,
        check=False,
    )
    if result.returncode != 0:
        raise SystemExit(result.returncode)


def check_sidecar(spec: SidecarSpec, root: Path, *, skip_qsharp: bool = False) -> None:
    """Run Q# (if enabled), Ruff, Pyright, pytest, and 90% branch coverage for `spec`."""
    if spec.has_qsharp and not skip_qsharp:
        qsharp_runner.qsharp_command()

    patterns = [
        f'{spec.name}/*.py',
        f'{spec.name}/tests/*.py',
        *spec.extra_lint_globs,
        'sidecars/*.py',
        'sidecars/tests/*.py',
    ]
    if spec.include_sprites:
        patterns.extend(('sidecars/sprites/*.py', 'sidecars/sprites/tests/*.py'))
    targets = _expand_globs(root, patterns)

    python = sys.executable
    _run((python, '-m', 'ruff', 'check', *targets), root=root)
    _run((python, '-m', 'ruff', 'format', '--check', *targets), root=root)

    pyright_env = os.environ.copy()
    py_paths = [spec.name, 'sidecars']
    if spec.include_sprites:
        py_paths.append('sidecars/sprites')
    existing = pyright_env.get('PYTHONPATH')
    if existing:
        py_paths.append(existing)
    pyright_env['PYTHONPATH'] = os.pathsep.join(py_paths)
    _run((python, '-m', 'pyright', *targets), root=root, env=pyright_env)

    cov_dir = root / 'coverage' / 'python'
    cache_dir = root / 'tmp' / 'pytest_cache'
    cov_dir.mkdir(parents=True, exist_ok=True)
    cache_dir.mkdir(parents=True, exist_ok=True)
    data_file = str(cov_dir / f'.coverage.{spec.name}')
    json_file = str(cov_dir / f'{spec.name}.json')

    omit_parts = [f'{spec.name}/tests/*', f'{spec.name}/proofs/*', 'sidecars/tests/*']
    pytest_args = [spec.name, 'sidecars', f'--ignore={spec.name}/proofs']
    if spec.include_sprites:
        omit_parts.append('sidecars/sprites/tests/*')
    else:
        omit_parts.append('sidecars/sprites/*')
        pytest_args.append('--ignore=sidecars/sprites')

    _run(
        (
            python,
            '-m',
            'coverage',
            'run',
            '--branch',
            f'--data-file={data_file}',
            f'--source={spec.name},sidecars',
            f'--omit={",".join(omit_parts)}',
            '-m',
            'pytest',
            '-v',
            '-o',
            f'cache_dir={cache_dir}',
            *pytest_args,
        ),
        root=root,
        env=pyright_env,
    )
    _run(
        (python, '-m', 'coverage', 'report', f'--data-file={data_file}', '--show-missing'),
        root=root,
    )
    _run(
        (python, '-m', 'coverage', 'json', f'--data-file={data_file}', '-o', json_file),
        root=root,
    )
    _run((python, '-m', 'botge_dev.cli', 'ci', 'python-coverage', json_file), root=root)


def sidecar_command(
    name: Annotated[
        str,
        cyclopts.Parameter(
            help='Sidecar name: quantum, chemistry, analysis, robotics, or orbital.'
        ),
    ],
    *,
    skip_qsharp: Annotated[
        bool,
        cyclopts.Parameter(help='Skip the Q# lint/QIR/coverage step for `quantum`.'),
    ] = False,
) -> None:
    """Run Ruff, Pyright, pytest, and 90% branch coverage for one science sidecar."""
    spec = SIDECARS.get(name)
    if spec is None:
        valid = ', '.join(SIDECARS)
        msg = f'Unknown sidecar {name!r}; expected one of: {valid}'
        raise SystemExit(msg)
    check_sidecar(spec, repo_root(), skip_qsharp=skip_qsharp)
