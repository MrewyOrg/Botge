"""Run locked, strict Python checks and pytest coverage from the root environment."""

import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import TYPE_CHECKING, Annotated

import coverage
import cyclopts
import pytest

from botge_dev.ci.coverage import check_report
from botge_dev.core.coverage import DEFAULT_MINIMUM
from botge_dev.core.paths import repo_root
from botge_dev.proofs.common import SYMBOLIC_PROOF_DIRS

if TYPE_CHECKING:
    from collections.abc import Sequence

SOURCES = ('scripts', 'tests/python', *SYMBOLIC_PROOF_DIRS)

LEGACY_EXTRA_PATHS = (*SYMBOLIC_PROOF_DIRS, 'tests/python')

TOOLING_GROUP = 'tooling'
SYMBOLIC_GROUPS: dict[str, str] = {Path(rel).parts[0]: rel for rel in SYMBOLIC_PROOF_DIRS}
PYTHON_GROUPS: tuple[str, ...] = (TOOLING_GROUP, *SYMBOLIC_GROUPS)


def select_python_groups(only: Sequence[str]) -> tuple[str, ...]:
    """Validate and normalize `--only` group names in canonical `PYTHON_GROUPS` order."""
    if not only:
        return PYTHON_GROUPS
    unknown = [name for name in only if name not in PYTHON_GROUPS]
    if unknown:
        msg = (
            f'Unknown Python group(s): {", ".join(unknown)}; '
            f'expected one of: {", ".join(PYTHON_GROUPS)}.'
        )
        raise SystemExit(msg)
    selected = set(only)
    return tuple(name for name in PYTHON_GROUPS if name in selected)


def measured_sources(root: Path, *, only: Sequence[str] = ()) -> list[Path]:
    """Return sorted Python helper and symbolic proof source paths to measure."""
    groups = select_python_groups(only)
    paths: list[Path] = []
    for group in groups:
        if group == TOOLING_GROUP:
            paths.extend(root.glob('scripts/**/*.py'))
        else:
            paths.extend(root.glob(f'{SYMBOLIC_GROUPS[group]}/*.py'))
    return sorted(paths)


def _run_tool(command: Sequence[str], *, root: Path) -> None:
    """Execute one static gate and exit with its non-zero status on failure."""
    executable = shutil.which(command[0])
    if executable is None:
        message = f'Missing {command[0]}; follow scripts/README.md'
        raise SystemExit(message)
    result = subprocess.run(  # noqa: S603 - Fixed checks and repository-owned paths; no shell.
        (executable, *command[1:]),
        cwd=root,
        check=False,
    )
    if result.returncode:
        raise SystemExit(result.returncode)


def run_pytest_coverage(
    root: Path,
    *,
    pytest_args: Sequence[str] = (),
    only: Sequence[str] = (),
) -> int:
    """Run pytest under branch+subprocess coverage and enforce 90% per-file budget."""
    groups = select_python_groups(only)
    output = root / 'coverage' / 'python'
    output.mkdir(parents=True, exist_ok=True)
    sources = measured_sources(root, only=groups)
    effective_args = (
        [
            'tests/python' if group == TOOLING_GROUP else f'{SYMBOLIC_GROUPS[group]}/tests'
            for group in groups
        ]
        if only and not pytest_args
        else list(pytest_args)
    )
    extra_paths = [str(root / rel) for rel in LEGACY_EXTRA_PATHS if (root / rel).exists()]
    for path in extra_paths:
        if path not in sys.path:
            sys.path.insert(0, path)

    with tempfile.TemporaryDirectory(prefix='data-', dir=output) as temporary:
        directory = Path(temporary)
        configuration = directory / 'coverage.ini'
        include_lines = ''.join(f'    {path}\n' for path in sources)
        configuration.write_text(
            '[run]\nbranch = True\nparallel = True\npatch = subprocess\n'
            f'data_file = {directory / ".coverage"}\n'
            f'include =\n{include_lines}\n'
            '[report]\nprecision = 2\nshow_missing = True\n',
            encoding='utf-8',
        )
        measured = coverage.Coverage(config_file=str(configuration), data_suffix=True)
        measured.start()
        previous_cwd = Path.cwd()
        os.chdir(root)
        try:
            exit_code = int(pytest.main(effective_args))
        finally:
            os.chdir(previous_cwd)
            measured.stop()
            measured.save()

        combined = coverage.Coverage(config_file=str(configuration), data_suffix=False)
        combined.combine(strict=True)
        if not combined.get_data().has_arcs():
            message = 'Python branch coverage is missing'
            raise SystemExit(message)
        combined.get_data().touch_files([str(path) for path in sources])
        combined.save()
        combined.report()
        json_path = output / 'coverage.json'
        combined.json_report(outfile=str(json_path))
        combined.html_report(directory=str(output / 'html'))

        payload: object = json.loads(json_path.read_text(encoding='utf-8'))
        failures = check_report(payload, minimum=DEFAULT_MINIMUM)
        for line in failures:
            print(line, file=sys.stderr)
        return 1 if (exit_code != 0 or failures) else 0


def python_command(
    *,
    only: Annotated[
        tuple[str, ...],
        cyclopts.Parameter(
            help=(
                'Measure and test only selected group(s): '
                'tooling, analysis, quantum, chemistry, robotics, orbital, pqc.'
            )
        ),
    ] = (),
) -> None:
    """Run lock check, Ruff lint/format, strict Pyright, and pytest coverage."""
    root = repo_root()
    python = sys.executable
    for command in (
        ('uv', 'lock', '--check', '--offline', '--no-python-downloads'),
        (python, '-m', 'ruff', 'check', *SOURCES),
        (python, '-m', 'ruff', 'format', '--check', *SOURCES),
        (python, '-m', 'pyright'),
    ):
        _run_tool(command, root=root)
    status = run_pytest_coverage(root, only=only)
    if status != 0:
        raise SystemExit(status)
