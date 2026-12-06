"""Smoke tests for the `botge-dev` root CLI and subcommands."""

import os
import subprocess
import sys

import cyclopts
import pytest
from botge_dev.cli import app as root_app


@pytest.mark.parametrize(
    'args',
    [
        ('--help',),
        ('doctor', '--help'),
        ('rust', '--help'),
        ('ios', '--help'),
        ('ios', 'swift-docs', '--help'),
        ('ios', 'generate', '--help'),
        ('android', '--help'),
        ('android', 'screenshots', '--help'),
        ('windows', '--help'),
        ('activity', '--help'),
        ('docs', '--help'),
        ('web', '--help'),
        ('proofs', '--help'),
        ('quantum', '--help'),
        ('quality', '--help'),
        ('ci', '--help'),
        ('ops', '--help'),
        ('agent', '--help'),
    ],
)
def test_cli_help_succeeds_without_side_effects(args: tuple[str, ...]) -> None:
    """All registered CLI groups render help cleanly."""
    result = subprocess.run(  # noqa: S603 - Fixed local CLI invocation with parametrized --help args.
        (sys.executable, '-m', 'botge_dev.cli', *args),
        capture_output=True,
        text=True,
        check=False,
    )
    assert result.returncode == 0
    assert 'Usage:' in result.stdout


def test_cli_lazy_commands_all_resolve() -> None:
    """Every lazily registered command resolves and keeps its `help` synced with its docstring."""
    visited = 0

    def _walk(app: cyclopts.App) -> None:
        nonlocal visited
        for name in app:
            if name.startswith('-'):
                continue
            sub = app[name]
            visited += 1
            assert isinstance(sub, cyclopts.App)
            if sub.default_command is None:
                assert sub.help
                _walk(sub)
            else:
                first_line = (sub.default_command.__doc__ or '').strip().splitlines()[0]
                assert sub.help == first_line

    _walk(root_app)
    assert visited >= 35


def test_cli_startup_does_not_import_heavy_modules() -> None:
    """Importing `botge_dev.cli` and `botge_dev.proofs.common` avoids heavy dependencies."""
    probe = (
        'import sys\n'
        'before = set(sys.modules)\n'
        'import botge_dev.cli\n'
        'import botge_dev.proofs.common\n'
        'heavy = {"pytest", "coverage", "mpmath", "sympy", "z3", "qdk", "rdkit", "rich",\n'
        '         "botge_dev.quality.python", "botge_dev.proofs.quantum_tex"}\n'
        'loaded = sorted(heavy & (set(sys.modules) - before))\n'
        'assert not loaded, f"Eagerly imported: {loaded}"\n'
    )
    clean_env = {k: v for k, v in os.environ.items() if not k.startswith('COVERAGE_')}
    result = subprocess.run(  # noqa: S603 - Fixed local Python startup probe.
        (sys.executable, '-c', probe),
        env=clean_env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert result.returncode == 0, result.stderr
