"""Lint repository shell scripts with ShellCheck."""

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

from botge_dev.core.paths import repo_root

SHELL_SHEBANG = re.compile(r'^#!(?:.*[^A-Za-z0-9_])?(?:ba)?sh(?:[^A-Za-z0-9_]|$)')
SEARCH_DIRS = ('botge_control', 'scripts', '.husky', '.devcontainer')


def find_shell_scripts(root: Path) -> list[Path]:
    """Return sorted shell-shebang files across repository script directories."""
    found: list[Path] = []
    for rel in SEARCH_DIRS:
        base = root / rel
        if not base.is_dir():
            continue
        for current, dirs, files in os.walk(base):
            dirs[:] = sorted(d for d in dirs if d not in {'_', '__pycache__'})
            for name in sorted(files):
                candidate = Path(current) / name
                try:
                    with candidate.open('r', encoding='utf-8', errors='replace') as handle:
                        first_line = handle.readline().rstrip('\r\n')
                except OSError:
                    continue
                if SHELL_SHEBANG.match(first_line):
                    found.append(candidate)
    return found


def lint_shell(root: Path) -> int:
    """Run ShellCheck over discovered shell scripts."""
    shellcheck = shutil.which('shellcheck')
    if shellcheck is None:
        print('Install ShellCheck before running shell lint.', file=sys.stderr)
        return 1
    files = find_shell_scripts(root)
    if not files:
        return 0
    result = subprocess.run(  # noqa: S603 - Fixed ShellCheck binary on repository shell files.
        (shellcheck, *(str(path.relative_to(root)) for path in files)),
        cwd=root,
        check=False,
    )
    return result.returncode


def shell_command() -> None:
    """Lint repository shell scripts with ShellCheck."""
    raise SystemExit(lint_shell(repo_root()))
