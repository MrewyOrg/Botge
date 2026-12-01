"""Shell-free subprocess helpers."""

import shutil
import subprocess
import sys
from dataclasses import dataclass
from typing import TYPE_CHECKING

from botge_dev.core.console import fail

if TYPE_CHECKING:
    from collections.abc import Mapping, Sequence
    from pathlib import Path


@dataclass(frozen=True)
class CommandResult:
    """Captured result from executing an external command."""

    returncode: int
    stdout: str
    stderr: str


def require_tool(name: str, *, hint: str | None = None) -> str:
    """Resolve an executable on `PATH` or exit with an actionable diagnostic."""
    executable = shutil.which(name)
    if executable is None:
        suffix = f'; {hint}' if hint else ''
        fail(f'Missing {name}{suffix}')
    return executable


def run(  # noqa: PLR0913 - Subprocess helper mirrors subprocess.run keyword controls.
    command: Sequence[str],
    *,
    cwd: Path | None = None,
    env: Mapping[str, str] | None = None,
    check: bool = True,
    capture_output: bool = False,
    input_text: str | None = None,
) -> CommandResult:
    """Execute a command without a shell and optionally raise `SystemExit` on failure."""
    completed = subprocess.run(  # noqa: S603 - Repository-controlled command list, no shell.
        list(command),
        cwd=cwd,
        env=dict(env) if env is not None else None,
        check=False,
        capture_output=capture_output,
        input=input_text,
        text=True,
    )
    result = CommandResult(
        returncode=completed.returncode,
        stdout=completed.stdout or '',
        stderr=completed.stderr or '',
    )
    if check and result.returncode != 0:
        if capture_output:
            output = result.stderr or result.stdout
            if output:
                print(output, end='', file=sys.stderr)
        raise SystemExit(result.returncode)
    return result
