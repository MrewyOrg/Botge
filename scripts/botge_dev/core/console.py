"""Rich console factories and structured failure helper."""

import importlib
from typing import TYPE_CHECKING, Never, cast

if TYPE_CHECKING:
    from rich.console import Console


def _console_class() -> type[Console]:
    """Load `rich.console.Console` lazily so non-Rich CLI paths skip importing Rich."""
    return cast('type[Console]', importlib.import_module('rich.console').Console)


def stdout_console() -> Console:
    """Create a Rich console writing to standard output."""
    return _console_class()()


def stderr_console() -> Console:
    """Create a Rich console writing to standard error."""
    return _console_class()(stderr=True)


def fail(message: str) -> Never:
    """Exit the CLI with a concise diagnostic message."""
    raise SystemExit(message)
