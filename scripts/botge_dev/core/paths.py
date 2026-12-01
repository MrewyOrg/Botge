"""Repository path discovery."""

from pathlib import Path


def repo_root(start: Path | None = None) -> Path:
    """Return the repository root directory by walking up to `pyproject.toml`.

    Raises:
        RuntimeError: If no parent directory contains `pyproject.toml`.

    """
    current = (start or Path(__file__)).resolve()
    if current.is_file():
        current = current.parent
    for candidate in (current, *current.parents):
        if (candidate / 'pyproject.toml').is_file():
            return candidate
    msg = f'Could not locate repository root (pyproject.toml) from {current}'
    raise RuntimeError(msg)
