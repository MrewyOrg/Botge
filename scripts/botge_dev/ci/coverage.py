"""Enforce per-file line and branch coverage budgets from a coverage.py JSON report."""

import json
import sys
from pathlib import Path
from typing import Annotated, cast

import cyclopts

from botge_dev.core.coverage import DEFAULT_MINIMUM, meets_budget


def _check_file_entry(path: str, entry: object, minimum: int) -> list[str]:
    """Check one coverage entry and return any line/branch failure messages."""
    if not isinstance(entry, dict):
        msg = f'Coverage entry for {path} must be a JSON object'
        raise TypeError(msg)
    summary = cast('dict[str, object]', entry).get('summary')
    if not isinstance(summary, dict):
        msg = f'Coverage entry for {path} is missing summary'
        raise TypeError(msg)
    summary_map = cast('dict[str, object]', summary)
    failures: list[str] = []
    for category, total_key in (('lines', 'num_statements'), ('branches', 'num_branches')):
        total = summary_map.get(total_key)
        covered = summary_map.get(f'covered_{category}')
        if (
            not isinstance(total, int)
            or isinstance(total, bool)
            or not isinstance(covered, int)
            or isinstance(covered, bool)
        ):
            msg = f'Coverage counts for {path} {category} must be integers'
            raise TypeError(msg)
        if not meets_budget(covered=covered, total=total, minimum=minimum):
            failures.append(f'{path} {category}: {covered}/{total} below {minimum}%')
    return failures


def check_report(payload: object, *, minimum: int = DEFAULT_MINIMUM) -> list[str]:
    """Return failure messages for files below `minimum` percent line or branch coverage.

    Raises:
        TypeError: When the JSON structure is not a valid coverage.py report.
        ValueError: When `files` is empty or `minimum` is out of range.

    """
    if not 0 <= minimum <= 100:  # noqa: PLR2004 - Percentage bounds are literal 0..100.
        msg = f'Minimum coverage must be between 0 and 100, got {minimum}'
        raise ValueError(msg)
    if not isinstance(payload, dict):
        msg = 'Coverage report must be a JSON object'
        raise TypeError(msg)
    payload_map = cast('dict[str, object]', payload)
    meta = payload_map.get('meta')
    branch_ok = isinstance(meta, dict) and cast('dict[str, object]', meta).get('branch_coverage')
    if branch_ok is not True:
        msg = 'Python branch coverage is missing'
        raise ValueError(msg)

    files = payload_map.get('files')
    if not isinstance(files, dict):
        msg = 'Coverage report is missing a files mapping'
        raise TypeError(msg)
    if not files:
        msg = 'No Python files were measured'
        raise ValueError(msg)

    failures: list[str] = []
    for path, entry in sorted(cast('dict[str, object]', files).items()):
        failures.extend(_check_file_entry(path, entry, minimum))
    return failures


def check_python_coverage_command(
    report: Annotated[Path, cyclopts.Parameter(help='Path to coverage.json report.')],
    *,
    minimum: Annotated[
        int, cyclopts.Parameter(help='Minimum percentage required per file.')
    ] = DEFAULT_MINIMUM,
) -> None:
    """Enforce per-file line and branch coverage budgets from a coverage.py JSON report."""
    try:
        payload: object = json.loads(report.read_text(encoding='utf-8'))
        failures = check_report(payload, minimum=minimum)
    except (OSError, json.JSONDecodeError, TypeError, ValueError) as exc:
        raise SystemExit(str(exc)) from exc

    if failures:
        for line in failures:
            print(line, file=sys.stderr)
        raise SystemExit(1)
