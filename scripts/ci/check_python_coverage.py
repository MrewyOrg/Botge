"""Enforce per-file line and branch coverage budgets from a coverage.py JSON report."""

import argparse
import json
import sys
from pathlib import Path
from typing import cast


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
        if total > 0 and covered * 100 < total * minimum:
            failures.append(f'{path} {category}: {covered}/{total} below {minimum}%')
    return failures


def check_report(payload: object, *, minimum: int = 90) -> list[str]:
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

    files = cast('dict[str, object]', payload).get('files')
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


def main() -> None:
    """Validate a coverage.py JSON report from the command line."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('report', type=Path, help='Path to coverage.json report.')
    parser.add_argument('--minimum', type=int, default=90, help='Minimum percentage required.')
    args = parser.parse_args()

    try:
        payload: object = json.loads(args.report.read_text(encoding='utf-8'))
        failures = check_report(payload, minimum=args.minimum)
    except (OSError, json.JSONDecodeError, TypeError, ValueError) as exc:
        raise SystemExit(str(exc)) from exc

    if failures:
        for line in failures:
            print(line, file=sys.stderr)
        raise SystemExit(1)


if __name__ == '__main__':
    main()
