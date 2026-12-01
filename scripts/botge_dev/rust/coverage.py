"""Enforce per-file 95% Rust coverage across lines, branches, functions, and regions."""

import json
from typing import cast

MINIMUM_PERCENT = 95
CATEGORIES = ('branches', 'lines', 'functions', 'regions')


def _check_file_entry(file_entry: object) -> list[str]:
    """Check one Rust file's coverage summary."""
    if not isinstance(file_entry, dict):
        msg = 'Rust coverage file entry must be a JSON object'
        raise TypeError(msg)
    file_map = cast('dict[str, object]', file_entry)
    filename = file_map.get('filename', '<unknown>')
    summary = file_map.get('summary')
    if not isinstance(summary, dict):
        msg = f'Rust coverage summary missing for {filename}'
        raise TypeError(msg)

    failures: list[str] = []
    for key in CATEGORIES:
        metric = cast('dict[str, object]', summary).get(key)
        if not isinstance(metric, dict):
            continue
        metric_map = cast('dict[str, object]', metric)
        count = metric_map.get('count')
        percent = metric_map.get('percent')
        if (
            isinstance(count, int)
            and not isinstance(count, bool)
            and count > 0
            and isinstance(percent, int | float)
            and not isinstance(percent, bool)
            and percent < MINIMUM_PERCENT
        ):
            failures.append(f'{filename} {key}: {percent}%')
    return failures


def _check_data_entry(entry: object) -> list[str]:
    """Validate one `data[]` entry in `cargo llvm-cov` JSON output."""
    if not isinstance(entry, dict):
        msg = 'Rust coverage data entry must be a JSON object'
        raise TypeError(msg)
    entry_map = cast('dict[str, object]', entry)
    totals = entry_map.get('totals')
    if not isinstance(totals, dict):
        msg = 'Rust coverage data entry is missing totals'
        raise TypeError(msg)
    branches = cast('dict[str, object]', totals).get('branches')
    branch_count = (
        cast('dict[str, object]', branches).get('count') if isinstance(branches, dict) else None
    )
    if not isinstance(branch_count, int) or isinstance(branch_count, bool) or branch_count <= 0:
        msg = 'Rust branch coverage is missing.'
        raise ValueError(msg)

    files = entry_map.get('files')
    if not isinstance(files, list):
        msg = 'Rust coverage data entry is missing files'
        raise TypeError(msg)
    failures: list[str] = []
    for file_entry in cast('list[object]', files):
        failures.extend(_check_file_entry(file_entry))
    return failures


def check_rust_coverage(payload: object) -> list[str]:
    """Validate `cargo llvm-cov report --json --summary-only` output.

    Raises:
        TypeError: If the JSON structure is malformed.
        ValueError: If `data` is empty or branch coverage is missing.

    """
    if not isinstance(payload, dict):
        msg = 'Rust coverage report must be a JSON object'
        raise TypeError(msg)
    data = cast('dict[str, object]', payload).get('data')
    if not isinstance(data, list) or not data:
        msg = 'Rust coverage report is missing data entries'
        raise ValueError(msg)

    failures: list[str] = []
    for entry in cast('list[object]', data):
        failures.extend(_check_data_entry(entry))
    return failures


def verify_rust_coverage_json(raw_json: str) -> None:
    """Parse `cargo llvm-cov report` JSON and exit non-zero if any file fails."""
    try:
        payload: object = json.loads(raw_json)
        failures = check_rust_coverage(payload)
    except (json.JSONDecodeError, TypeError, ValueError) as exc:
        raise SystemExit(str(exc)) from exc
    if failures:
        raise SystemExit('\n'.join(failures))
    print('Every Rust file meets its coverage thresholds.')
