"""Enforce per-file 95% Rust coverage across lines, branches, functions, and regions."""

import json
from typing import cast

from botge_dev.core.coverage import llvm_cov_failures

# Rust stays at 95. The shared helper's default of 90 would loosen this gate.
MINIMUM_PERCENT = 95
CATEGORIES = ('branches', 'lines', 'functions', 'regions')


def _strip_dot_slash(raw: str) -> str:
    """Normalize separators and remove leading `./` segments while keeping dotfiles."""
    norm = raw.replace('\\', '/')
    while norm.startswith('./'):
        norm = norm.removeprefix('./')
    return norm


def _matched_targets(filename: str, only_files: tuple[str, ...]) -> set[str]:
    """Return every entry in `only_files` whose suffix matches `filename`."""
    norm = _strip_dot_slash(filename)
    matched: set[str] = set()
    for target in only_files:
        clean = _strip_dot_slash(target)
        if clean and (norm == clean or norm.endswith(f'/{clean}')):
            matched.add(target)
    return matched


def _check_file_entry(
    file_entry: object, *, only_files: tuple[str, ...] = ()
) -> tuple[set[str], list[str]]:
    """Check one Rust file's coverage summary, optionally filtered by `only_files`."""
    if not isinstance(file_entry, dict):
        msg = 'Rust coverage file entry must be a JSON object'
        raise TypeError(msg)
    file_map = cast('dict[str, object]', file_entry)
    filename = file_map.get('filename', '<unknown>')
    summary = file_map.get('summary')
    if not isinstance(summary, dict):
        msg = f'Rust coverage summary missing for {filename}'
        raise TypeError(msg)
    filename_str = str(filename)
    matched: set[str] = _matched_targets(filename_str, only_files) if only_files else set()
    if only_files and not matched:
        return matched, []
    return matched, llvm_cov_failures(
        cast('dict[str, object]', summary),
        minimum=MINIMUM_PERCENT,
        label=filename_str,
        categories=CATEGORIES,
    )


def _check_data_entry(
    entry: object, *, only_files: tuple[str, ...] = ()
) -> tuple[set[str], list[str]]:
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
    if not files:
        msg = 'Rust coverage data entry has no file entries'
        raise ValueError(msg)
    matched: set[str] = set()
    failures: list[str] = []
    for file_entry in cast('list[object]', files):
        hit_targets, file_failures = _check_file_entry(file_entry, only_files=only_files)
        matched |= hit_targets
        failures.extend(file_failures)
    return matched, failures


def check_rust_coverage(payload: object, *, only_files: tuple[str, ...] = ()) -> list[str]:
    """Validate `cargo llvm-cov report --json --summary-only` output.

    Raises:
        TypeError: If the JSON structure is malformed.
        ValueError: If `data` is empty, branch coverage is missing, or any target is unmatched.

    """
    if not isinstance(payload, dict):
        msg = 'Rust coverage report must be a JSON object'
        raise TypeError(msg)
    data = cast('dict[str, object]', payload).get('data')
    if not isinstance(data, list) or not data:
        msg = 'Rust coverage report is missing data entries'
        raise ValueError(msg)

    matched: set[str] = set()
    failures: list[str] = []
    for entry in cast('list[object]', data):
        entry_matched, entry_failures = _check_data_entry(entry, only_files=only_files)
        matched |= entry_matched
        failures.extend(entry_failures)
    if only_files:
        unmatched = [target for target in only_files if target not in matched]
        if unmatched:
            msg = f'No Rust coverage entries matched: {", ".join(unmatched)}'
            raise ValueError(msg)
    return failures


def verify_rust_coverage_json(raw_json: str, *, only_files: tuple[str, ...] = ()) -> None:
    """Parse `cargo llvm-cov report` JSON and exit non-zero if any file fails."""
    try:
        payload: object = json.loads(raw_json)
        failures = check_rust_coverage(payload, only_files=only_files)
    except (json.JSONDecodeError, TypeError, ValueError) as exc:
        raise SystemExit(str(exc)) from exc
    if failures:
        raise SystemExit('\n'.join(failures))
    print('Every Rust file meets its coverage thresholds.')
