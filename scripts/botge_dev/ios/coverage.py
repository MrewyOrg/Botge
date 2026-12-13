"""Enforce per-file 90% Swift coverage across lines, regions, and functions."""

import re
from typing import cast

from botge_dev.core.coverage import DEFAULT_MINIMUM, llvm_cov_failures

EXEMPT_FILES = frozenset(
    {
        'BotgeLiveActivity/BotgeLiveActivityBundle.swift',
        'BotgeLiveActivity/GuessLiveActivity.swift',
    }
)
CATEGORIES = ('lines', 'regions', 'functions')
IOS_PREFIX = re.compile(r'^.*?/ios/')


def _collect_files(payload: object) -> list[object]:
    if not isinstance(payload, dict):
        msg = 'iOS coverage report must be a JSON object'
        raise TypeError(msg)
    data = cast('dict[str, object]', payload).get('data')
    if not isinstance(data, list):
        msg = 'iOS coverage report is missing data'
        raise TypeError(msg)

    all_files: list[object] = []
    for entry in cast('list[object]', data):
        if not isinstance(entry, dict):
            msg = 'iOS coverage data entry must be a JSON object'
            raise TypeError(msg)
        files = cast('dict[str, object]', entry).get('files')
        if not isinstance(files, list):
            msg = 'iOS coverage data entry is missing files'
            raise TypeError(msg)
        all_files.extend(cast('list[object]', files))
    if not all_files:
        msg = 'iOS coverage report contains no source files'
        raise ValueError(msg)
    return all_files


def _check_file_entry(file_entry: object, minimum: int) -> tuple[bool, list[str]]:
    if not isinstance(file_entry, dict):
        msg = 'iOS coverage file entry must be a JSON object'
        raise TypeError(msg)
    file_map = cast('dict[str, object]', file_entry)
    raw_name = file_map.get('filename')
    if not isinstance(raw_name, str):
        msg = 'iOS coverage file entry is missing filename'
        raise TypeError(msg)
    rel_name = IOS_PREFIX.sub('', raw_name)
    if rel_name in EXEMPT_FILES:
        return False, []
    summary = file_map.get('summary')
    if not isinstance(summary, dict):
        msg = f'iOS coverage summary missing for {rel_name}'
        raise TypeError(msg)
    return True, llvm_cov_failures(
        cast('dict[str, object]', summary),
        minimum=minimum,
        label=rel_name,
        categories=CATEGORIES,
        display='floor',
    )


def check_ios_coverage(payload: object, *, minimum: int = DEFAULT_MINIMUM) -> list[str]:
    """Return failure messages for Swift files below `minimum` percent coverage.

    Raises:
        TypeError: If the JSON structure is malformed.
        ValueError: If no non-exempt source files are present.

    """
    failures: list[str] = []
    checked = 0
    for file_entry in _collect_files(payload):
        measured, file_failures = _check_file_entry(file_entry, minimum)
        if measured:
            checked += 1
        failures.extend(file_failures)
    if checked == 0:
        msg = 'iOS coverage report contains no non-exempt source files'
        raise ValueError(msg)
    return failures
