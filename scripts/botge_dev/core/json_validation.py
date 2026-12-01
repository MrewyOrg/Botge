"""Validate untrusted JSON payloads at CLI and file boundaries."""

import json
import math
from typing import TYPE_CHECKING, cast

from botge_dev.core.console import fail

if TYPE_CHECKING:
    from pathlib import Path

type Object = dict[str, object]


def read_json(path: Path) -> object:
    """Read and parse a UTF-8 JSON file."""
    return json.loads(path.read_text(encoding='utf-8'))


def record(value: object) -> Object:
    """Require a JSON object with string keys."""
    if not isinstance(value, dict):
        fail('Expected a JSON object')
    raw = cast('dict[object, object]', value)
    result: Object = {}
    for key, item in raw.items():
        if not isinstance(key, str):
            fail('JSON object keys must be strings')
        result[key] = item
    return result


def sequence(value: object) -> list[object]:
    """Require a JSON array."""
    if not isinstance(value, list):
        fail('Expected a JSON array')
    return cast('list[object]', value)


def text(value: object) -> str:
    """Require a nonempty string."""
    if not isinstance(value, str) or not value:
        fail('Expected a nonempty string')
    return value


def positive_number(value: object) -> float:
    """Require a finite, positive number (rejecting booleans)."""
    if isinstance(value, bool) or not isinstance(value, int | float):
        fail('Expected a numeric measurement')
    try:
        result = float(value)
    except OverflowError:
        fail('Measurements must be finite and positive')
    if not math.isfinite(result) or result <= 0:
        fail('Measurements must be finite and positive')
    return result


def non_bool_int(value: object, *, label: str = 'value') -> int:
    """Require an integer, explicitly rejecting booleans."""
    if isinstance(value, bool) or not isinstance(value, int):
        fail(f'Expected an integer for {label}')
    return value
