"""Shared coverage-budget comparisons for the botge-dev gates.

Python, Windows, Rust, and iOS all call these helpers. Each caller keeps its own
threshold, categories, and message text. The numeric rule itself lives here.
"""

import math
from typing import Literal, cast

DEFAULT_MINIMUM = 90
_PERCENT_SCALE = 100


def meets_budget(*, covered: int, total: int, minimum: int = DEFAULT_MINIMUM) -> bool:
    """Accept empty categories, reject invalid counts/booleans, and require `minimum` percent.

    The ratio uses integer arithmetic (`covered * 100 >= total * minimum`).
    Exactly `minimum` percent passes. Any shortfall fails, including a percent
    that would round to `minimum`. A total of zero is an empty category and
    passes only when `covered` is zero. Booleans are rejected even though `bool`
    subclasses `int`.
    """
    if isinstance(covered, bool) or isinstance(total, bool) or isinstance(minimum, bool):
        return False
    return 0 <= covered <= total and (total == 0 or covered * _PERCENT_SCALE >= total * minimum)


def reported_percent_meets(percent: float, *, minimum: float) -> bool:
    """Return whether a tool-reported percent meets `minimum`.

    Equality passes. There is no tolerance, so a shortfall of `1e-9` fails.
    A NaN percent fails too, so a malformed report cannot pass the gate.
    """
    return percent >= minimum


def llvm_cov_failures(
    summary: object,
    *,
    minimum: float,
    label: str,
    categories: tuple[str, ...],
    display: Literal['exact', 'floor'] = 'exact',
) -> list[str]:
    """Return failure lines for llvm-cov summary metrics under `minimum`.

    A zero-count category passes as empty. Missing or non-object categories,
    non-integer/boolean/negative counts, or non-numeric/boolean percents raise
    `TypeError` or `ValueError` so malformed reports fail closed. Comparison uses
    `reported_percent_meets` on the tool-reported percent, not a recomputed ratio.

    `display='exact'` renders `{label} {category}: {percent}%`.
    `display='floor'` renders `{label}: {category} {floor(percent)}%`.
    Flooring changes the message only.

    Raises:
        TypeError: When `summary`, a category, or a metric field is missing or mistyped.
        ValueError: When a metric count is negative.

    """
    if not isinstance(summary, dict):
        msg = f'{label} coverage summary is missing'
        raise TypeError(msg)
    summary_map = cast('dict[str, object]', summary)
    failures: list[str] = []
    for key in categories:
        percent = _metric_percent(summary_map.get(key), category=key)
        if percent is None or reported_percent_meets(percent, minimum=minimum):
            continue
        failures.append(_format_failure(label, key, percent, display))
    return failures


def _metric_percent(metric: object, *, category: str) -> float | None:
    """Return a measured percent, `None` when count is zero, or raise on missing/malformed data."""
    if metric is None:
        msg = f'Coverage metric {category!r} is missing'
        raise TypeError(msg)
    if not isinstance(metric, dict):
        msg = 'Coverage metric entry must be a JSON object'
        raise TypeError(msg)
    metric_map = cast('dict[str, object]', metric)
    count = metric_map.get('count')
    if not isinstance(count, int) or isinstance(count, bool):
        msg = 'Coverage metric count must be an integer'
        raise TypeError(msg)
    if count < 0:
        msg = f'Coverage metric count must be non-negative, got {count}'
        raise ValueError(msg)
    if count == 0:
        return None
    percent = metric_map.get('percent')
    if not isinstance(percent, int | float) or isinstance(percent, bool):
        msg = 'Coverage metric percent must be numeric'
        raise TypeError(msg)
    return percent


def _format_failure(
    label: str, category: str, percent: float, display: Literal['exact', 'floor']
) -> str:
    """Render one llvm-cov failure line. Flooring affects the text only."""
    if display == 'floor':
        shown = math.floor(percent) if math.isfinite(percent) else percent
        return f'{label}: {category} {shown}%'
    return f'{label} {category}: {percent}%'
