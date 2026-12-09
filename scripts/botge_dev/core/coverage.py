"""Shared coverage-budget comparisons for the botge-dev gates.

Python, Windows, Rust, and iOS all call these helpers. Each caller keeps its own
threshold, categories, and message text. The numeric rule itself lives here.
"""

import math
from typing import Literal, cast

DEFAULT_MINIMUM = 90
_PERCENT_SCALE = 100


def meets_budget(*, covered: int, total: int, minimum: int = DEFAULT_MINIMUM) -> bool:
    """Accept empty categories, reject invalid counts, and require at least `minimum` percent.

    The ratio uses integer arithmetic (`covered * 100 >= total * minimum`).
    Exactly `minimum` percent passes. Any shortfall fails, including a percent
    that would round to `minimum`. A total of zero is an empty category and
    passes only when `covered` is zero.
    """
    return 0 <= covered <= total and (total == 0 or covered * _PERCENT_SCALE >= total * minimum)


def reported_percent_meets(percent: float, *, minimum: float) -> bool:
    """Return whether a tool-reported percent meets `minimum`.

    Equality passes. The check is strict less-than with no tolerance, so a
    shortfall of `1e-9` fails.
    """
    # `percent >= minimum` rejects NaN. The llvm gates use `<`, which does not.
    return not (percent < minimum)


def llvm_cov_failures(
    summary: object,
    *,
    minimum: float,
    label: str,
    categories: tuple[str, ...],
    display: Literal['exact', 'floor'] = 'exact',
) -> list[str]:
    """Return failure lines for llvm-cov summary metrics under `minimum`.

    A category is skipped when it is missing, not an object, has a non-positive
    count, or has a non-numeric percent. A count of zero is an empty category
    and passes. Booleans are neither counts nor percents. Comparison uses
    `reported_percent_meets` on the tool-reported percent, not a recomputed ratio.

    `display='exact'` renders `{label} {category}: {percent}%`.
    `display='floor'` renders `{label}: {category} {floor(percent)}%`.
    Flooring changes the message only.

    Raises:
        TypeError: When `summary` is not a JSON object.

    """
    if not isinstance(summary, dict):
        msg = f'{label} coverage summary is missing'
        raise TypeError(msg)
    summary_map = cast('dict[str, object]', summary)
    failures: list[str] = []
    for key in categories:
        percent = _metric_percent(summary_map.get(key))
        if percent is None or reported_percent_meets(percent, minimum=minimum):
            continue
        failures.append(_format_failure(label, key, percent, display))
    return failures


def _metric_percent(metric: object) -> float | None:
    """Return a measured percent, or None when the category is empty or unusable."""
    if not isinstance(metric, dict):
        return None
    metric_map = cast('dict[str, object]', metric)
    count = metric_map.get('count')
    percent = metric_map.get('percent')
    if (
        isinstance(count, int)
        and not isinstance(count, bool)
        and count > 0
        and isinstance(percent, int | float)
        and not isinstance(percent, bool)
    ):
        return percent
    return None


def _format_failure(
    label: str, category: str, percent: float, display: Literal['exact', 'floor']
) -> str:
    """Render one llvm-cov failure line. Flooring affects the text only."""
    if display == 'floor':
        return f'{label}: {category} {math.floor(percent)}%'
    return f'{label} {category}: {percent}%'
