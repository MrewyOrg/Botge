"""Keep coverage thresholds exact, including empty and invalid measurement categories."""

import pytest
from botge_dev.ci.coverage import meets_budget


@pytest.mark.parametrize(
    ('covered', 'total', 'expected'),
    [
        (90, 100, True),
        (89, 100, False),
        (8999, 10000, False),
        (0, 0, True),
        (1, 0, False),
        (-1, 10, False),
        (11, 10, False),
    ],
)
def test_budget_boundary_and_invalid_counts(*, covered: int, total: int, expected: bool) -> None:
    """Exactly 90% passes; below-threshold, negative and over-counted data fail."""
    assert meets_budget(covered=covered, total=total) is expected
