"""Keep coverage thresholds exact, including empty and invalid measurement categories."""

import math

import pytest
from botge_dev.ci.coverage import check_report
from botge_dev.ci.coverage import meets_budget as ci_meets_budget
from botge_dev.core.coverage import (
    llvm_cov_failures,
    meets_budget,
    reported_percent_meets,
)


def test_budget_helper_is_shared() -> None:
    """The Python gate uses the shared budget helper."""
    assert ci_meets_budget is meets_budget


@pytest.mark.parametrize(
    ('covered', 'total', 'expected'),
    [
        (90, 100, True),
        (89, 100, False),
        (8999, 10000, False),
        (9, 10, True),
        (0, 0, True),
        (1, 0, False),
        (-1, 10, False),
        (11, 10, False),
        (0, 10, False),
    ],
)
def test_budget_boundary_and_invalid_counts(*, covered: int, total: int, expected: bool) -> None:
    """Exactly 90% passes; below-threshold, negative and over-counted data fail."""
    assert meets_budget(covered=covered, total=total) is expected


def test_budget_does_not_round_up_to_the_minimum() -> None:
    """A ratio whose nearest percent is 90 still fails when it is under 90."""
    assert round(100 * 895 / 1000) == 90
    assert meets_budget(covered=True, total=1) is False
    assert meets_budget(covered=1, total=True) is False
    assert meets_budget(covered=1, total=1, minimum=True) is False
    assert meets_budget(covered=895, total=1000) is False
    assert meets_budget(covered=95, total=100, minimum=95) is True
    assert meets_budget(covered=94, total=100, minimum=95) is False


def test_budget_rejects_the_old_windows_epsilon_window() -> None:
    """A true ratio in `[90 - 1e-9, 90)` fails integer comparison.

    `percent + 1e-9 < 90` used to accept this window. Float error around 90 is
    far smaller than `1e-9`, so an exact 90% ratio still passes.
    """
    covered = 90 * 10**9 - 1
    total = 100 * 10**9
    percent = 100 * covered / total
    old_windows_fails = percent + 1e-9 < 90
    assert old_windows_fails is False
    assert meets_budget(covered=covered, total=total) is False
    exact = 90 * 10**9
    assert meets_budget(covered=exact, total=total) is True
    assert (100 * exact / total < 90) is False


def test_reported_percent_is_strict_and_has_no_epsilon() -> None:
    """Exactly the minimum passes. A shortfall of 1e-9 fails, unlike `percent + 1e-9`."""
    assert reported_percent_meets(90, minimum=90) is True
    assert reported_percent_meets(90.0, minimum=90) is True
    assert reported_percent_meets(95, minimum=95) is True
    assert reported_percent_meets(94.999, minimum=95) is False
    near = 90 - 1e-9
    old_windows_fails = near + 1e-9 < 90
    assert old_windows_fails is False
    assert reported_percent_meets(near, minimum=90) is False
    # A malformed NaN percent fails instead of slipping through a `<` comparison.
    assert reported_percent_meets(math.nan, minimum=90) is False


def test_llvm_cov_boundaries() -> None:
    """Exactly 90% passes. Just below, empty, and missing categories stay distinct."""
    exact = {
        'lines': {'count': 10, 'percent': 90},
        'regions': {'count': 10, 'percent': 90.0},
        'functions': {'count': 1, 'percent': 100},
        'branches': {'count': 0, 'percent': 0},
    }
    assert (
        llvm_cov_failures(
            exact,
            minimum=90,
            label='File.swift',
            categories=('lines', 'regions', 'functions', 'branches'),
            display='floor',
        )
        == []
    )
    under = {'lines': {'count': 10, 'percent': 89.999}, 'regions': {'count': 4, 'percent': 89.9}}
    assert llvm_cov_failures(
        under, minimum=90, label='File.swift', categories=('lines', 'regions'), display='floor'
    ) == ['File.swift: lines 89%', 'File.swift: regions 89%']
    assert llvm_cov_failures(under, minimum=90, label='a.rs', categories=('lines',)) == [
        'a.rs lines: 89.999%'
    ]
    assert math.floor(89.999) == 89
    empty_only = {
        'lines': {'count': 0, 'percent': 0},
        'regions': {'count': 0, 'percent': 0},
    }
    assert (
        llvm_cov_failures(
            empty_only,
            minimum=90,
            label='a.rs',
            categories=('lines', 'regions'),
        )
        == []
    )
    with pytest.raises(TypeError, match='is missing'):
        llvm_cov_failures(
            empty_only,
            minimum=90,
            label='a.rs',
            categories=('lines', 'regions', 'missing'),
        )
    for bad_metric in (
        {'lines': 'not-a-dict'},
        {'lines': {'count': True, 'percent': 0}},
        {'lines': {'count': 4, 'percent': True}},
        {'lines': {'count': 4, 'percent': '0'}},
    ):
        with pytest.raises(TypeError):
            llvm_cov_failures(bad_metric, minimum=90, label='a.rs', categories=('lines',))
    with pytest.raises(ValueError, match='non-negative'):
        llvm_cov_failures(
            {'lines': {'count': -1, 'percent': 0}},
            minimum=90,
            label='a.rs',
            categories=('lines',),
        )
    malformed = {'lines': {'count': 4, 'percent': math.nan}}
    assert llvm_cov_failures(
        malformed, minimum=90, label='File.swift', categories=('lines',), display='floor'
    ) == ['File.swift: lines nan%']
    assert llvm_cov_failures(malformed, minimum=90, label='a.rs', categories=('lines',)) == [
        'a.rs lines: nan%'
    ]
    with pytest.raises(TypeError, match='coverage summary is missing'):
        llvm_cov_failures([], minimum=90, label='a.rs', categories=('lines',))


def test_python_report_exact_and_rounded_boundary() -> None:
    """The Python gate passes 9/10 and rejects 895/1000, which rounds to 90."""

    def report(covered: int, total: int) -> dict[str, object]:
        return {
            'meta': {'branch_coverage': True},
            'files': {
                'mod.py': {
                    'summary': {
                        'num_statements': total,
                        'covered_lines': covered,
                        'num_branches': 0,
                        'covered_branches': 0,
                    }
                }
            },
        }

    assert check_report(report(9, 10)) == []
    assert check_report(report(895, 1000)) == ['mod.py lines: 895/1000 below 90%']
    assert check_report(report(8999, 10000)) == ['mod.py lines: 8999/10000 below 90%']
