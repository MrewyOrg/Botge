"""Tests and counterexample checks for `verify_analysis_symbolic`."""

from __future__ import annotations

import sys
from copy import deepcopy
from pathlib import Path

import pytest

SYMBOLIC_DIR = Path(__file__).resolve().parents[1]
if str(SYMBOLIC_DIR) not in sys.path:
    sys.path.insert(0, str(SYMBOLIC_DIR))

from verify_analysis_symbolic import (  # noqa: E402
    load_spec,
    projection_preserves_index_z3,
    run_all,
    verify_embedding_z3,
    verify_spec_mpmath,
)


def test_full_symbolic_verification_passes() -> None:
    """Execute full SymPy, Z3, and 50-digit mpmath check suite."""
    run_all()


def test_z3_rejects_excessive_slices_counterexample() -> None:
    """Verify the Z3 budget invariant fails when `N` can exceed `14`."""
    assert not verify_embedding_z3(pool_size_max=1024, slices_max=15)


def test_z3_round_trip_spot_checks() -> None:
    """Check nearest-grid projection identity for boundary pool sizes."""
    assert projection_preserves_index_z3(2)
    assert projection_preserves_index_z3(1024)


def test_mpmath_rejects_corrupted_spec_window() -> None:
    """Ensure corrupting a Lean-exported bound triggers verification failure."""
    spec = deepcopy(load_spec())
    spec['evaluated_rows'][0]['kappa_hi_1e6'] = spec['evaluated_rows'][0]['kappa_lo_1e6']
    with pytest.raises(ValueError, match='kappa out of window'):
        verify_spec_mpmath(spec)
