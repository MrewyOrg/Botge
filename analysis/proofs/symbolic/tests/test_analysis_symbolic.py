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
    su3_projection_preserves_index_z3,
    verify_embedding_z3,
    verify_spec_mpmath,
    verify_su3_embedding_z3,
    verify_su3d_sympy_z3_mpmath,
    verify_su3iv_spec_mpmath,
)


def test_full_symbolic_verification_passes() -> None:
    """Execute full SymPy, Z3, and 50-digit mpmath check suite."""
    run_all()


def test_z3_rejects_excessive_slices_counterexample() -> None:
    """Verify the Z3 budget invariant fails when `N` can exceed `14`."""
    assert not verify_embedding_z3(pool_size_max=1024, slices_max=15)
    assert not verify_su3_embedding_z3(pool_size_max=1024, width_max=7)


def test_z3_round_trip_spot_checks() -> None:
    """Check nearest-grid projection identity for boundary pool sizes."""
    assert projection_preserves_index_z3(2)
    assert projection_preserves_index_z3(1024)
    assert su3_projection_preserves_index_z3(2)
    assert su3_projection_preserves_index_z3(1024)


def test_mpmath_rejects_corrupted_spec_window() -> None:
    """Ensure corrupting a Lean-exported bound triggers verification failure."""
    spec = deepcopy(load_spec())
    spec['evaluated_rows'][0]['kappa_hi_1e6'] = spec['evaluated_rows'][0]['kappa_lo_1e6']
    with pytest.raises(ValueError, match='kappa out of window'):
        verify_spec_mpmath(spec)

    spec_su3 = deepcopy(load_spec())
    spec_su3['su3_evaluated_rows'][0]['fund_ratio_hi_1e6'] = spec_su3['su3_evaluated_rows'][0][
        'fund_ratio_lo_1e6'
    ]
    with pytest.raises(ValueError, match='fund_ratio out of window'):
        verify_spec_mpmath(spec_su3)

    spec_default = deepcopy(load_spec())
    spec_default['su3_domain']['default_coupling'] = {'beta_num': 5, 'beta_den': 1}
    with pytest.raises(ValueError, match='default_coupling'):
        verify_spec_mpmath(spec_default)

    spec_allowed = deepcopy(load_spec())
    spec_allowed['su3_domain']['allowed_couplings'] = spec_allowed['su3_domain'][
        'allowed_couplings'
    ][:-1]
    with pytest.raises(ValueError, match='allowed_couplings mismatch'):
        verify_spec_mpmath(spec_allowed)

    spec_su3d = deepcopy(load_spec())
    spec_su3d['su3d_evaluated_rows'][0]['sigma_lb_hi_1e6'] = spec_su3d['su3d_evaluated_rows'][0][
        'sigma_lb_lo_1e6'
    ]
    with pytest.raises(ValueError, match='sigma_lb out of window'):
        verify_su3d_sympy_z3_mpmath(spec_su3d)

    spec_su3d_len = deepcopy(load_spec())
    spec_su3d_len['su3d_evaluated_rows'] = spec_su3d_len['su3d_evaluated_rows'][:-1]
    with pytest.raises(ValueError, match='Expected 6 Part III rows'):
        verify_su3d_sympy_z3_mpmath(spec_su3d_len)

    spec_iv_neg = deepcopy(load_spec())
    spec_iv_neg['su3iv_evaluated_rows'][6]['val_hi_1e6'] = spec_iv_neg['su3iv_evaluated_rows'][6][
        'val_lo_1e6'
    ]
    with pytest.raises(ValueError, match='Part IV row 7'):
        verify_su3iv_spec_mpmath(spec_iv_neg)

    spec_iv_pos = deepcopy(load_spec())
    spec_iv_pos['su3iv_evaluated_rows'][0]['val_lo_1e6'] = spec_iv_pos['su3iv_evaluated_rows'][0][
        'val_hi_1e6'
    ]
    with pytest.raises(ValueError, match='Part IV row 1'):
        verify_su3iv_spec_mpmath(spec_iv_pos)

    spec_iv_len = deepcopy(load_spec())
    spec_iv_len['su3iv_evaluated_rows'] = spec_iv_len['su3iv_evaluated_rows'][:-1]
    with pytest.raises(ValueError, match='Expected 9 Part IV rows'):
        verify_su3iv_spec_mpmath(spec_iv_len)
