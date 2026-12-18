"""Counterexamples and the happy path for the compose-arm symbolic verifier."""

from __future__ import annotations

import json
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
from typing import Any, cast

import pytest
import verify_robotics_symbolic as symbolic
from verify_robotics_symbolic import (
    SPEC_PATH as SPEC,
)
from verify_robotics_symbolic import (
    annulus_ok,
    check_fk_ik_grid,
    check_inertia_identity,
    check_mpmath_spec,
    fk_ik_close,
    main,
    prove_det_lower,
    prove_quintic_speed,
)
from verify_robotics_symbolic import (
    sp as symbolic_sp,
)


def _load() -> dict[str, Any]:
    return cast('dict[str, Any]', json.loads(SPEC.read_text(encoding='utf-8')))


def _write(tmp_path: Path, spec: dict[str, Any]) -> Path:
    path = tmp_path / 'spec.json'
    path.write_text(json.dumps(spec), encoding='utf-8')
    return path


def test_symbolic_suite_passes() -> None:
    """FK, inertia, Z3 bounds, and the exported spec all hold."""
    main()


def test_annulus_and_forward_inverse_edges(monkeypatch: pytest.MonkeyPatch) -> None:
    """Points outside the annulus, and a complex elbow, are rejected."""
    inside = (Fraction(-2, 5), Fraction(-1, 10), Fraction(7, 100))
    assert annulus_ok(*inside)
    assert fk_ik_close(*inside)
    assert not annulus_ok(Fraction(0), Fraction(0), Fraction(7, 100))
    assert not annulus_ok(Fraction(1, 100), Fraction(0), Fraction(7, 50))
    assert not annulus_ok(Fraction(1), Fraction(0), Fraction(7, 50))
    assert not fk_ik_close(Fraction(5), Fraction(0), Fraction(7, 50))
    real_cos = symbolic.mpmath.cos

    def _shifted(value: object) -> object:
        return real_cos(value) + 1

    monkeypatch.setattr(symbolic.mpmath, 'cos', _shifted)
    assert not fk_ik_close(*inside)


def test_grid_rejects_a_point_that_leaves_the_certificate(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The grid check stops on an annulus miss and on an FK miss."""

    def _reject(*_args: object) -> bool:
        return False

    def _accept(*_args: object) -> bool:
        return True

    monkeypatch.setattr('verify_robotics_symbolic.annulus_ok', _reject)
    with pytest.raises(SystemExit, match='annulus'):
        check_fk_ik_grid()
    monkeypatch.setattr('verify_robotics_symbolic.annulus_ok', _accept)
    monkeypatch.setattr('verify_robotics_symbolic.fk_ik_close', _reject)
    with pytest.raises(SystemExit, match='FK\\(IK\\)'):
        check_fk_ik_grid()


def test_inertia_identity_rejects_a_broken_simplification(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A non-zero simplification fails the determinant, then the skew check."""

    def _always_one(_expr: object) -> object:
        return symbolic_sp.Integer(1)

    monkeypatch.setattr(symbolic_sp, 'simplify', _always_one)
    with pytest.raises(SystemExit, match='det M'):
        check_inertia_identity()

    calls = {'count': 0}

    def _second_fails(_expr: object) -> object:
        calls['count'] += 1
        if calls['count'] == 1:
            return symbolic_sp.Integer(0)
        return symbolic_sp.Integer(1)

    monkeypatch.setattr(symbolic_sp, 'simplify', _second_fails)
    with pytest.raises(SystemExit, match='Coriolis'):
        check_inertia_identity()


def test_z3_bounds_reject_a_shifted_threshold() -> None:
    """A threshold on the wrong side of the polynomial is satisfiable."""
    with pytest.raises(SystemExit, match='det lower'):
        prove_det_lower(minimum=Fraction(1))
    with pytest.raises(SystemExit, match='quintic'):
        prove_quintic_speed(maximum=Fraction(0))


def test_mpmath_rejects_a_drifted_spec(tmp_path: Path) -> None:
    """Each exported constant and enclosure is checked, including its failure."""
    unknown = deepcopy(_load())
    constants = cast('dict[str, object]', unknown['constants'])
    constants['extra'] = '1/2'
    with pytest.raises(SystemExit, match='extra'):
        check_mpmath_spec(_write(tmp_path, unknown))

    shifted = deepcopy(_load())
    cast('dict[str, object]', shifted['constants'])['l1'] = '1/2'
    with pytest.raises(SystemExit, match='l1'):
        check_mpmath_spec(_write(tmp_path, shifted))

    counted = deepcopy(_load())
    cast('dict[str, object]', counted['constants'])['min_emotes'] = 0
    with pytest.raises(SystemExit, match='min_emotes'):
        check_mpmath_spec(_write(tmp_path, counted))

    coarse_pow = deepcopy(_load())
    cast('dict[str, object]', coarse_pow['certificates'])['tolerance_pow2'] = -40
    with pytest.raises(SystemExit, match='tolerance'):
        check_mpmath_spec(_write(tmp_path, coarse_pow))

    sine_high = deepcopy(_load())
    sine = cast(
        'dict[str, int]',
        cast('dict[str, object]', sine_high['certificates'])['sin_q2_abs_min'],
    )
    sine['num'] = sine['den']
    with pytest.raises(SystemExit, match='sin enclosure is not a lower bound'):
        check_mpmath_spec(_write(tmp_path, sine_high))

    sine_coarse = deepcopy(_load())
    sine_lo = cast(
        'dict[str, int]',
        cast('dict[str, object]', sine_coarse['certificates'])['sin_q2_abs_min'],
    )
    sine_lo['num'] = 1
    with pytest.raises(SystemExit, match='too coarse'):
        check_mpmath_spec(_write(tmp_path, sine_coarse))

    jac_high = deepcopy(_load())
    jac = cast(
        'dict[str, int]',
        cast('dict[str, object]', jac_high['certificates'])['jacobian_det_min'],
    )
    jac['num'] = jac['den']
    with pytest.raises(SystemExit, match='jacobian'):
        check_mpmath_spec(_write(tmp_path, jac_high))

    lam = deepcopy(_load())
    cast('dict[str, object]', lam['certificates'])['lambda_min_decimal'] = {'num': 1, 'den': 2}
    with pytest.raises(SystemExit, match='lambda'):
        check_mpmath_spec(_write(tmp_path, lam))
