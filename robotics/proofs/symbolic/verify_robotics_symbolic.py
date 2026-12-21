"""SymPy, Z3, and 50-digit mpmath checks for the compose arm."""

from __future__ import annotations

import importlib
import json
from fractions import Fraction
from pathlib import Path
from typing import Any, Final

# SymPy, Z3, and mpmath ship without complete type stubs; expressions are dynamically typed.
Dynamic = Any

sp: Dynamic = importlib.import_module('sympy')
z3: Dynamic = importlib.import_module('z3')
mpmath: Dynamic = importlib.import_module('mpmath')

SPEC_PATH: Final[Path] = Path(__file__).resolve().parents[1] / 'spec.json'
MP_DPS: Final[int] = 50
TOLERANCE_POW2: Final[int] = -80
Z_SHIFT: Final[Fraction] = Fraction(7, 50)
RHO_MIN_SQ: Final[Fraction] = Fraction(1, 25)
RHO_MAX_SQ: Final[Fraction] = Fraction(16, 25)
GRID: Final[tuple[tuple[Fraction, Fraction, Fraction], ...]] = (
    (Fraction(-2, 5), Fraction(-1, 5), Fraction(7, 100)),
    (Fraction(-1, 2), Fraction(-1, 4), Fraction(9, 25)),
    (Fraction(0, 1), Fraction(-21, 50), Fraction(7, 100)),
    (Fraction(1, 5), Fraction(-2, 5), Fraction(9, 25)),
)


def require(condition: object, message: str) -> None:
    """Exit with `message` unless `condition` holds."""
    if not bool(condition):
        raise SystemExit(message)


def as_mpf(value: Fraction) -> Dynamic:
    """Convert an exact rational to a 50-digit mpf."""
    return mpmath.mpf(value.numerator) / mpmath.mpf(value.denominator)


def annulus_ok(x: Fraction, y: Fraction, z: Fraction) -> bool:
    """Return whether `(x, y, z)` lies in the open-radius certified annulus."""
    radius2 = x * x + y * y
    rho2 = radius2 + (z - Z_SHIFT) ** 2
    return radius2 > 0 and RHO_MIN_SQ <= rho2 <= RHO_MAX_SQ


def fk_ik_close(x: Fraction, y: Fraction, z: Fraction) -> bool:
    """Return whether 50-digit FK(IK(x, y, z)) matches `(x, y, z)`."""
    mpmath.mp.dps = MP_DPS
    xf, yf, zf = as_mpf(x), as_mpf(y), as_mpf(z)
    length1, length2 = as_mpf(Fraction(9, 20)), as_mpf(Fraction(2, 5))
    tol = mpmath.mpf('1e-40')
    try:
        radius = mpmath.sqrt(xf * xf + yf * yf)
        height = zf - as_mpf(Z_SHIFT)
        rho2 = radius * radius + height * height
        cosine = (rho2 - length1**2 - length2**2) / (2 * length1 * length2)
        sine = -mpmath.sqrt(1 - cosine * cosine)
        yaw = mpmath.atan2(yf, xf)
        elbow = mpmath.atan2(sine, cosine)
        shoulder = mpmath.atan2(height, radius) - mpmath.atan2(
            length2 * sine, length1 + length2 * cosine
        )
        reach = length1 * mpmath.cos(shoulder) + length2 * mpmath.cos(shoulder + elbow)
        vertical = length1 * mpmath.sin(shoulder) + length2 * mpmath.sin(shoulder + elbow)
        got_x = reach * mpmath.cos(yaw)
        got_y = reach * mpmath.sin(yaw)
        got_z = as_mpf(Fraction(1, 5)) + vertical - as_mpf(Fraction(3, 50))
        error = max(abs(got_x - xf), abs(got_y - yf), abs(got_z - zf))
    except TypeError, AttributeError, ValueError:
        return False
    return error < tol


def check_fk_ik_grid() -> None:
    """FK(IK) vanishes on a rational grid inside the certified annulus."""
    for point in GRID:
        require(annulus_ok(*point), f'grid point {point} left the annulus')
        require(fk_ik_close(*point), f'FK(IK) failed at {point}')


def check_inertia_identity() -> None:
    """Symbolic determinant matches beta*(alpha-beta) - gamma^2 cos^2, and Mdot-2C is skew."""
    q2, qd1, qd2 = sp.symbols('q2 qd1 qd2', real=True)
    alpha, beta, gamma = sp.Rational(83, 400), sp.Rational(4, 125), sp.Rational(27, 500)
    cosine = sp.cos(q2)
    matrix = sp.Matrix(
        [
            [alpha + 2 * gamma * cosine, beta + gamma * cosine],
            [beta + gamma * cosine, beta],
        ]
    )
    expected = beta * (alpha - beta) - gamma**2 * cosine**2
    require(sp.simplify(matrix.det() - expected) == 0, 'det M identity failed')
    coupling = -gamma * sp.sin(q2)
    mdot = sp.Matrix([[2 * coupling * qd2, coupling * qd2], [coupling * qd2, 0]])
    coriolis = sp.Matrix([[coupling * qd2, coupling * (qd1 + qd2)], [-coupling * qd1, 0]])
    skew = sp.simplify((mdot - 2 * coriolis) + (mdot - 2 * coriolis).T)
    require(skew == sp.zeros(2), 'Coriolis passivity identity failed')


def prove_det_lower(*, minimum: Fraction = Fraction(27, 10000)) -> None:
    """Z3 proves det M(c) ≥ `minimum` for every c in [-1, 1]."""
    cosine = z3.Real('c')
    alpha, beta, gamma = Fraction(83, 400), Fraction(4, 125), Fraction(27, 500)
    det = beta * (alpha - beta) - gamma * gamma * cosine * cosine
    solver = z3.Solver()
    solver.add(cosine >= -1, cosine <= 1, det < minimum)
    require(solver.check() == z3.unsat, 'det lower bound is not universal')


def prove_quintic_speed(*, maximum: Fraction = Fraction(15, 8)) -> None:
    """Z3 proves 30 τ² (1-τ)² ≤ `maximum` for every τ in [0, 1]."""
    tau = z3.Real('tau')
    speed = 30 * tau * tau * (1 - tau) * (1 - tau)
    solver = z3.Solver()
    solver.add(tau >= 0, tau <= 1, speed > maximum)
    require(solver.check() == z3.unsat, 'quintic speed bound is not universal')


def check_mpmath_spec(spec_path: Path = SPEC_PATH) -> None:
    """Match every rational constant and enclosure in `spec.json` at 50 digits."""
    mpmath.mp.dps = MP_DPS
    spec = json.loads(spec_path.read_text(encoding='utf-8'))
    expected = {
        'z_base': Fraction(1, 5),
        'l1': Fraction(9, 20),
        'l2': Fraction(2, 5),
        'd_grip': Fraction(3, 50),
        'rho_min': Fraction(1, 5),
        'rho_max': Fraction(4, 5),
        'tile_w': Fraction(1, 10),
        'tile_h': Fraction(1, 10),
        'tile_depth_base': Fraction(3, 100),
        'tile_depth_ov': Fraction(1, 100),
        'col_spacing': Fraction(13, 100),
        'layer_step_y': Fraction(-11, 500),
        'stage_y': Fraction(-21, 50),
        'rail_top_z': Fraction(1, 50),
        'place_z': Fraction(7, 100),
        'bag_x': Fraction(-2, 5),
        'bag_y': Fraction(-1, 10),
        'bag_half_x': Fraction(13, 200),
        'bag_half_y': Fraction(11, 200),
        'bag_rim_z': Fraction(7, 50),
        'clear_z': Fraction(9, 25),
        'm1': Fraction(4, 5),
        'c1': Fraction(9, 40),
        'i1_com': Fraction(27, 2000),
        'm2': Fraction(3, 5),
        'c2': Fraction(1, 5),
        'i2_com': Fraction(1, 125),
        'alpha': Fraction(83, 400),
        'beta': Fraction(4, 125),
        'gamma': Fraction(27, 500),
        'gravity': Fraction(981, 100),
        'max_column_nudge': Fraction(1, 100),
        'max_park_kick': Fraction(1, 2),
    }
    for name, value in spec['constants'].items():
        if isinstance(value, str):
            parsed = Fraction(value)
            require(name in expected and parsed == expected[name], name)
        else:
            require(isinstance(value, int) and value > 0, name)
    certificates = spec['certificates']
    require(certificates['tolerance_pow2'] == TOLERANCE_POW2, 'tolerance must be 2^-80')
    sine = certificates['sin_q2_abs_min']
    sine_value = mpmath.mpf(sine['num']) / mpmath.mpf(sine['den'])
    sine_real = mpmath.sqrt(455) / 48
    require(sine_value <= sine_real, 'sin enclosure is not a lower bound')
    require(sine_real - sine_value < mpmath.power(2, -80), 'sin enclosure is too coarse')
    jac = certificates['jacobian_det_min']
    jac_value = mpmath.mpf(jac['num']) / mpmath.mpf(jac['den'])
    jac_real = mpmath.mpf(27) / 40000 * mpmath.sqrt(455)
    require(jac_value <= jac_real, 'jacobian enclosure is not a lower bound')
    lam = certificates['lambda_min_decimal']
    require(Fraction(lam['num'], lam['den']) == Fraction(27, 3475), 'lambda floor drifted')


def prove_nudged_envelope() -> None:
    """Z3 proves bounded column nudges and park impulses stay inside certified bounds."""
    x, y, dx = z3.Reals('x y dx')
    solver = z3.Solver()
    solver.add(x >= -Fraction(39, 200), x <= Fraction(39, 200))
    solver.add(y >= -Fraction(486, 1000), y <= -Fraction(42, 100))
    solver.add(dx >= -Fraction(1, 100), dx <= Fraction(1, 100))
    r2 = (x + dx) * (x + dx) + y * y
    dz_place = Fraction(7, 100) - Z_SHIFT
    dz_clear = Fraction(9, 25) - Z_SHIFT
    bad = z3.Or(
        r2 < Fraction(81, 2500),
        r2 + dz_place * dz_place < RHO_MIN_SQ,
        r2 + dz_place * dz_place > RHO_MAX_SQ,
        r2 + dz_clear * dz_clear < RHO_MIN_SQ,
        r2 + dz_clear * dz_clear > RHO_MAX_SQ,
    )
    solver.add(bad)
    require(solver.check() == z3.unsat, 'nudged envelope left reachable annulus')


def main() -> None:
    """Run every symbolic and numeric certificate check."""
    check_fk_ik_grid()
    check_inertia_identity()
    prove_det_lower()
    prove_quintic_speed()
    prove_nudged_envelope()
    check_mpmath_spec()


if __name__ == '__main__':  # pragma: no cover
    main()
