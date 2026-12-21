"""SymPy, Z3, and 50-digit mpmath verification for `orbital/proofs/spec.json`."""

from __future__ import annotations

import importlib
import json
from fractions import Fraction
from pathlib import Path
from typing import Any, cast

# SymPy, Z3, and mpmath ship without complete type stubs; expressions are dynamically typed.
Dynamic = Any
mp: Dynamic = importlib.import_module('mpmath')
sp: Dynamic = importlib.import_module('sympy')
z3: Dynamic = importlib.import_module('z3')

REPO_ROOT = Path(__file__).resolve().parents[3]
SPEC_PATH = REPO_ROOT / 'orbital' / 'proofs' / 'spec.json'
EXPECTED_SCENARIO_COUNT = 3


def _require(condition: object, message: str) -> None:
    if not condition:
        raise ValueError(message)


def load_spec(path: Path = SPEC_PATH) -> dict[str, Any]:
    """Load the exported JSON specification."""
    return cast('dict[str, Any]', json.loads(path.read_text(encoding='utf-8')))


def verify_scenarios(spec: dict[str, Any]) -> None:
    """Verify exact rational invariants and Sundman floors for every scenario."""
    scenarios = cast('list[dict[str, Any]]', spec['scenarios'])
    _require(
        len(scenarios) == EXPECTED_SCENARIO_COUNT,
        f'Expected {EXPECTED_SCENARIO_COUNT} scenarios, got {len(scenarios)}',
    )
    for sc in scenarios:
        name = str(sc['name'])
        masses = [Fraction(x) for x in sc['masses']]
        qs = [(Fraction(x), Fraction(y)) for x, y in sc['positions']]
        ps = [(Fraction(x), Fraction(y)) for x, y in sc['momenta']]
        _require(all(m > 0 for m in masses), f'{name}: non-positive mass')
        _require(sum(masses[i] * qs[i][0] for i in range(3)) == 0, f'{name}: com_x != 0')
        _require(sum(masses[i] * qs[i][1] for i in range(3)) == 0, f'{name}: com_y != 0')
        _require(sum(ps[i][0] for i in range(3)) == 0, f'{name}: P_x != 0')
        _require(sum(ps[i][1] for i in range(3)) == 0, f'{name}: P_y != 0')
        ang_mom = sum(qs[i][0] * ps[i][1] - qs[i][1] * ps[i][0] for i in range(3))
        kinetic = sum((ps[i][0] ** 2 + ps[i][1] ** 2) / (2 * masses[i]) for i in range(3))
        inertia = sum(masses[i] * (qs[i][0] ** 2 + qs[i][1] ** 2) for i in range(3))
        inertia_dot = 2 * sum(qs[i][0] * ps[i][0] + qs[i][1] * ps[i][1] for i in range(3))
        _require(ang_mom == Fraction(sc['ang_mom']), f'{name}: ang_mom mismatch')
        _require(kinetic == Fraction(sc['kinetic']), f'{name}: kinetic mismatch')
        _require(inertia == Fraction(sc['inertia']), f'{name}: inertia mismatch')
        _require(inertia_dot == Fraction(sc['inertia_dot']), f'{name}: inertia_dot mismatch')
        _require(
            ang_mom**2 + inertia_dot**2 / 4 <= 2 * inertia * kinetic,
            f'{name}: Sundman inequality failed',
        )
        pair_mass = sum(masses[i] * masses[j] for i in range(3) for j in range(i + 1, 3))
        rho = Fraction(sc['rho'])
        k_const = pair_mass / rho
        floor = (ang_mom**2 / (2 * k_const)) ** 2
        _require(
            floor == Fraction(int(sc['sundman_floor_num']), int(sc['sundman_floor_den'])),
            f'{name}: sundman floor mismatch',
        )
        if name == 'pythagorean':
            u0 = masses[0] * masses[1] / 5 + masses[0] * masses[2] / 4 + masses[1] * masses[2] / 3
            _require(kinetic - u0 == Fraction(sc['exact_energy']), 'pythagorean exact energy')


def verify_symbolic_identities() -> None:
    """Verify Jacobi, Sundman, Gascheau-Routh, Levi-Civita, Yoshida, and Saari identities."""
    t = sp.Symbol('t', real=True)
    ux = sp.Function('ux')(t)
    uy = sp.Function('uy')(t)
    vx = sp.Function('vx')(t)
    vy = sp.Function('vy')(t)
    inertia = ux**2 + uy**2 + vx**2 + vy**2
    s1 = (ux**2 + uy**2 - vx**2 - vy**2) / inertia
    s2 = 2 * (ux * vx + uy * vy) / inertia
    s3 = 2 * (ux * vy - uy * vx) / inertia
    _require(sp.simplify(s1**2 + s2**2 + s3**2 - 1) == 0, 'shape sphere norm')
    i_dot = sp.diff(inertia, t)
    ang = ux * sp.diff(uy, t) - uy * sp.diff(ux, t) + vx * sp.diff(vy, t) - vy * sp.diff(vx, t)
    t2 = sp.diff(ux, t) ** 2 + sp.diff(uy, t) ** 2 + sp.diff(vx, t) ** 2 + sp.diff(vy, t) ** 2
    sdot2 = sp.diff(s1, t) ** 2 + sp.diff(s2, t) ** 2 + sp.diff(s3, t) ** 2
    _require(
        sp.simplify(t2 - (i_dot**2 / (4 * inertia) + ang**2 / inertia + inertia * sdot2 / 4)) == 0,
        'Saari identity',
    )

    # Gascheau-Routh equal-mass factorization
    lam = sp.Symbol('lambda')
    factor_diff = sp.simplify(
        (lam**4 + lam**2 + sp.Rational(9, 4))
        - (lam**2 - sp.sqrt(2) * lam + sp.Rational(3, 2))
        * (lam**2 + sp.sqrt(2) * lam + sp.Rational(3, 2))
    )
    _require(factor_diff == 0, 'Gascheau-Routh equal-mass factorization')

    # Yoshida-4 order equations
    c = sp.cbrt(2)
    w1 = 1 / (2 - c)
    w0 = 1 - 2 * w1
    _require(sp.simplify(2 * w1 + w0 - 1) == 0, 'Yoshida-4 sum')
    _require(sp.simplify(2 * w1**3 + w0**3) == 0, 'Yoshida-4 cubic cancellation')

    # Levi-Civita energy and ODE pullback
    tau = sp.Symbol('tau', real=True)
    a = sp.Function('a')(tau)
    b = sp.Function('b')(tau)
    mu, energy = sp.symbols('mu E', real=True)
    ap, bp = sp.diff(a, tau), sp.diff(b, tau)
    app, bpp = sp.diff(a, tau, 2), sp.diff(b, tau, 2)
    w2 = a**2 + b**2
    zx_dot = (2 * a * ap - 2 * b * bp) / (4 * w2)
    zy_dot = (2 * a * bp + 2 * b * ap) / (4 * w2)
    e_res = sp.simplify(
        4 * w2 * (sp.Rational(1, 2) * (zx_dot**2 + zy_dot**2) - mu / w2 - energy)
        - (sp.Rational(1, 2) * (ap**2 + bp**2) - 4 * energy * w2 - 4 * mu)
    )
    _require(e_res == 0, 'Levi-Civita energy pullback')
    zx_ddot = sp.diff(zx_dot, tau) / (4 * w2)
    rhs_x = -mu * (a**2 - b**2) / w2**3
    num = sp.simplify(
        sp.numer(sp.together(zx_ddot - rhs_x)).subs({app: 8 * energy * a, bpp: 8 * energy * b})
    )
    _require(
        sp.simplify(num.subs(ap**2, 8 * energy * (a**2 + b**2) + 8 * mu - bp**2)) == 0,
        'Levi-Civita ODE pullback',
    )

    # Z3 check: Gascheau-Routh mass parameter beta in (0, 1/3] for all positive masses
    m1, m2, m3 = z3.Real('m1'), z3.Real('m2'), z3.Real('m3')
    solver = z3.Solver()
    solver.add(m1 > 0, m2 > 0, m3 > 0)
    solver.add((m1 * m2 + m1 * m3 + m2 * m3) * 3 > (m1 + m2 + m3) ** 2)
    _require(solver.check() == z3.unsat, 'Gascheau-Routh beta <= 1/3')


def verify_certificates(spec: dict[str, Any]) -> None:
    """Verify every `2^-80` integer enclosure in `spec.json` at 50-digit precision."""
    mp.mp.dps = 50
    certs = cast('dict[str, Any]', spec['certificates'])
    scale = mp.power(2, -int(certs['tolerance_pow2']))

    def check_lo(key: str, target: object) -> None:
        lo = int(certs[key])
        tval = cast('mp.mpf', target)
        _require(mp.mpf(lo) / scale <= tval <= mp.mpf(lo + 1) / scale, f'{key} enclosure')

    check_lo('cbrt2_lo', mp.cbrt(2))
    check_lo('sqrt2_lo', mp.sqrt(2))
    check_lo('sqrt23_27_lo', mp.sqrt(mp.mpf(23) / 27))
    check_lo('sqrt16_5_lo', mp.sqrt(mp.mpf(16) / 5))
    check_lo('sqrt13_5_lo', mp.sqrt(mp.mpf(13) / 5))
    check_lo('sqrt_lag_lo', mp.sqrt(mp.mpf(37633) / 12544))


def verify_all(path: Path = SPEC_PATH) -> None:
    """Run all orbital symbolic, Z3, and 50-digit certificate checks."""
    spec = load_spec(path)
    verify_scenarios(spec)
    verify_symbolic_identities()
    verify_certificates(spec)


if __name__ == '__main__':  # pragma: no cover
    verify_all()
    print('Orbital symbolic, Z3, and 50-digit mpmath checks passed.')
