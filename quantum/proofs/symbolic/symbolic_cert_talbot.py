"""50-digit check of the non-dyadic `N = 16` Talbot certificate (`prop:talbot-certificate`)."""

import importlib

from symbolic_support import DIGITS, Dynamic, require

__all__ = ['verify_cert_talbot']

_mp: Dynamic = importlib.import_module('mpmath')

# Exact enclosures from quantum/proofs/lean/BotgeLean/CertTalbot.lean.
CERT_CASES: tuple[tuple[int, int | None, tuple[float, float], tuple[float, float]], ...] = (
    (3, 8, (187472515 / 1e7, 187472525 / 1e7), (5041651 / 1e6, 5041652 / 1e6)),
    (5, 8, (459437555 / 1e7, 459437565 / 1e7), (6092864 / 1e6, 6092865 / 1e6)),
    (7, None, (828973715 / 1e7, 828973725 / 1e7), (6835764 / 1e6, 6835765 / 1e6)),
    (10, 0, (439696645 / 1e7, 439696655 / 1e7), (6143570 / 1e6, 6143571 / 1e6)),
)
ANTIPODAL_PAIRINGS: dict[tuple[int, int], tuple[tuple[int, int], ...]] = {
    (3, 8): ((0, 3), (1, 2), (4, 5), (6, 9), (7, 8), (10, 11), (12, 15), (13, 14)),
    (5, 8): ((0, 5), (1, 4), (2, 3), (6, 9), (7, 8), (10, 15), (11, 14), (12, 13)),
    (10, 0): ((0, 5), (1, 4), (2, 3), (6, 9), (7, 8), (10, 15), (11, 14), (12, 13)),
}


def verify_cert_talbot() -> None:
    """Check zero sites and `PR_2D` / `H_2D` enclosures at `tau in {1/3, 1/5, 1/7, 1/10}`."""
    old_dps = _mp.mp.dps
    _mp.mp.dps = DIGITS
    try:
        for (q, y), pairs in ANTIPODAL_PAIRINGS.items():
            seen = sorted(idx for pair in pairs for idx in pair)
            require(seen == list(range(16)), f'invalid antipodal partition for q={q}, y={y}')
            for m1, m2 in pairs:
                a1 = q * y * m1 + 16 * m1 * m1
                a2 = q * y * m2 + 16 * m2 * m2
                require(
                    (a2 - a1) % (16 * q) == 8 * q,
                    f'antipodal phase mismatch q={q}, y={y}, pair=({m1},{m2})',
                )
        for q, zero_site, (pr_lo, pr_hi), (h_lo, h_hi) in CERT_CASES:
            probs: list[Dynamic] = []
            for y in range(16):
                amp = _mp.mpc(0)
                for m in range(16):
                    phase = -2 * _mp.pi * 1j * (_mp.mpf(y * m) / 16 + _mp.mpf(m * m) / q)
                    amp += _mp.exp(phase)
                probs.append(abs(amp / 16) ** 2)
            if zero_site is not None:
                require(
                    probs[zero_site] < _mp.mpf('1e-45'),
                    f'expected zero site q={q}, y={zero_site}',
                )
            for y, prob in enumerate(probs):
                if y != zero_site:
                    require(prob > _mp.mpf('1e-3'), f'unexpected tiny probability q={q}, y={y}')
            pr1 = 1 / sum(prob * prob for prob in probs)
            pr2 = pr1 * pr1
            h1 = sum(-prob * _mp.log(prob, 2) for y, prob in enumerate(probs) if y != zero_site)
            h2 = 2 * h1
            require(
                _mp.mpf(str(pr_lo)) < pr2 < _mp.mpf(str(pr_hi)),
                f'PR_2D out of certified window at q={q}: {pr2}',
            )
            require(
                _mp.mpf(str(h_lo)) < h2 < _mp.mpf(str(h_hi)),
                f'H_2D out of certified window at q={q}: {h2}',
            )
    finally:
        _mp.mp.dps = old_dps
    print('Proposition prop:talbot-certificate (mpmath 50d): passed')
