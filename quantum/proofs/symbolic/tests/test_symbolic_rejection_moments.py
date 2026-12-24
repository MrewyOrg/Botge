"""Check rejection-sampling moments, exponential tail, and three-lobe floor."""

import contextlib
import io
import unittest

from symbolic_rejection_moments import (
    exponential_tail_has_counterexample,
    three_lobe_quadrant_bound,
    verify_rejection_moments,
)
from symbolic_support import DIGITS, schedule_shift, sp


class RejectionMomentsTests(unittest.TestCase):
    """Run the rejection-sampling moments symbolic and Z3 verification."""

    def test_rejection_moments_checks_pass(self) -> None:
        """All moment, tail, and three-lobe floor checks pass."""
        with contextlib.redirect_stdout(io.StringIO()) as stdout:
            verify_rejection_moments()
        self.assertEqual(
            stdout.getvalue(),
            'Rejection-sampling moments and three-lobe floor (SymPy, Z3): passed\n',
        )

    def test_tail_bound_unsat_and_three_lobe_exceeds_374(self) -> None:
        """Z3 confirms `0 <= 1 - p <= 1/(1+p)` and three-lobe bound exceeds `0.374`."""
        self.assertFalse(exponential_tail_has_counterexample())
        val = three_lobe_quadrant_bound(4, schedule_shift(6)).evalf(DIGITS)
        self.assertGreater(val, sp.Rational(374, 1000))
