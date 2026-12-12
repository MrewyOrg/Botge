"""Check `thm:rejection` and that a weaker acceptance floor has a counterexample."""

import contextlib
import io
import unittest

from symbolic_rejection import acceptance_floor_holds, verify_rejection


class RejectionTests(unittest.TestCase):
    """Run the rejection-sampling checks and a broken floor."""

    def test_partial_sums_limits_and_floor_hold(self) -> None:
        """Every `thm:rejection` step passes."""
        with contextlib.redirect_stdout(io.StringIO()) as stdout:
            verify_rejection()
        self.assertEqual(stdout.getvalue(), 'Theorem thm:rejection (SymPy, Z3): passed\n')

    def test_weaker_quadrant_floor_has_a_counterexample(self) -> None:
        """`p_A ≥ (1 + c) / 5` cannot guarantee the scheduled acceptance floor."""
        self.assertTrue(acceptance_floor_holds())
        self.assertFalse(acceptance_floor_holds(quadrant_divisor=5))
