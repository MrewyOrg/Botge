"""Cover failure reporting, zero detection and the schedule."""

import unittest

from symbolic_support import SCHEDULE_LEVELS, is_zero, require, schedule_shift, sp


class SupportTests(unittest.TestCase):
    """Check the helpers every symbolic module builds on."""

    def test_require_stops_with_its_message(self) -> None:
        """A false condition stops the run; a true one passes silently."""
        require(condition=True, message='unused')
        with self.assertRaisesRegex(SystemExit, 'broken claim'):
            require(condition=0, message='broken claim')

    def test_is_zero_simplifies_before_comparing(self) -> None:
        """`sin² + cos² - 1` is zero only after simplification; a free symbol is not."""
        x = sp.symbols('x', real=True)
        self.assertTrue(is_zero(sp.sin(x) ** 2 + sp.cos(x) ** 2 - 1))
        self.assertFalse(is_zero(x))

    def test_schedule_runs_from_a_quarter_to_three_eighths(self) -> None:
        """`s_L = (L + 9) / 40` is exact and spans `[1/4, 3/8]` over the six levels."""
        shifts = [schedule_shift(level) for level in SCHEDULE_LEVELS]
        self.assertEqual(shifts[0], sp.Rational(1, 4))
        self.assertEqual(shifts[-1], sp.Rational(3, 8))
