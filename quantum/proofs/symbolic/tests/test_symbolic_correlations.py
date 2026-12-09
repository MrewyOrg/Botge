"""Check that the Fejér kernel is a probability distribution."""

import contextlib
import io
import unittest

from symbolic_correlations import verify_correlations


class CorrelationTests(unittest.TestCase):
    """Run the sampling-law check."""

    def test_correlation_checks_hold(self) -> None:
        """The Fejér kernel on widths 2, 4 and 8 sums to one."""
        with contextlib.redirect_stdout(io.StringIO()) as stdout:
            verify_correlations()
        self.assertEqual(stdout.getvalue(), 'Corollary cor:sampling (SymPy): passed\n')
