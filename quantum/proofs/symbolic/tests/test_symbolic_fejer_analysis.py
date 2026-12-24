"""Check Fejer harmonic analysis, O(N^-2) continuum limits, and Renyi hierarchy."""

import contextlib
import io
import unittest

from symbolic_fejer_analysis import verify_fejer_analysis


class FejerAnalysisTests(unittest.TestCase):
    """Run the Fejer harmonic-analysis symbolic verification."""

    def test_fejer_analysis_checks_pass(self) -> None:
        """All characteristic function, Parseval, continuum, and Renyi checks pass."""
        with contextlib.redirect_stdout(io.StringIO()) as stdout:
            verify_fejer_analysis()
        self.assertEqual(
            stdout.getvalue(),
            'Fejer harmonic analysis and Renyi hierarchy (SymPy): passed\n',
        )
