"""Unit test for `symbolic_quadratic_gauss`."""

import contextlib
import io
import unittest

from symbolic_quadratic_gauss import verify_quadratic_gauss


class QuadraticGaussTests(unittest.TestCase):
    """Run the quadratic Gauss sum and propagator symbolic verification."""

    def test_quadratic_gauss_checks_pass(self) -> None:
        """All `U_quad`, decimation (`r >= 2`), and Landsberg-Schaar checks pass."""
        with contextlib.redirect_stdout(io.StringIO()) as stdout:
            verify_quadratic_gauss()
        self.assertEqual(stdout.getvalue(), 'Theorem thm:talbot-gauss (SymPy, Z3): passed\n')
