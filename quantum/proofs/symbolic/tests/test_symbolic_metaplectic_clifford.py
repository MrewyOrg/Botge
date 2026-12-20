"""Unit test for `symbolic_metaplectic_clifford`."""

import contextlib
import io
import unittest

from symbolic_metaplectic_clifford import verify_metaplectic_clifford


class MetaplecticCliffordTests(unittest.TestCase):
    """Run the metaplectic Clifford symbolic verification."""

    def test_metaplectic_clifford_checks_pass(self) -> None:
        """All metaplectic braid and `SL_2(Z/NZ)` Weyl covariance checks pass."""
        with contextlib.redirect_stdout(io.StringIO()) as stdout:
            verify_metaplectic_clifford()
        self.assertEqual(stdout.getvalue(), 'Theorem thm:metaplectic (SymPy): passed\n')
