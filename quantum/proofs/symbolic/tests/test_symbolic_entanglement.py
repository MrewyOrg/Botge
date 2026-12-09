"""Check the `thm:spectral` identities and bounds."""

import contextlib
import io
import unittest

from symbolic_entanglement import verify_entanglement


class EntanglementTests(unittest.TestCase):
    """Run the Dirichlet, normalization and schedule checks."""

    def test_identities_and_bounds_hold(self) -> None:
        """Every `thm:spectral` step passes."""
        with contextlib.redirect_stdout(io.StringIO()) as stdout:
            verify_entanglement()
        self.assertEqual(stdout.getvalue(), 'Theorem thm:spectral (SymPy): passed\n')
