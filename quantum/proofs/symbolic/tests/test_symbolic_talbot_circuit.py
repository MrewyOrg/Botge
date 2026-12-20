"""Unit test for `symbolic_talbot_circuit`."""

import contextlib
import io
import unittest

from symbolic_talbot_circuit import verify_talbot_circuit


class TalbotCircuitTests(unittest.TestCase):
    """Run the Talbot compilation, edge-coloring, and gate-count verification."""

    def test_talbot_circuit_checks_pass(self) -> None:
        """All compilation, `K_n` depth, cancellation, and gate-count checks pass."""
        with contextlib.redirect_stdout(io.StringIO()) as stdout:
            verify_talbot_circuit()
        self.assertEqual(stdout.getvalue(), 'Theorem thm:talbot-circuit (SymPy, Z3): passed\n')
