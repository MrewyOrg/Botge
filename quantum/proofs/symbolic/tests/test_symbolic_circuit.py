"""Check the `prop:compile` gate count and depth."""

import contextlib
import io
import unittest

from symbolic_circuit import verify_compile


class CircuitTests(unittest.TestCase):
    """Run the gate count and depth maxima."""

    def test_compile_maxima_hold(self) -> None:
        """The largest planner widths use 79 gates at depth 29."""
        with contextlib.redirect_stdout(io.StringIO()) as stdout:
            verify_compile()
        self.assertEqual(stdout.getvalue(), 'Proposition prop:compile (exhaustive): passed\n')
