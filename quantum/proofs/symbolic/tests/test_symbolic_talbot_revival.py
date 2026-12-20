"""Unit test for `symbolic_talbot_revival`."""

import contextlib
import io
import unittest

from symbolic_talbot_revival import verify_talbot_revival


class TalbotRevivalTests(unittest.TestCase):
    """Run the Talbot revival, zero-MI bridge, and Faulhaber symbolic verification."""

    def test_talbot_revival_checks_pass(self) -> None:
        """All revival, time-reversal, Talbot-Bell, and Faulhaber checks pass."""
        with contextlib.redirect_stdout(io.StringIO()) as stdout:
            verify_talbot_revival()
        self.assertEqual(stdout.getvalue(), 'Theorem thm:talbot-revival (SymPy): passed\n')
