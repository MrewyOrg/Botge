"""Unit test for `symbolic_quad_ghz`."""

import unittest

from symbolic_quad_ghz import fejer, verify_quad_ghz


class QuadGhzTests(unittest.TestCase):
    """Run the four-party Spectral GHZ symbolic verification."""

    def test_quad_ghz_checks_pass(self) -> None:
        """All budget and three-Fejer marginal checks pass."""
        verify_quad_ghz()
        self.assertEqual(fejer(4, 0, 0), 1)
