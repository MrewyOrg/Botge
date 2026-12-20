"""Unit test for `symbolic_cert_talbot`."""

import contextlib
import io
import unittest

from symbolic_cert_talbot import verify_cert_talbot


class CertTalbotTests(unittest.TestCase):
    """Run the 50-digit cross-check of the non-dyadic `N = 16` Talbot certificate."""

    def test_cert_talbot_checks_pass(self) -> None:
        """All antipodal zero sites and `PR_2D` / `H_2D` windows match `CertTalbot.lean`."""
        with contextlib.redirect_stdout(io.StringIO()) as stdout:
            verify_cert_talbot()
        self.assertEqual(
            stdout.getvalue(),
            'Proposition prop:talbot-certificate (mpmath 50d): passed\n',
        )
