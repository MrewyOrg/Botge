"""Check CHSH/Tsirelson bounds, Landau identity, saturation, and no-signaling."""

import contextlib
import io
import unittest

from symbolic_bell_tsirelson import (
    dephased_chsh_exceeds_two,
    lhv_chsh_exceeds_two,
    verify_bell_tsirelson,
)


class BellTsirelsonTests(unittest.TestCase):
    """Run the Bell-Tsirelson symbolic and Z3 verification."""

    def test_bell_tsirelson_checks_pass(self) -> None:
        """All CHSH, SOS, Landau, saturation, and no-signaling checks pass."""
        with contextlib.redirect_stdout(io.StringIO()) as stdout:
            verify_bell_tsirelson()
        self.assertEqual(
            stdout.getvalue(),
            'Bell-Tsirelson bound and saturation (SymPy, Z3): passed\n',
        )

    def test_z3_classical_and_dephased_bounds_unsat(self) -> None:
        """Neither deterministic LHV nor Z-dephased separable models exceed 2."""
        self.assertFalse(lhv_chsh_exceeds_two())
        self.assertFalse(dephased_chsh_exceeds_two())
