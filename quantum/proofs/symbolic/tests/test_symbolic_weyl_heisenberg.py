"""Check Weyl-Heisenberg algebra, shift group, generator, and inter-level fidelity."""

import contextlib
import io
import unittest

from symbolic_weyl_heisenberg import verify_weyl_heisenberg


class WeylHeisenbergTests(unittest.TestCase):
    """Run the Weyl-Heisenberg symbolic verification."""

    def test_weyl_heisenberg_checks_pass(self) -> None:
        """All Weyl-Heisenberg, shift-group, and fidelity identities pass."""
        with contextlib.redirect_stdout(io.StringIO()) as stdout:
            verify_weyl_heisenberg()
        self.assertEqual(
            stdout.getvalue(),
            'Weyl-Heisenberg algebra and fidelity (SymPy): passed\n',
        )
