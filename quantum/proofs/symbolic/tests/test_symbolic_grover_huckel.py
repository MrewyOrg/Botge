"""Unit tests for `symbolic_grover_huckel` SymPy and Z3 checks."""

import unittest

import symbolic_grover_huckel as sgh


class SymbolicGroverHuckelTests(unittest.TestCase):
    """Verify Grover-5 and Hückel-4 symbolic and SMT proofs."""

    def test_verify_grover_huckel_passes(self) -> None:
        """All Grover-5 polynomial bounds and Hückel-4 conservation checks pass."""
        sgh.verify_grover_huckel()
        self.assertEqual(sgh.grover_iterations(1), 4)
        self.assertEqual(sgh.grover_iterations(2), 3)
        self.assertEqual(sgh.grover_iterations(4), 2)
        self.assertEqual(sgh.grover_iterations(8), 1)
        self.assertEqual(sgh.grover_iterations(14), 0)


if __name__ == '__main__':
    unittest.main()
