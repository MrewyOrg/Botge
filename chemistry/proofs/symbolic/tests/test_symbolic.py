"""Unit and negative counterexample tests for chemistry symbolic and Z3 proofs."""

import runpy
import unittest
from pathlib import Path

import verify_chem_symbolic as sym

SCRIPT_PATH = Path(__file__).resolve().parents[1] / 'verify_chem_symbolic.py'


class ChemistrySymbolicTests(unittest.TestCase):
    """Ensure SymPy and Z3 checks pass for valid invariants and catch broken ones."""

    def test_valid_invariants_pass(self) -> None:
        """All symbolic stoichiometry, commutativity, and Z3 projection checks pass."""
        runpy.run_path(str(SCRIPT_PATH), run_name='__main__')

    def test_stoichiometry_catches_imbalanced_and_negative_products(self) -> None:
        """Corrupted product heavy-atom counts fail conservation or non-negativity checks."""
        empty_counts: dict[str, int] = {}
        imbalanced = (('bad_rxn', {'C': 4}, {'C': 4}, {'C': 7}, empty_counts),)
        with self.assertRaisesRegex(SystemExit, 'bad_rxn: mismatch'):
            sym.verify_stoichiometry_sympy(imbalanced)
        negative = (('neg_rxn', {'C': 4}, {'C': 4}, {'C': -1}, empty_counts),)
        with self.assertRaisesRegex(SystemExit, 'neg_rxn: negative count for C'):
            sym.verify_stoichiometry_sympy(negative)

    def test_z3_catches_broken_avoidance_threshold(self) -> None:
        """Lowering `min_avoid_pool` to 4 leaves `M_b = 3` un-avoided, caught by Z3."""
        self.assertFalse(sym.projection_bounds_hold(min_avoid_pool=4))

    def test_require_exits_on_false(self) -> None:
        """Helper raises SystemExit with diagnostic message on false condition."""
        with self.assertRaises(SystemExit):
            sym.require(condition=False, message='broken')

    def test_grover_coverage_holds(self) -> None:
        """All 32 substrates satisfy Grover-5 coverage and explicit disjointness."""
        self.assertTrue(sym.verify_grover_coverage_z3())

        heat, acid, base, pd = sym.atlas_masks()
        heat[0] ^= 1 << 8
        self.assertFalse(sym.verify_grover_coverage_z3((heat, acid, base, pd)))

        heat, acid, base, pd = sym.atlas_masks()
        heat[0] = 0
        heat[1] |= 0x00000F00
        self.assertFalse(sym.verify_grover_coverage_z3((heat, acid, base, pd)))

        heat, acid, base, pd = sym.atlas_masks()
        acid[0] |= heat[0] & -heat[0]
        self.assertFalse(sym.verify_grover_coverage_z3((heat, acid, base, pd)))

        heat, acid, base, pd = sym.atlas_masks()
        heat[0] ^= 1 << 4
        heat[4] ^= 1 << 0
        heat[0] ^= 1 << 8
        heat[1] ^= 1 << 8
        self.assertFalse(sym.verify_grover_coverage_z3((heat, acid, base, pd)))

    def test_part_two_symbolic_checks_pass(self) -> None:
        """All Part II topology, network, Hückel, and projection symbolic proofs pass."""
        self.assertTrue(sym.verify_molecular_topology_z3())
        sym.verify_reaction_network_sympy()
        sym.verify_huckel_theory_sympy()
        sym.verify_projection_theory_sympy()


if __name__ == '__main__':
    unittest.main()
