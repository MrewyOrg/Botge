"""Symbolic (SymPy) and SMT (Z3) checks of quantum/docs/botge-quantum.tex.

These checks complement the Lean formalization in `quantum/proofs/lean/`: they recompute
identities with an independent computer-algebra system and decide the finite integer and real
claims with an SMT solver. Each `symbolic_*` module covers one section of the specification, and
each check raises `SystemExit` with a message on the first failure.
"""

from symbolic_bell_tsirelson import verify_bell_tsirelson
from symbolic_budget import verify_budget
from symbolic_cert_talbot import verify_cert_talbot
from symbolic_circuit import verify_compile
from symbolic_correlations import verify_correlations
from symbolic_entanglement import verify_entanglement
from symbolic_fejer_analysis import verify_fejer_analysis
from symbolic_grover_huckel import verify_grover_huckel
from symbolic_metaplectic_clifford import verify_metaplectic_clifford
from symbolic_qaoa_schedule import verify_qaoa_schedule
from symbolic_quad_ghz import verify_quad_ghz
from symbolic_quadratic_gauss import verify_quadratic_gauss
from symbolic_rejection import verify_rejection
from symbolic_rejection_moments import verify_rejection_moments
from symbolic_talbot_circuit import verify_talbot_circuit
from symbolic_talbot_revival import verify_talbot_revival
from symbolic_two_by_two import (
    verify_one_qubit_spectrum,
    verify_two_by_two_closed_form,
    verify_two_by_two_numbers,
)
from symbolic_weyl_heisenberg import verify_weyl_heisenberg


def main() -> None:
    """Run every symbolic and SMT check in specification order."""
    verify_budget()
    verify_compile()
    verify_entanglement()
    verify_weyl_heisenberg()
    verify_bell_tsirelson()
    verify_one_qubit_spectrum()
    verify_two_by_two_closed_form()
    verify_two_by_two_numbers()
    verify_correlations()
    verify_fejer_analysis()
    verify_rejection()
    verify_rejection_moments()
    verify_metaplectic_clifford()
    verify_quadratic_gauss()
    verify_talbot_revival()
    verify_talbot_circuit()
    verify_cert_talbot()
    verify_quad_ghz()
    verify_qaoa_schedule()
    verify_grover_huckel()
    print('All SymPy and Z3 checks passed.')


if __name__ == '__main__':
    main()
