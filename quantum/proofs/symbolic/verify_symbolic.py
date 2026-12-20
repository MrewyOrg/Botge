"""Symbolic (SymPy) and SMT (Z3) checks of quantum/docs/botge-quantum.tex.

These checks complement the Lean formalization in `quantum/proofs/lean/`: they recompute
identities with an independent computer-algebra system and decide the finite integer and real
claims with an SMT solver. Each `symbolic_*` module covers one section of the specification, and
each check raises `SystemExit` with a message on the first failure.
"""

from symbolic_bell_tsirelson import verify_bell_tsirelson
from symbolic_budget import verify_budget
from symbolic_circuit import verify_compile
from symbolic_correlations import verify_correlations
from symbolic_entanglement import verify_entanglement
from symbolic_fejer_analysis import verify_fejer_analysis
from symbolic_rejection import verify_rejection
from symbolic_rejection_moments import verify_rejection_moments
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
    print('All SymPy and Z3 checks passed.')


if __name__ == '__main__':
    main()
