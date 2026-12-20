"""Verify the symbolic CLI entry point invokes every section in specification order."""

import contextlib
import io
import runpy
import unittest
from collections.abc import Callable
from pathlib import Path
from unittest.mock import patch

import verify_symbolic

SCRIPT = Path(__file__).resolve().parents[1] / 'verify_symbolic.py'


class EntryPointTests(unittest.TestCase):
    """Check that `verify_symbolic` runs every section in specification order."""

    def test_main_runs_every_check_in_order(self) -> None:
        """Each section runs once, in order, before printing the final summary."""
        called: list[str] = []

        def recorder(name: str) -> Callable[[], None]:
            def _step() -> None:
                called.append(name)

            return _step

        step_names = (
            'verify_budget',
            'verify_compile',
            'verify_entanglement',
            'verify_weyl_heisenberg',
            'verify_bell_tsirelson',
            'verify_one_qubit_spectrum',
            'verify_two_by_two_closed_form',
            'verify_two_by_two_numbers',
            'verify_correlations',
            'verify_fejer_analysis',
            'verify_rejection',
            'verify_rejection_moments',
            'verify_metaplectic_clifford',
            'verify_quadratic_gauss',
            'verify_talbot_revival',
            'verify_talbot_circuit',
            'verify_cert_talbot',
        )
        with contextlib.ExitStack() as stack:
            for name in step_names:
                stack.enter_context(patch.object(verify_symbolic, name, side_effect=recorder(name)))
            stdout = stack.enter_context(contextlib.redirect_stdout(io.StringIO()))
            verify_symbolic.main()

        self.assertEqual(called, list(step_names))
        self.assertEqual(stdout.getvalue().splitlines(), ['All SymPy and Z3 checks passed.'])

    def test_script_main_guard_invokes_main(self) -> None:
        """Running `verify_symbolic.py` as `__main__` executes `main()`."""
        called: list[str] = []
        step_names = (
            'verify_budget',
            'verify_compile',
            'verify_entanglement',
            'verify_weyl_heisenberg',
            'verify_bell_tsirelson',
            'verify_one_qubit_spectrum',
            'verify_two_by_two_closed_form',
            'verify_two_by_two_numbers',
            'verify_correlations',
            'verify_fejer_analysis',
            'verify_rejection',
            'verify_rejection_moments',
            'verify_metaplectic_clifford',
            'verify_quadratic_gauss',
            'verify_talbot_revival',
            'verify_talbot_circuit',
            'verify_cert_talbot',
        )
        patches = [
            patch(f'{mod}.{fn}', side_effect=lambda name=fn: called.append(name))
            for mod, fn in (
                ('symbolic_budget', 'verify_budget'),
                ('symbolic_circuit', 'verify_compile'),
                ('symbolic_entanglement', 'verify_entanglement'),
                ('symbolic_weyl_heisenberg', 'verify_weyl_heisenberg'),
                ('symbolic_bell_tsirelson', 'verify_bell_tsirelson'),
                ('symbolic_two_by_two', 'verify_one_qubit_spectrum'),
                ('symbolic_two_by_two', 'verify_two_by_two_closed_form'),
                ('symbolic_two_by_two', 'verify_two_by_two_numbers'),
                ('symbolic_correlations', 'verify_correlations'),
                ('symbolic_fejer_analysis', 'verify_fejer_analysis'),
                ('symbolic_rejection', 'verify_rejection'),
                ('symbolic_rejection_moments', 'verify_rejection_moments'),
                ('symbolic_metaplectic_clifford', 'verify_metaplectic_clifford'),
                ('symbolic_quadratic_gauss', 'verify_quadratic_gauss'),
                ('symbolic_talbot_revival', 'verify_talbot_revival'),
                ('symbolic_talbot_circuit', 'verify_talbot_circuit'),
                ('symbolic_cert_talbot', 'verify_cert_talbot'),
            )
        ]
        with contextlib.ExitStack() as stack:
            for ctx in patches:
                stack.enter_context(ctx)
            buf = io.StringIO()
            stack.enter_context(contextlib.redirect_stdout(buf))
            runpy.run_path(str(SCRIPT), run_name='__main__')
        self.assertEqual(called, list(step_names))
        self.assertIn('All SymPy and Z3 checks passed.', buf.getvalue())
