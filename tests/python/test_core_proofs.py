"""Exercise the core proof verification helper without Lean or Cargo."""

from __future__ import annotations

import contextlib
import io
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import check_core_proofs


class CoreProofsTests(unittest.TestCase):
    """Check Lean hygiene scanning, subprocess runner, and conformance orchestration."""

    def test_blank_lean_comments_preserves_strings_and_newlines(self) -> None:
        """Comments are blanked while strings, escapes, and line counts stay intact."""
        source = (
            '-- sorry line comment\n'
            '/- outer /- nested sorry -/ still comment -/\n'
            'def s := "-- sorry \\"not a comment\\""\n'
        )
        cleaned = check_core_proofs.blank_lean_comments(source)
        self.assertEqual(cleaned.count('\n'), source.count('\n'))
        self.assertNotIn('sorry', cleaned.splitlines()[0])
        self.assertNotIn('sorry', cleaned.splitlines()[1])
        self.assertIn('"-- sorry \\"not a comment\\""', cleaned.splitlines()[2])

    def test_scan_lean_hygiene_detects_forbidden_constructs_and_ignores_comments(self) -> None:
        """Hygiene scan rejects forbidden constructs in code but ignores commented ones."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean_root = root / 'proofs' / 'lean'
            mod_dir = lean_root / 'BotgeCoreLean'
            mod_dir.mkdir(parents=True)
            (mod_dir / 'Clean.lean').write_text(
                '-- sorry\n/- axiom bad : Prop -/\ntheorem ok : True := trivial\n',
                encoding='utf-8',
            )
            with (
                patch.object(check_core_proofs, 'REPO_ROOT', root),
                patch.object(check_core_proofs, 'LEAN_ROOT', lean_root),
            ):
                self.assertEqual(check_core_proofs.scan_lean_hygiene(), [])

            (mod_dir / 'Dirty.lean').write_text(
                'theorem bad : False := by sorry\n'
                'axiom custom : Prop\n'
                'theorem dec : True := by native_decide\n',
                encoding='utf-8',
            )
            with (
                patch.object(check_core_proofs, 'REPO_ROOT', root),
                patch.object(check_core_proofs, 'LEAN_ROOT', lean_root),
            ):
                failures = check_core_proofs.scan_lean_hygiene()

        self.assertEqual(len(failures), 3)
        self.assertIn('`sorry`', failures[0])
        self.assertIn('axiom declaration', failures[1])
        self.assertIn('`native_decide`', failures[2])

    def test_run_checked_returns_stdout_and_raises_on_failure(self) -> None:
        """Successful commands return stdout; non-zero exits raise RuntimeError."""
        ok = subprocess.CompletedProcess(['lake'], 0, stdout='ok\n', stderr='')
        with patch.object(subprocess, 'run', return_value=ok):
            self.assertEqual(check_core_proofs.run_checked(['lake'], cwd=Path()), 'ok\n')

        bad = subprocess.CompletedProcess(['lake'], 2, stdout='out', stderr='err')
        with (
            patch.object(subprocess, 'run', return_value=bad),
            self.assertRaisesRegex(RuntimeError, r'command failed \(2\): lake'),
        ):
            check_core_proofs.run_checked(['lake'], cwd=Path())

    def test_main_happy_path_and_failure_modes(self) -> None:
        """Main returns 0 on matching traces and 1 on hygiene or conformance failures."""
        with (
            patch.object(
                check_core_proofs,
                'scan_lean_hygiene',
                return_value=['bad.lean:1: sorry'],
            ),
            contextlib.redirect_stderr(io.StringIO()) as err,
        ):
            self.assertEqual(check_core_proofs.main(), 1)
        self.assertIn('bad.lean:1: sorry', err.getvalue())

        side_effects = [
            '',
            'audit_axioms: ok',
            'step 0: Ok(t1)\n\n',
            'running\nCONFORMANCE: step 0: Ok(t1)\n',
        ]
        with (
            patch.object(check_core_proofs, 'scan_lean_hygiene', return_value=[]),
            patch.object(check_core_proofs, 'run_checked', side_effect=side_effects),
            contextlib.redirect_stdout(io.StringIO()) as out,
        ):
            self.assertEqual(check_core_proofs.main(), 0)
        self.assertIn('conformance: 1 trace steps match between Lean and Rust.', out.getvalue())

        mismatch_effects = [
            '',
            'audit_axioms: ok',
            'step 0: Ok(t1)\n',
            'CONFORMANCE: step 0: Err(Stale)\n',
        ]
        with (
            patch.object(check_core_proofs, 'scan_lean_hygiene', return_value=[]),
            patch.object(check_core_proofs, 'run_checked', side_effect=mismatch_effects),
            contextlib.redirect_stderr(io.StringIO()) as err,
        ):
            self.assertEqual(check_core_proofs.main(), 1)
        self.assertIn('conformance mismatch:', err.getvalue())
