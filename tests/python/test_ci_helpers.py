"""Offline unit tests for scripts/ci/ helpers."""

import contextlib
import io
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import candidate_matrix
import check_cargo_audit
import check_python_coverage
import render_summary
import validate_filters

ROOT = Path(__file__).resolve().parents[2]


class ValidateFiltersTests(unittest.TestCase):
    """Cover CI path-filter parsing, path checking, and CLI entry point."""

    def test_repo_filters_are_valid(self) -> None:
        """The committed .github/ci-filters.yml validates cleanly against the repo root."""
        filters = validate_filters.validate_file(ROOT / '.github' / 'ci-filters.yml', ROOT)
        self.assertIn('rust', filters)
        self.assertIn('release-bot', filters)

    def test_parse_errors(self) -> None:
        """Malformed filter files raise clear ValueErrors."""
        invalid_cases = [
            '',
            '# comment only\n',
            "  - 'orphan'\n",
            'rust:\nrust:\n',
            "rust:\n  - 'a'\n  - 'a'\n",
            'rust:\npython:\n',
            'rust: inline\n',
        ]
        for payload in invalid_cases:
            with self.subTest(payload=payload), self.assertRaises(ValueError):
                validate_filters.parse_filters(payload)

    def test_comments_with_quotes_and_missing_paths(self) -> None:
        """Inline comments are stripped and missing paths/prefixes are reported."""
        text = (
            'sample:\n'
            "  - 'exists.txt' # inline comment\n"
            "  - 'dir#name.txt'\n"
            "  - 'missing.txt'\n"
            "  - 'missing_dir/**'\n"
            "  - '!missing_dir/skip.txt'\n"
            "  - '*.py'\n"
            "  - '.github/workflows/future.yml'\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'exists.txt').write_text('ok', encoding='utf-8')
            (root / 'dir#name.txt').write_text('ok', encoding='utf-8')
            filters = validate_filters.parse_filters(text)
            errors = validate_filters.validate_paths(filters, root)
            self.assertEqual(len(errors), 3)
            self.assertIn('missing.txt', errors[0])
            self.assertIn('missing_dir/**', errors[1])
            self.assertIn('!missing_dir/skip.txt', errors[2])

    def test_validate_file_error_and_cli(self) -> None:
        """CLI exits 0 on valid files and non-zero on invalid files."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            good = root / 'good.yml'
            good.write_text("docs:\n  - 'README.md'\n", encoding='utf-8')
            (root / 'README.md').write_text('# Hi\n', encoding='utf-8')

            stdout = io.StringIO()
            with (
                patch.object(
                    sys,
                    'argv',
                    ['validate_filters.py', '--filters', str(good), '--root', str(root)],
                ),
                contextlib.redirect_stdout(stdout),
            ):
                validate_filters.main()
            self.assertIn('Validated 1 CI filters', stdout.getvalue())

            bad = root / 'bad.yml'
            bad.write_text("docs:\n  - 'nope.md'\n", encoding='utf-8')
            with (
                patch.object(
                    sys,
                    'argv',
                    ['validate_filters.py', '--filters', str(bad), '--root', str(root)],
                ),
                self.assertRaises(SystemExit) as ctx,
            ):
                validate_filters.main()
            self.assertIn('nope.md', str(ctx.exception))


class RenderSummaryTests(unittest.TestCase):
    """Cover Markdown summary formatting, JSON/flag parsing, and output targets."""

    def test_format_summary_and_errors(self) -> None:
        """Format valid statuses and reject unknown states."""
        rendered = render_summary.format_summary(
            'Build Gate',
            {'Rust': 'success', 'iOS': 'skipped', 'Go': 'failure', 'Docs': 'cancelled'},
        )
        self.assertIn('## Build Gate', rendered)
        self.assertIn('| Rust | Passed |', rendered)
        self.assertIn('| iOS | Skipped (unchanged) |', rendered)
        self.assertIn('| Go | Failed |', rendered)
        self.assertIn('| Docs | Cancelled |', rendered)

        with self.assertRaises(ValueError):
            render_summary.format_summary('Bad', {'Rust': 'unknown'})

    def test_cli_outputs_and_validation(self) -> None:
        """Write to --output, GITHUB_STEP_SUMMARY, or stdout, and reject invalid inputs."""
        with tempfile.TemporaryDirectory() as tmp:
            summary_file = Path(tmp) / 'summary.md'
            with (
                patch.dict(os.environ, {'GITHUB_STEP_SUMMARY': str(summary_file)}),
                patch.object(
                    sys,
                    'argv',
                    [
                        'render_summary.py',
                        '--json',
                        '{"Rust":"success"}',
                        '--status',
                        'Tooling=skipped',
                    ],
                ),
            ):
                render_summary.main()
            content = summary_file.read_text(encoding='utf-8')
            self.assertIn('| Rust | Passed |', content)
            self.assertIn('| Tooling | Skipped (unchanged) |', content)

            out_file = Path(tmp) / 'explicit.md'
            with patch.object(
                sys,
                'argv',
                ['render_summary.py', '--status', 'Rust=success', '--output', str(out_file)],
            ):
                render_summary.main()
            self.assertIn('| Rust | Passed |', out_file.read_text(encoding='utf-8'))

        stdout = io.StringIO()
        with (
            patch.dict(os.environ, {}, clear=True),
            patch.object(sys, 'argv', ['render_summary.py', '--status', 'Rust=success']),
            contextlib.redirect_stdout(stdout),
        ):
            render_summary.main()
        self.assertIn('| Rust | Passed |', stdout.getvalue())

        bad_args = [
            ['render_summary.py'],
            ['render_summary.py', '--status', 'missing_equals'],
            ['render_summary.py', '--status', '=success'],
            ['render_summary.py', '--json', '[]'],
            ['render_summary.py', '--json', '{"a": 1}'],
        ]
        for argv in bad_args:
            with (
                self.subTest(argv=argv),
                patch.object(sys, 'argv', argv),
                self.assertRaises(SystemExit),
            ):
                render_summary.main()


class CandidateMatrixTests(unittest.TestCase):
    """Cover candidate matrix selection and CLI output modes."""

    def test_build_matrix_all_targets(self) -> None:
        """All seven candidate entries are generated when every flag is enabled."""
        matrix = candidate_matrix.build_matrix(
            bot=True,
            activity=True,
            quantum=True,
            chemistry=True,
        )
        ids = [entry['id'] for entry in matrix['include']]
        self.assertEqual(
            ids,
            [
                'bot-amd64',
                'bot-arm64',
                'activity-amd64',
                'quantum-amd64',
                'quantum-arm64',
                'chemistry-amd64',
                'chemistry-arm64',
            ],
        )
        self.assertEqual(candidate_matrix.build_matrix(), {'include': []})

    def test_cli_stdout_github_output_and_errors(self) -> None:
        """Emit JSON to stdout or --github-output and reject non-boolean flags."""
        stdout = io.StringIO()
        with (
            patch.object(sys, 'argv', ['candidate_matrix.py', '--bot', 'true']),
            contextlib.redirect_stdout(stdout),
        ):
            candidate_matrix.main()
        parsed = json.loads(stdout.getvalue())
        self.assertEqual(len(parsed['include']), 2)

        with tempfile.TemporaryDirectory() as tmp:
            gh_out = Path(tmp) / 'out.txt'
            with patch.object(
                sys,
                'argv',
                [
                    'candidate_matrix.py',
                    '--activity',
                    'true',
                    '--github-output',
                    str(gh_out),
                ],
            ):
                candidate_matrix.main()
            line = gh_out.read_text(encoding='utf-8')
            self.assertTrue(line.startswith('matrix='))
            self.assertIn('activity-amd64', line)

        with (
            patch.object(sys, 'argv', ['candidate_matrix.py', '--bot', 'maybe']),
            self.assertRaises(SystemExit),
        ):
            candidate_matrix.main()


class CheckCargoAuditTests(unittest.TestCase):
    """Cover cargo-audit JSON validation and CVSS scoring filter."""

    def test_evaluate_report_cases(self) -> None:
        """Distinguish scored vs. unscored advisories and reject malformed reports."""
        scored, unscored = check_cargo_audit.evaluate_report(
            {
                'vulnerabilities': {
                    'list': [
                        {'advisory': {'id': 'RUSTSEC-0001', 'cvss': None}},
                        {'advisory': {'id': 'RUSTSEC-0002', 'cvss': 'CVSS:3.1/AV:N'}},
                        {'advisory': {'id': 123, 'cvss': None}},
                    ]
                }
            }
        )
        self.assertEqual(scored, ['RUSTSEC-0002'])
        self.assertEqual(unscored, ['RUSTSEC-0001', 'unknown'])

        bad_payloads: list[object] = [
            [],
            {},
            {'vulnerabilities': {}},
            {'vulnerabilities': {'list': ['bad']}},
            {'vulnerabilities': {'list': [{}]}},
        ]
        for payload in bad_payloads:
            with self.subTest(payload=payload), self.assertRaises(TypeError):
                check_cargo_audit.evaluate_report(payload)

    def test_cli_file_and_stdin(self) -> None:
        """Pass on unscored/empty reports, fail on scored reports, and support stdin."""
        with tempfile.TemporaryDirectory() as tmp:
            ok_file = Path(tmp) / 'ok.json'
            ok_file.write_text(
                json.dumps(
                    {'vulnerabilities': {'list': [{'advisory': {'id': 'RUSTSEC-1', 'cvss': None}}]}}
                ),
                encoding='utf-8',
            )
            stderr = io.StringIO()
            with (
                patch.object(sys, 'argv', ['check_cargo_audit.py', str(ok_file)]),
                contextlib.redirect_stderr(stderr),
            ):
                check_cargo_audit.main()
            self.assertIn('RUSTSEC-1', stderr.getvalue())

            bad_file = Path(tmp) / 'bad.json'
            bad_file.write_text(
                json.dumps(
                    {
                        'vulnerabilities': {
                            'list': [{'advisory': {'id': 'RUSTSEC-2', 'cvss': '9.8'}}]
                        }
                    }
                ),
                encoding='utf-8',
            )
            stderr = io.StringIO()
            with (
                patch.object(sys, 'argv', ['check_cargo_audit.py', str(bad_file)]),
                contextlib.redirect_stderr(stderr),
                self.assertRaises(SystemExit) as ctx,
            ):
                check_cargo_audit.main()
            self.assertEqual(ctx.exception.code, 1)
            self.assertIn('RUSTSEC-2', stderr.getvalue())

        with (
            patch.object(sys, 'argv', ['check_cargo_audit.py', '-']),
            patch.object(sys, 'stdin', io.StringIO('{"vulnerabilities":{"list":[]}}')),
        ):
            check_cargo_audit.main()

        with (
            patch.object(sys, 'argv', ['check_cargo_audit.py', '/nonexistent/report.json']),
            self.assertRaises(SystemExit),
        ):
            check_cargo_audit.main()


class CheckPythonCoverageTests(unittest.TestCase):
    """Cover coverage.py JSON budget validation and CLI behavior."""

    def test_check_report_passes_and_fails(self) -> None:
        """Accept >=90% files and report files below threshold."""
        ok = {
            'files': {
                'mod.py': {
                    'summary': {
                        'num_statements': 10,
                        'covered_lines': 9,
                        'num_branches': 0,
                        'covered_branches': 0,
                    }
                }
            }
        }
        self.assertEqual(check_python_coverage.check_report(ok), [])

        low = {
            'files': {
                'mod.py': {
                    'summary': {
                        'num_statements': 10,
                        'covered_lines': 8,
                        'num_branches': 4,
                        'covered_branches': 3,
                    }
                }
            }
        }
        failures = check_python_coverage.check_report(low)
        self.assertEqual(len(failures), 2)
        self.assertIn('lines: 8/10', failures[0])
        self.assertIn('branches: 3/4', failures[1])

    def test_check_report_validation_errors(self) -> None:
        """Reject invalid thresholds, empty files, and malformed JSON structures."""
        with self.assertRaises(ValueError):
            check_python_coverage.check_report({'files': {}}, minimum=101)
        with self.assertRaises(ValueError):
            check_python_coverage.check_report({'files': {}})
        bad_payloads: list[object] = [
            [],
            {},
            {'files': {'a.py': 'bad'}},
            {'files': {'a.py': {}}},
            {
                'files': {
                    'a.py': {
                        'summary': {
                            'num_statements': True,
                            'covered_lines': 1,
                            'num_branches': 0,
                            'covered_branches': 0,
                        }
                    }
                }
            },
        ]
        for bad in bad_payloads:
            with self.subTest(bad=bad), self.assertRaises(TypeError):
                check_python_coverage.check_report(bad)

    def test_cli_pass_fail_and_missing_file(self) -> None:
        """CLI exits 0 when passing, 1 when below budget, and errors on missing files."""
        with tempfile.TemporaryDirectory() as tmp:
            ok_path = Path(tmp) / 'ok.json'
            ok_path.write_text(
                json.dumps(
                    {
                        'files': {
                            'a.py': {
                                'summary': {
                                    'num_statements': 10,
                                    'covered_lines': 10,
                                    'num_branches': 2,
                                    'covered_branches': 2,
                                }
                            }
                        }
                    }
                ),
                encoding='utf-8',
            )
            with patch.object(sys, 'argv', ['check_python_coverage.py', str(ok_path)]):
                check_python_coverage.main()

            low_path = Path(tmp) / 'low.json'
            low_path.write_text(
                json.dumps(
                    {
                        'files': {
                            'a.py': {
                                'summary': {
                                    'num_statements': 10,
                                    'covered_lines': 5,
                                    'num_branches': 2,
                                    'covered_branches': 1,
                                }
                            }
                        }
                    }
                ),
                encoding='utf-8',
            )
            stderr = io.StringIO()
            with (
                patch.object(sys, 'argv', ['check_python_coverage.py', str(low_path)]),
                contextlib.redirect_stderr(stderr),
                self.assertRaises(SystemExit) as ctx,
            ):
                check_python_coverage.main()
            self.assertEqual(ctx.exception.code, 1)
            self.assertIn('below 90%', stderr.getvalue())

        with (
            patch.object(sys, 'argv', ['check_python_coverage.py', '/nonexistent/cov.json']),
            self.assertRaises(SystemExit),
        ):
            check_python_coverage.main()


if __name__ == '__main__':
    unittest.main()
