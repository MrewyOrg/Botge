"""Offline unit tests for `botge_dev.ci` helpers."""

import io
import json
import re
import sys
from pathlib import Path
from unittest.mock import patch

import pytest
from botge_dev.ci import (
    candidate_matrix,
    cargo_audit,
    coverage,
    render_summary,
    validate_filters,
)
from botge_dev.core.paths import repo_root

ROOT = repo_root()


def test_repo_filters_are_valid() -> None:
    """The committed `.github/ci-filters.yml` validates cleanly against the repo root."""
    filters = validate_filters.validate_file(ROOT / '.github' / 'ci-filters.yml', ROOT)
    assert 'rust' in filters
    assert 'release-bot' in filters


@pytest.mark.parametrize(
    'payload',
    [
        '',
        '# comment only\n',
        "  - 'orphan'\n",
        'rust:\nrust:\n',
        "rust:\n  - 'a'\n  - 'a'\n",
        'rust:\npython:\n',
        'rust: inline\n',
    ],
)
def test_filter_parse_errors(payload: str) -> None:
    """Malformed filter files raise clear ValueErrors."""
    with pytest.raises(ValueError, match=r'.+'):
        validate_filters.parse_filters(payload)


def test_filter_comments_and_missing_paths(tmp_path: Path) -> None:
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
    (tmp_path / 'exists.txt').write_text('ok', encoding='utf-8')
    (tmp_path / 'dir#name.txt').write_text('ok', encoding='utf-8')
    filters = validate_filters.parse_filters(text)
    errors = validate_filters.validate_paths(filters, tmp_path)
    assert len(errors) == 4
    assert 'missing.txt' in errors[0]
    assert 'missing_dir/**' in errors[1]
    assert '!missing_dir/skip.txt' in errors[2]
    assert '.github/workflows/future.yml' in errors[3]


def test_validate_workflow_references(tmp_path: Path) -> None:
    """Missing and unused filter keys across `ci.yml`, `release.yml`, and `codeql.yml` fail."""
    workflows = tmp_path / '.github' / 'workflows'
    workflows.mkdir(parents=True)
    (workflows / 'ci.yml').write_text(
        'outputs:\n  rust: ${{ steps.paths.outputs.rust }}\n'
        '  ghost: ${{ steps.paths.outputs.ghost }}\n',
        encoding='utf-8',
    )
    (workflows / 'release.yml').write_text(
        'outputs:\n  bot: ${{ steps.changes.outputs.release-bot }}\n',
        encoding='utf-8',
    )
    (workflows / 'codeql.yml').write_text(
        'env:\n  RUN_RUST: ${{ steps.paths.outputs.codeql-rust }}\n',
        encoding='utf-8',
    )
    (tmp_path / 'Cargo.toml').write_text('', encoding='utf-8')
    filters_file = tmp_path / '.github' / 'ci-filters.yml'
    filters_file.write_text(
        "rust:\n  - 'Cargo.toml'\n"
        "release-bot:\n  - 'Cargo.toml'\n"
        "codeql-rust:\n  - 'Cargo.toml'\n"
        "orphan:\n  - 'Cargo.toml'\n",
        encoding='utf-8',
    )
    with pytest.raises(ValueError, match='undefined CI filter: ghost') as exc_info:
        validate_filters.validate_file(filters_file, tmp_path)
    assert (
        'Unused CI filter not referenced by ci.yml, release.yml, codeql.yml, ios.yml, or '
        'docs.yml: orphan'
    ) in str(exc_info.value)


def test_validate_filters_command(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    """CLI exits 0 on valid files and non-zero on invalid files."""
    good = tmp_path / 'good.yml'
    good.write_text("docs:\n  - 'README.md'\n", encoding='utf-8')
    (tmp_path / 'README.md').write_text('# Hi\n', encoding='utf-8')

    validate_filters.filters_command(filters=good, root=tmp_path)
    assert 'Validated 1 CI filters' in capsys.readouterr().out

    bad = tmp_path / 'bad.yml'
    bad.write_text("docs:\n  - 'nope.md'\n", encoding='utf-8')
    with pytest.raises(SystemExit) as exc:
        validate_filters.filters_command(filters=bad, root=tmp_path)
    assert 'nope.md' in str(exc.value)


def test_format_summary_and_errors() -> None:
    """Format valid statuses and reject unknown states."""
    rendered = render_summary.format_summary(
        'Build Gate',
        {
            'Rust': 'success',
            'iOS': 'skipped',
            'Go': 'failure',
            'Docs': 'cancelled',
            'Mobile': 'abandoned',
        },
    )
    assert '## Build Gate' in rendered
    assert '| Rust | Passed |' in rendered
    assert '| iOS | Skipped (unchanged) |' in rendered
    assert '| Go | Failed |' in rendered
    assert '| Docs | Cancelled |' in rendered
    assert '| Mobile | Abandoned |' in rendered

    rendered_escaped = render_summary.format_summary('Line1\nLine2', {'A|B\nC': 'success'})
    assert '## Line1 Line2' in rendered_escaped
    assert '| A\\|B C | Passed |' in rendered_escaped

    with pytest.raises(ValueError, match='Invalid status'):
        render_summary.format_summary('Bad', {'Rust': 'unknown'})


def test_summary_command_outputs_and_validation(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    """Write to --output, GITHUB_STEP_SUMMARY, or stdout, and reject invalid inputs."""
    summary_file = tmp_path / 'summary.md'
    monkeypatch.setenv('GITHUB_STEP_SUMMARY', str(summary_file))
    render_summary.summary_command(
        json_payload='{"Rust":"success"}',
        status=('Tooling=skipped',),
    )
    content = summary_file.read_text(encoding='utf-8')
    assert '| Rust | Passed |' in content
    assert '| Tooling | Skipped (unchanged) |' in content

    out_file = tmp_path / 'explicit.md'
    render_summary.summary_command(status=('Rust=success',), output=out_file)
    assert '| Rust | Passed |' in out_file.read_text(encoding='utf-8')

    monkeypatch.delenv('GITHUB_STEP_SUMMARY', raising=False)
    render_summary.summary_command(status=('Rust=success',))
    assert '| Rust | Passed |' in capsys.readouterr().out

    for kwargs in (
        {},
        {'status': ('missing_equals',)},
        {'status': ('=success',)},
        {'json_payload': '[]'},
        {'json_payload': '{"a": 1}'},
    ):
        with pytest.raises(SystemExit):
            render_summary.summary_command(**kwargs)  # type: ignore[arg-type]


def test_build_matrix_all_targets() -> None:
    """All eleven candidate entries are generated when every flag is enabled."""
    matrix = candidate_matrix.build_matrix(
        bot=True,
        activity=True,
        quantum=True,
        chemistry=True,
        analysis=True,
        robotics=True,
        orbital=True,
    )
    assert [entry['id'] for entry in matrix['include']] == [
        'bot-amd64',
        'bot-arm64',
        'activity-amd64',
        'quantum-amd64',
        'quantum-arm64',
        'chemistry-amd64',
        'chemistry-arm64',
        'analysis-amd64',
        'analysis-arm64',
        'robotics-amd64',
        'robotics-arm64',
        'orbital-amd64',
        'orbital-arm64',
    ]
    assert candidate_matrix.build_matrix() == {'include': []}


def test_candidate_dockerfiles_pin_valid_sha256_digests() -> None:
    """Every candidate Dockerfile pins external FROM images with a 64-hex SHA-256 digest."""
    matrix = candidate_matrix.build_matrix(
        bot=True,
        activity=True,
        quantum=True,
        chemistry=True,
        analysis=True,
        robotics=True,
        orbital=True,
    )
    dockerfiles = sorted({entry['file'] for entry in matrix['include']})
    assert dockerfiles
    digest_pattern = re.compile(r'^.+@sha256:[0-9a-f]{64}$')
    for rel_path in dockerfiles:
        text = (ROOT / rel_path).read_text(encoding='utf-8')
        pinned_count = 0
        for line_no, raw_line in enumerate(text.splitlines(), start=1):
            if not raw_line.startswith('FROM '):
                continue
            tokens = raw_line.split()[1:]
            image_ref = next((token for token in tokens if not token.startswith('--')), '')
            if '/' in image_ref or ':' in image_ref:
                assert digest_pattern.match(image_ref), (
                    f'{rel_path}:{line_no} has invalid or unpinned digest: {image_ref}'
                )
                pinned_count += 1
        assert pinned_count >= 1, f'{rel_path} has no pinned external FROM images'


def test_matrix_command_outputs_and_errors(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Emit JSON to stdout or --github-output and reject non-boolean flags."""
    candidate_matrix.matrix_command(bot='true')
    parsed = json.loads(capsys.readouterr().out)
    assert len(parsed['include']) == 2

    gh_out = tmp_path / 'out.txt'
    candidate_matrix.matrix_command(activity='true', github_output=gh_out)
    line = gh_out.read_text(encoding='utf-8')
    assert line.startswith('matrix=')
    assert 'activity-amd64' in line

    with pytest.raises(SystemExit):
        candidate_matrix.matrix_command(bot='maybe')


def test_evaluate_cargo_audit_report_cases() -> None:
    """Distinguish scored vs. unscored advisories and reject malformed reports."""
    scored, unscored = cargo_audit.evaluate_report(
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
    assert scored == ['RUSTSEC-0002']
    assert unscored == ['RUSTSEC-0001', 'unknown']

    bad_payloads: list[object] = [
        [],
        {},
        {'vulnerabilities': {}},
        {'vulnerabilities': {'list': ['bad']}},
        {'vulnerabilities': {'list': [{}]}},
    ]
    for payload in bad_payloads:
        with pytest.raises(TypeError):
            cargo_audit.evaluate_report(payload)


def test_cargo_audit_command(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    """Pass on unscored/empty reports, fail on scored reports, and support stdin."""
    ok_file = tmp_path / 'ok.json'
    ok_file.write_text(
        json.dumps(
            {'vulnerabilities': {'list': [{'advisory': {'id': 'RUSTSEC-1', 'cvss': None}}]}}
        ),
        encoding='utf-8',
    )
    cargo_audit.cargo_audit_command(str(ok_file))
    assert 'RUSTSEC-1' in capsys.readouterr().err

    bad_file = tmp_path / 'bad.json'
    bad_file.write_text(
        json.dumps(
            {'vulnerabilities': {'list': [{'advisory': {'id': 'RUSTSEC-2', 'cvss': '9.8'}}]}}
        ),
        encoding='utf-8',
    )
    with pytest.raises(SystemExit) as exc:
        cargo_audit.cargo_audit_command(str(bad_file))
    assert exc.value.code == 1
    assert 'RUSTSEC-2' in capsys.readouterr().err

    with patch.object(sys, 'stdin', io.StringIO('{"vulnerabilities":{"list":[]}}')):
        cargo_audit.cargo_audit_command('-')

    with pytest.raises(SystemExit):
        cargo_audit.cargo_audit_command('/nonexistent/report.json')


def test_check_report_passes_and_fails() -> None:
    """Accept >=90% files and report files below threshold."""
    ok = {
        'meta': {'branch_coverage': True},
        'files': {
            'mod.py': {
                'summary': {
                    'num_statements': 10,
                    'covered_lines': 9,
                    'num_branches': 0,
                    'covered_branches': 0,
                }
            }
        },
    }
    assert coverage.check_report(ok) == []

    low = {
        'meta': {'branch_coverage': True},
        'files': {
            'mod.py': {
                'summary': {
                    'num_statements': 10,
                    'covered_lines': 8,
                    'num_branches': 4,
                    'covered_branches': 3,
                }
            }
        },
    }
    failures = coverage.check_report(low)
    assert len(failures) == 2
    assert 'lines: 8/10' in failures[0]
    assert 'branches: 3/4' in failures[1]


def test_check_report_validation_errors() -> None:
    """Reject invalid thresholds, missing branch metadata, empty files, and malformed JSON."""
    with pytest.raises(ValueError, match='between 0 and 100'):
        coverage.check_report({'meta': {'branch_coverage': True}, 'files': {}}, minimum=101)
    with pytest.raises(ValueError, match='branch coverage is missing'):
        coverage.check_report({'files': {'a.py': {}}})
    with pytest.raises(ValueError, match='branch coverage is missing'):
        coverage.check_report({'meta': {'branch_coverage': False}, 'files': {'a.py': {}}})
    with pytest.raises(ValueError, match='No Python files'):
        coverage.check_report({'meta': {'branch_coverage': True}, 'files': {}})
    bad_payloads: list[object] = [
        [],
        {'meta': {'branch_coverage': True}},
        {'meta': {'branch_coverage': True}, 'files': {'a.py': 'bad'}},
        {'meta': {'branch_coverage': True}, 'files': {'a.py': {}}},
        {
            'meta': {'branch_coverage': True},
            'files': {
                'a.py': {
                    'summary': {
                        'num_statements': True,
                        'covered_lines': 1,
                        'num_branches': 0,
                        'covered_branches': 0,
                    }
                }
            },
        },
    ]
    for bad in bad_payloads:
        with pytest.raises(TypeError):
            coverage.check_report(bad)


def test_python_coverage_command(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    """CLI exits 0 when passing, 1 when below budget, and errors on missing files."""
    ok_path = tmp_path / 'ok.json'
    ok_path.write_text(
        json.dumps(
            {
                'meta': {'branch_coverage': True},
                'files': {
                    'a.py': {
                        'summary': {
                            'num_statements': 10,
                            'covered_lines': 10,
                            'num_branches': 2,
                            'covered_branches': 2,
                        }
                    }
                },
            }
        ),
        encoding='utf-8',
    )
    coverage.check_python_coverage_command(ok_path)

    low_path = tmp_path / 'low.json'
    low_path.write_text(
        json.dumps(
            {
                'meta': {'branch_coverage': True},
                'files': {
                    'a.py': {
                        'summary': {
                            'num_statements': 10,
                            'covered_lines': 5,
                            'num_branches': 2,
                            'covered_branches': 1,
                        }
                    }
                },
            }
        ),
        encoding='utf-8',
    )
    with pytest.raises(SystemExit) as exc:
        coverage.check_python_coverage_command(low_path)
    assert exc.value.code == 1
    assert 'below 90%' in capsys.readouterr().err

    with pytest.raises(SystemExit):
        coverage.check_python_coverage_command(Path('/nonexistent/cov.json'))
