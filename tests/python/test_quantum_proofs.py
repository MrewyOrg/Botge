"""Exercise the quantum proof checks without Lean, Cargo or network access."""

import importlib
import sys
from pathlib import Path
from typing import Any
from unittest.mock import patch

import pytest
from botge_dev.core.paths import repo_root
from botge_dev.proofs import common, quantum
from botge_dev.proofs import quantum_tex as tex

IV: Any = importlib.import_module('mpmath').iv

REPO = repo_root()
TEX_PATH = REPO / 'quantum' / 'docs' / 'botge-quantum.tex'

TABLE = r"""
\caption{Metrics.\label{tab:domain-profile}}
  \((n_b, n_o, L)\) & a & b & c & d & e & f \\
  \midrule
  \((1, 1, 3)\) & \(0.1734\) & \(1.0000\) & \(1.0000\) & \(1.00\) & \(0.1702\)
    & \(1.31 \times 10^{-1}\) \\
  \bottomrule
"""
PROPOSITION = r"""
\label{prop:certificate}
  Quantity & Value & At \\
  \( \min p_A \) & \( \approx 0.260070 \) & \( (9, 7, 6) \) \\
  \( \max \Prob(\tau > 256) \) &
    \( = {(1 - \min p_A)}^{256} \approx 3.26 \times 10^{-34} \) & \( (9, 7, 6) \) \\
\end{proposition}
"""
CERTIFICATE = """
check(&|m| m.acceptance, Config::new(9, 7, 6), &|m| m.acceptance.within(0.260_070, 1e-6));
let bound = 3.26e-34;
fn table_one_rows_match_the_simulation() {
  let rows = [
    (1, 1, 3, 0.1734, 1.0000, 1.0000, 1.00, 0.1702, 1.31e-1),
  ];
}
"""


def test_repository_specification_passes() -> None:
    """The committed `.tex` and Lean audit table agree and print the right decimals."""
    tex.verify_quantum_tex(REPO)


def test_printed_requires_the_whole_enclosure_to_round() -> None:
    """An enclosure passes only when every real in it rounds to the printed decimal."""
    IV.prec = tex.PRECISION
    tex.printed(IV.mpf(['0.661387927', '0.661387934']), 8, '0.66138793', 'u_1')
    with pytest.raises(SystemExit, match=r'u_1 in .* does not print as 0\.66138794'):
        tex.printed(tex.coupling_scale(1), 8, '0.66138794', 'u_1')
    with pytest.raises(SystemExit, match=r'does not print as 0\.66138793'):
        tex.printed(IV.mpf(['0.661387924', '0.661387928']), 8, '0.66138793', 'u_1')


def test_constants_must_still_be_printed() -> None:
    """A decimal the script proves fails once the .tex stops printing it as a whole number."""
    text = TEX_PATH.read_text(encoding='utf-8')
    tex.verify_constants(text, tex.min_acceptance(text))
    for edited in (
        text.replace('0.32848854', '0.32848855'),
        text.replace('0.32848854', '0.328488541'),
    ):
        with pytest.raises(SystemExit, match=r'no longer prints 0\.32848854'):
            tex.verify_constants(edited, tex.min_acceptance(edited))
    with pytest.raises(SystemExit, match=r'no longer prints 0\.9460'):
        tex.verify_constants(text.replace('0.9460', '0.9461'), tex.min_acceptance(text))


def test_binary_entropy_edges() -> None:
    """Certain outcomes carry no entropy and a fair coin carries one bit."""
    assert tex.binary_entropy(IV.mpf(0)) == 0
    assert tex.binary_entropy(IV.mpf(1)) == 0
    assert 1 in tex.binary_entropy(IV.mpf('0.5'))


def test_scope_reports_implementation_vocabulary() -> None:
    """Forbidden tokens are reported by line, but the `eq:pool-cap` label is allowed."""
    tex.verify_specification_scope(
        'A pure theorem.\n\\label{eq:pool-cap} see \\eqref{eq:pool-cap} and \\ref{eq:pool-cap}\n'
    )
    with pytest.raises(SystemExit) as raised:
        tex.verify_specification_scope('Fine.\nThe Discord sidecar.\n')
    message = str(raised.value)
    assert "'Discord' on line 2" in message
    assert "'sidecar' on line 2" in message


def test_scope_tokens_need_a_word_start() -> None:
    """A token inside a longer word is allowed; the token or its plural is not."""
    tex.verify_specification_scope('A remote demotion.\n')
    for line in ('Two emotes.\n', 'An emote.\n'):
        with pytest.raises(SystemExit, match="'emote' on line 1"):
            tex.verify_specification_scope(line)


def test_traceability_requires_matching_labels() -> None:
    """Every `.tex` label needs an audit entry, and every audit entry needs a `.tex` label."""
    text = '\\label{thm:budget} \\label{def:pool} \\label{eq:ignored}'
    audit = '("thm:budget", [`a]),\n("def:pool", [`b])'
    tex.verify_traceability(text, audit)
    with pytest.raises(SystemExit, match=r"without audited Lean theorems: \['def:pool'\]"):
        tex.verify_traceability(text, '("thm:budget", [`a])')
    with pytest.raises(SystemExit, match=r"missing from the .tex: \['rem:extra'\]"):
        tex.verify_traceability(text, audit + ',\n("rem:extra", [`c])')
    with pytest.raises(SystemExit, match='no environment labels'):
        tex.verify_traceability('\\label{eq:only}', audit)


def test_verify_quantum_tex_reads_configured_files(tmp_path: Path) -> None:
    """`verify_quantum_tex` checks the files under `root`."""
    tex_path = tmp_path / 'quantum' / 'docs' / 'botge-quantum.tex'
    tex_path.parent.mkdir(parents=True)
    tex_path.write_text('\\label{prop:one}\n', encoding='utf-8')
    audit_path = tmp_path / 'quantum' / 'proofs' / 'lean' / 'BotgeLean' / 'AuditAxioms.lean'
    audit_path.parent.mkdir(parents=True)
    audit_path.write_text('("prop:two", [`x])\n', encoding='utf-8')
    with pytest.raises(SystemExit, match=r'prop:certificate.* not found'):
        tex.verify_quantum_tex(tmp_path)


def test_numbers_parse_in_both_notations() -> None:
    """LaTeX scientific notation and Rust literals with separators read as exact decimals."""
    assert tex.tex_numbers(r'0.1734 and 1.31 \times 10^{-1}') == [
        tex.Decimal('0.1734'),
        tex.Decimal('0.131'),
    ]
    assert tex.rust_numbers('within(0.260_070, 1e-6) x1.5 3.26e-34') == [
        tex.Decimal('0.260070'),
        tex.Decimal('3.26e-34'),
    ]


def test_matching_certificate_passes() -> None:
    """Equal Table 1 rows and covered Proposition 4.3 values pass, and `min p_A` is read."""
    text = TABLE + PROPOSITION
    tex.verify_certificate(text, CERTIFICATE)
    assert tex.min_acceptance(text) == '0.260070'
    assert tex.tex_table_one(text) == tex.certificate_table_one(CERTIFICATE)


@pytest.mark.parametrize(
    ('replacement', 'message'),
    [
        (('0.1702', '0.1703'), 'certificate Table 1 rows'),
        (('3.26e-34', '3.27e-34'), r'Proposition 4\.3 \[Decimal'),
        (('Config::new(9, 7, 6)', 'Config::new(9, 7, 5)'), r'\(9, 7, 6\)'),
        (('let bound = 3.26e-34;', '// 3.26e-34'), r'Proposition 4\.3'),
    ],
)
def test_certificate_differences_are_reported(replacement: tuple[str, str], message: str) -> None:
    """A changed row, an unchecked value or an unchecked configuration fails."""
    text = TABLE + PROPOSITION
    source = CERTIFICATE.replace(*replacement)
    with pytest.raises(SystemExit, match=message):
        tex.verify_certificate(text, source)


def test_malformed_sources_are_rejected() -> None:
    """Missing sections, malformed rows, empty tables and an absent `min p_A` fail."""
    with pytest.raises(SystemExit, match='not found'):
        tex.tex_table_one('no table')
    with pytest.raises(SystemExit, match='malformed Table 1'):
        tex.tex_table_one(TABLE.replace(r' & \(1.00\)', ''))
    with pytest.raises(SystemExit, match='Table 1 has no rows'):
        tex.tex_table_one(r'\label{tab:domain-profile} \midrule \bottomrule')
    with pytest.raises(SystemExit, match='single min'):
        tex.min_acceptance(PROPOSITION.replace('min p_A', 'min q_A'))
    with pytest.raises(SystemExit, match='not found'):
        tex.section(r'\label{prop:certificate}', r'\label', 'never')
    with pytest.raises(SystemExit, match=r'Proposition 4\.3 has no rows'):
        tex.verify_certificate(TABLE + r'\label{prop:certificate} \end{proposition}', CERTIFICATE)


def test_lean_sources_exist_and_scan_clean() -> None:
    """The root module and every `BotgeLean` module are scanned, and they are clean."""
    sources = quantum.lean_sources(REPO)
    assert sources[0].name == 'BotgeLean.lean'
    assert len(sources) > 1
    assert all(path.is_file() for path in sources)
    assert common.scan_lean(sources, root=REPO) == []


def test_scan_lean_reports_each_violation(tmp_path: Path) -> None:
    """CRLF, whitespace, width and every forbidden construct are reported with locations."""
    clean = tmp_path / 'Clean.lean'
    clean.write_text('theorem ok : True := trivial\n', encoding='utf-8')
    dirty = tmp_path / 'Dirty.lean'
    dirty.write_bytes(
        b'theorem a : True := by sorry \r\n'
        b'\tadmit\n'
        b'axiom bad : False\n'
        b'public noncomputable axiom bad2 : False\n'
        b'example : 1 = 1 := by native_decide\n'
        b'#print axioms a\n'
        b'set_option linter.all false\n' + b'-' * 101 + b'\n'
    )
    assert common.scan_lean([clean, dirty], root=tmp_path) == [
        'Dirty.lean: CRLF line endings',
        'Dirty.lean:1: trailing whitespace',
        'Dirty.lean:1: `sorry`',
        'Dirty.lean:2: tab character',
        'Dirty.lean:2: `admit`',
        'Dirty.lean:3: axiom declaration',
        'Dirty.lean:4: axiom declaration',
        'Dirty.lean:5: `native_decide` (trusts the compiler)',
        'Dirty.lean:6: `#print axioms` (use `lake exe audit_axioms`)',
        'Dirty.lean:7: `set_option` (configure options in lakefile.toml)',
        'Dirty.lean:8: line longer than 100 columns',
    ]


def test_check_lean_scans_before_building() -> None:
    """Scan errors stop the stage before Lake runs; a clean scan runs build, lint and audit."""
    with (
        patch.object(common, 'scan_lean', return_value=['A.lean:1: `sorry`']),
        patch.object(common, 'run_proof_cmd') as run_mock,
        pytest.raises(SystemExit, match=r'A\.lean:1: `sorry`'),
    ):
        quantum.check_lean(REPO)
    run_mock.assert_not_called()

    lean_root = REPO / 'quantum' / 'proofs' / 'lean'
    with (
        patch.object(common, 'scan_lean', return_value=[]),
        patch.object(common, 'require_tool', return_value='lake'),
        patch.object(common, 'run_proof_cmd') as run_mock,
    ):
        quantum.check_lean(REPO)
    assert [call.args for call in run_mock.call_args_list] == [
        (('lake', 'build'), lean_root),
        (('lake', 'lint'), lean_root),
        (('lake', 'exe', 'audit_axioms'), lean_root),
    ]


def test_script_and_cargo_stages_run_fixed_commands() -> None:
    """The symbolic and rust stages run their scripts and Cargo from the repository."""
    with (
        patch.object(quantum, 'require_tool', return_value='cargo'),
        patch.object(quantum, 'run_proof_cmd') as run_mock,
    ):
        quantum.check_symbolic(REPO)
        quantum.check_rust(REPO)
    commands = [call.args for call in run_mock.call_args_list]
    assert commands[0] == (
        (sys.executable, str(REPO / 'quantum' / 'proofs' / 'symbolic' / 'verify_symbolic.py')),
        REPO,
    )
    assert commands[1] == (
        ('cargo', 'fmt', '--check', '-p', 'botge-quantum', '-p', 'botge-quantum-certificate'),
        REPO,
    )


def test_quantum_command_runs_selected_stages_in_order(
    capsys: pytest.CaptureFixture[str],
) -> None:
    """`--only` keeps the canonical order and rejects unknown stages."""
    with (
        patch.object(quantum, 'repo_root', return_value=REPO),
        patch.object(quantum, 'check_lean'),
        patch.object(quantum, 'verify_quantum_tex'),
    ):
        quantum.quantum_command(only=('tex', 'lean'))
    assert 'Proof checks passed: lean, tex.' in capsys.readouterr().out

    with (
        patch.object(quantum, 'repo_root', return_value=REPO),
        pytest.raises(SystemExit, match='Unknown stage'),
    ):
        quantum.quantum_command(only=('coq',))
