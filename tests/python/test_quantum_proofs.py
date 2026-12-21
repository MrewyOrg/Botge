"""Exercise the quantum proof checks without Lean, Cargo or network access."""

import importlib
import json
import subprocess
import sys
from dataclasses import replace
from pathlib import Path
from typing import Any
from unittest.mock import ANY, patch

import pytest
from botge_dev.core.paths import repo_root
from botge_dev.proofs import common, quantum, vertical
from botge_dev.proofs import quantum_tex as tex

IV: Any = importlib.import_module('mpmath').iv

REPO = repo_root()
TEX_PATH = REPO / 'quantum' / 'docs' / 'botge-quantum.tex'

TABLE = r"""
\caption{Metrics.\label{tab:evaluated}}
  Quantity & Value & At \\
  \midrule
  profile & \( 0.2660 \), \( 0.2660 \), \( 0.7340 \), \( 1 \),
    \( 1.031\times 10^{-1} \) & \( (1, 1, 3) \) \\
  \( \min p_A \) & \( \approx 0.469031 \) & \( (10, 2, 6) \) \\
  \bottomrule
\end{table}
"""


def test_repository_specification_passes() -> None:
    """The committed `.tex` and Lean audit table agree and print the right decimals."""
    tex.verify_quantum_tex(REPO)


def test_printed_requires_the_whole_enclosure_to_round() -> None:
    """An enclosure passes only when every real in it rounds to the printed decimal."""
    prior_prec = IV.prec
    IV.prec = tex.PRECISION
    try:
        tex.printed(IV.mpf(['0.3074951', '0.3074954']), 6, '0.307495', 'floor')
        with pytest.raises(SystemExit, match=r'floor in .* does not print as 0\.307496'):
            tex.printed(tex.acceptance_floor(), 6, '0.307496', 'floor')
        with pytest.raises(SystemExit, match=r'does not print as 0\.307495'):
            tex.printed(IV.mpf(['0.307494', '0.3074954']), 6, '0.307495', 'floor')
    finally:
        IV.prec = prior_prec


def test_constants_must_still_be_printed() -> None:
    """A decimal the script proves fails once the .tex stops printing it as a whole number."""
    text = TEX_PATH.read_text(encoding='utf-8')
    tex.verify_constants(text, tex.min_acceptance(text))
    for edited in (
        text.replace('0.307495', '0.307496'),
        text.replace('0.307495', '0.3074951'),
    ):
        with pytest.raises(SystemExit, match=r'no longer prints 0\.307495'):
            tex.verify_constants(edited, tex.min_acceptance(edited))
    with pytest.raises(SystemExit, match=r'no longer prints 0\.469031'):
        tex.verify_constants(text.replace('0.469031', '0.469032'), tex.min_acceptance(text))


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
    with pytest.raises(SystemExit, match=r'tab:evaluated.* not found'):
        tex.verify_quantum_tex(tmp_path)


def test_numbers_parse_in_tex_notation() -> None:
    """LaTeX scientific notation reads as exact decimals."""
    assert tex.tex_numbers(r'0.1734 and 1.31 \times 10^{-1}') == [
        tex.Decimal('0.1734'),
        tex.Decimal('0.131'),
    ]


def test_malformed_sources_are_rejected() -> None:
    """Missing sections, absent `min p_A`, and malformed profile rows fail."""
    assert tex.min_acceptance(TABLE) == '0.469031'
    with pytest.raises(SystemExit, match='single min'):
        tex.min_acceptance(TABLE.replace('min p_A', 'min q_A'))
    with pytest.raises(SystemExit, match='not found'):
        tex.section(r'\label{prop:certificate}', r'\label', 'never')
    spec_path = REPO / 'quantum' / 'proofs' / 'spec.json'
    bad_row = TEX_PATH.read_text(encoding='utf-8').replace(r'\( 1 \),', 'bad,')
    with pytest.raises(SystemExit, match='malformed profile values'):
        tex.verify_spec(bad_row, spec_path)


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


def test_quantum_scan_catches_compiler_trust(tmp_path: Path) -> None:
    """The quantum scan rejects every shortcut the kernel must not trust."""
    source = tmp_path / 'Shortcut.lean'
    source.write_text(
        'unsafe def raw : Nat := 0\n'
        '@[implemented_by raw] def hidden : Nat := 1\n'
        '@[extern "c"] opaque foreign : Nat\n'
        'example : True := by bv_decide\n'
        'theorem bad : True := Lean.ofReduceBool true\n'
        'axiom trust : True := Lean.trustCompiler\n',
        encoding='utf-8',
    )
    found = '\n'.join(
        common.scan_lean(
            [source],
            root=tmp_path,
            extra_patterns=common.STRICT_FORBIDDEN_LEAN,
        )
    )
    for token in (
        '`unsafe`',
        '`@[implemented_by]`',
        '`@[extern]`',
        '`opaque` declaration',
        '`bv_decide`',
        '`Lean.ofReduceBool`',
        '`Lean.trustCompiler`',
    ):
        assert token in found, token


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
        patch.object(common, 'run_leancheckers') as checker_mock,
        patch.object(vertical, 'verify_export_spec') as spec_mock,
    ):
        quantum.check_lean(REPO)
    assert [call.args for call in run_mock.call_args_list] == [
        (('lake', 'build'), lean_root),
        (('lake', 'lint'), lean_root),
        (('lake', 'exe', 'audit_axioms'), lean_root),
    ]
    checker_mock.assert_called_once_with('lake', quantum.leanchecker_modules(REPO), lean_root)
    spec_mock.assert_called_once_with(quantum.SPEC, REPO, lake='lake')

    with (
        patch.object(common, 'require_tool', return_value='lake'),
        patch.object(common, 'run_proof_cmd') as run_mock,
        patch.object(common, 'run_leancheckers'),
    ):
        common.run_lean_suite(lean_root, lake_hint='hint', write_owned=lean_root / 'owned.txt')
    assert run_mock.call_args_list[-1].args == (
        ('lake', 'exe', 'audit_axioms', '--write-owned', str(lean_root / 'owned.txt')),
        lean_root,
    )


def test_run_leancheckers_reports_timing_and_failures(
    tmp_path: Path,
    capsys: pytest.CaptureFixture[str],
) -> None:
    """`run_leancheckers` logs per-module durations and reports failing modules."""
    ok_proc = type('Proc', (), {'returncode': 0, 'stdout': '', 'stderr': ''})()
    with patch.object(common.subprocess, 'run', return_value=ok_proc) as sub_mock:
        common.run_leancheckers('lake', ('BotgeLean.A', 'BotgeLean.B'), tmp_path)
    out = capsys.readouterr().out
    assert 'leanchecker BotgeLean.A: ok' in out
    assert 'leanchecker BotgeLean.B: ok' in out
    assert sub_mock.call_count == 2

    bad_proc = type('Proc', (), {'returncode': 1, 'stdout': '', 'stderr': 'kernel error'})()
    with (
        patch.object(common.subprocess, 'run', return_value=bad_proc),
        pytest.raises(SystemExit, match=r'BotgeLean\.A failed with status 1'),
    ):
        common.run_leancheckers('lake', ('BotgeLean.A',), tmp_path)


def test_checker_jobs_caps_by_memory_and_env(monkeypatch: pytest.MonkeyPatch) -> None:
    """`checker_jobs` limits concurrency by physical RAM and honors `BOTGE_LEANCHECKER_JOBS`."""
    monkeypatch.delenv('BOTGE_LEANCHECKER_JOBS', raising=False)
    monkeypatch.setattr(common.os, 'cpu_count', lambda: 10)
    monkeypatch.setattr(common.os, 'sched_getaffinity', None, raising=False)
    page_size = 16384
    gib_16_pages = (16 * common.GIB) // page_size
    gib_8_pages = (8 * common.GIB) // page_size

    def fake_sysconf_16(name: str) -> int:
        return page_size if name == 'SC_PAGE_SIZE' else gib_16_pages

    def fake_sysconf_8(name: str) -> int:
        return page_size if name == 'SC_PAGE_SIZE' else gib_8_pages

    monkeypatch.setattr(common.os, 'sysconf', fake_sysconf_16, raising=False)
    assert common.checker_jobs() == 2
    monkeypatch.setattr(common.os, 'sysconf', fake_sysconf_8, raising=False)
    assert common.checker_jobs() == 1

    monkeypatch.setenv('BOTGE_LEANCHECKER_JOBS', '3')
    assert common.checker_jobs() == 3

    monkeypatch.setenv('BOTGE_LEANCHECKER_JOBS', '0')
    with pytest.raises(SystemExit, match='BOTGE_LEANCHECKER_JOBS must be >= 1'):
        common.checker_jobs()


def test_verify_export_spec_detects_drift(tmp_path: Path) -> None:
    """`verify_export_spec` passes on exact match and fails when `spec.json` drifts."""
    spec_dir = tmp_path / 'quantum' / 'proofs'
    lean_root = spec_dir / 'lean'
    lean_root.mkdir(parents=True)
    with pytest.raises(SystemExit, match='Missing Lean specification manifest'):
        quantum.verify_export_spec(tmp_path, lake='lake')

    spec_path = spec_dir / 'spec.json'
    spec_path.write_text('{\n  "ok": true\n}\n', encoding='utf-8')
    fake_proc = type('Proc', (), {'returncode': 0, 'stdout': '{"ok": true}\n', 'stderr': ''})()
    with (
        patch.object(vertical, 'run_proof_cmd') as run_mock,
        patch.object(vertical.subprocess, 'run', return_value=fake_proc),
    ):
        quantum.verify_export_spec(tmp_path, lake='lake')
    run_mock.assert_called_once_with(('lake', 'build', 'BotgeLean.ExportSpec'), lean_root)

    failing_proc = type('Proc', (), {'returncode': 1, 'stdout': '', 'stderr': 'boom'})()
    with (
        patch.object(vertical, 'run_proof_cmd'),
        patch.object(vertical.subprocess, 'run', return_value=failing_proc),
        pytest.raises(SystemExit, match='failed with status 1'),
    ):
        quantum.verify_export_spec(tmp_path, lake='lake')

    drifted_proc = type('Proc', (), {'returncode': 0, 'stdout': '{"ok": false}\n', 'stderr': ''})()
    with (
        patch.object(vertical, 'run_proof_cmd'),
        patch.object(vertical.subprocess, 'run', return_value=drifted_proc),
        pytest.raises(SystemExit, match='out of sync'),
    ):
        quantum.verify_export_spec(tmp_path, lake='lake')


def test_verify_spec_reports_mismatch() -> None:
    """`verify_spec` rejects drifted constants against committed `spec.json`."""
    spec_path = REPO / 'quantum' / 'proofs' / 'spec.json'
    text = TEX_PATH.read_text(encoding='utf-8')
    audit = (REPO / 'quantum' / 'proofs' / 'lean' / 'BotgeLean' / 'AuditAxioms.lean').read_text(
        encoding='utf-8'
    )
    tex.verify_spec(text, spec_path, audit=audit)
    with pytest.raises(SystemExit, match='spec bound acceptance_floor'):
        tex.verify_spec(text.replace('0.307495', '0.307496'), spec_path, audit=audit)
    with pytest.raises(SystemExit, match=r'talbot cert 1/3'):
        tex.verify_spec(text.replace('18.747252', '18.747299'), spec_path, audit=audit)
    dropped = text.replace(r'\( 1/10 \) & \( 0 \) & \( 43.969665 \) & \( 6.14357 \) \\', '')
    with pytest.raises(SystemExit, match=r'talbot cert count'):
        tex.verify_spec(dropped, spec_path, audit=audit)


def test_script_and_cargo_stages_run_fixed_commands() -> None:
    """The symbolic and rust stages run their scripts and Cargo from the repository."""
    with (
        patch.object(vertical, 'require_tool', return_value='cargo'),
        patch.object(vertical, 'run_proof_cmd') as run_mock,
    ):
        quantum.check_symbolic(REPO)
        quantum.check_rust(REPO)
    commands = [call.args for call in run_mock.call_args_list]
    assert commands[0] == (
        (sys.executable, str(REPO / 'quantum' / 'proofs' / 'symbolic' / 'verify_symbolic.py')),
        REPO,
    )
    assert commands[1] == (
        ('cargo', 'fmt', '--check', '-p', 'botge-quantum'),
        REPO,
    )


def test_quantum_command_runs_selected_stages_in_order(
    capsys: pytest.CaptureFixture[str],
) -> None:
    """`--only` keeps the canonical order and rejects unknown stages."""

    def _noop_tex(_root: Path) -> None:
        return None

    patched_spec = replace(quantum.SPEC, tex_verifier=_noop_tex)
    with (
        patch.object(quantum, 'repo_root', return_value=REPO),
        patch.object(quantum, 'SPEC', patched_spec),
        patch.object(vertical, 'check_lean'),
    ):
        quantum.quantum_command(only=('tex', 'lean'))
    assert 'Proof checks passed: lean, tex.' in capsys.readouterr().out

    with (
        patch.object(quantum, 'repo_root', return_value=REPO),
        pytest.raises(SystemExit, match='Unknown stage'),
    ):
        quantum.quantum_command(only=('coq',))

    qmods = quantum.leanchecker_modules(REPO)
    assert 'BotgeLean.AuditAxioms' not in qmods
    assert 'BotgeLean.ExportSpec' not in qmods

    with (
        patch.object(quantum, 'repo_root', return_value=REPO),
        patch.object(vertical, 'check_lean') as lean_mock,
    ):
        quantum.quantum_command(only=('lean',), paranoid=True, skip_nanoda=True)
    lean_mock.assert_called_once_with(quantum.SPEC, REPO, paranoid=True, include_nanoda=False)

    with (
        patch.object(vertical.common, 'scan_lean', return_value=['bad.lean:1: `sorry`']),
        pytest.raises(SystemExit, match='`sorry`'),
    ):
        quantum.check_lean(REPO)

    with (
        patch.object(vertical.common, 'scan_lean', return_value=[]),
        patch.object(vertical, 'run_lean_suite') as suite_mock,
        patch.object(vertical.common, 'require_tool', return_value='lake'),
        patch.object(vertical, 'verify_export_spec') as export_mock,
        patch.object(vertical, 'run_paranoid_checkers') as paranoid_mock,
    ):
        quantum.check_lean(REPO)
        quantum.check_lean(REPO, paranoid=True, include_nanoda=False)
    assert suite_mock.call_count == 2
    assert suite_mock.call_args_list[0].kwargs['write_owned'] is None
    assert isinstance(suite_mock.call_args_list[1].kwargs['write_owned'], Path)
    assert export_mock.call_count == 2
    paranoid_mock.assert_called_once_with(
        'lake',
        'BotgeLean',
        REPO / 'quantum' / 'proofs' / 'lean',
        config=common.ParanoidConfig(
            include_nanoda=False,
            owned_path=ANY,
            required_theorems=common.spec_required_theorems(
                REPO / 'quantum' / 'proofs' / 'spec.json'
            ),
        ),
    )


def test_paranoid_jobs_and_verify_export_axioms(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """`paranoid_jobs` caps worker count and `verify_export_axioms` checks axioms/theorems."""
    monkeypatch.delenv('BOTGE_LEANCHECKER_JOBS', raising=False)
    monkeypatch.setattr(common.os, 'cpu_count', lambda: 16)
    monkeypatch.setattr(common.os, 'sched_getaffinity', None, raising=False)
    assert common.paranoid_jobs() == common.MAX_PARANOID_JOBS
    monkeypatch.setenv('BOTGE_LEANCHECKER_JOBS', '2')
    assert common.paranoid_jobs() == 2

    export_file = tmp_path / 'export.ndjson'
    export_file.write_text(
        '{"in":1,"str":{"pre":0,"str":"propext"}}\n'
        '{"in":2,"str":{"pre":0,"str":"Classical"}}\n'
        '{"in":3,"str":{"pre":2,"str":"choice"}}\n'
        '{"in":4,"num":{"pre":2,"i":0}}\n'
        '{"in":5,"other":{}}\n'
        '{"in":6,"str":{"pre":0,"str":"MyThm"}}\n'
        '{"def":{"name":1}}\n'
        '{"thm":{"name":0}}\n'
        '{"thm":{"name":6}}\n'
        '{"axiom":{"isUnsafe":false,"name":1}}\n'
        '{"axiom":{"isUnsafe":false,"name":3}}\n\n',
        encoding='utf-8',
    )
    assert common.verify_export_axioms(export_file, required_theorems=('MyThm',)) == {
        'propext',
        'Classical.choice',
    }
    with pytest.raises(SystemExit, match='Missing required theorem'):
        common.verify_export_axioms(export_file, required_theorems=('MyThm', 'OtherThm'))

    unsafe_file = tmp_path / 'unsafe.ndjson'
    unsafe_file.write_text(
        '{"in":1,"str":{"pre":0,"str":"propext"}}\n{"axiom":{"isUnsafe":true,"name":1}}\n',
        encoding='utf-8',
    )
    with pytest.raises(SystemExit, match='Unsafe exported axiom'):
        common.verify_export_axioms(unsafe_file)

    bad_file = tmp_path / 'bad.ndjson'
    bad_file.write_text(
        '{"in":1,"str":{"pre":0,"str":"sorryAx"}}\n{"axiom":{"isUnsafe":false,"name":1}}\n',
        encoding='utf-8',
    )
    with pytest.raises(SystemExit, match='Non-standard exported axiom'):
        common.verify_export_axioms(bad_file)


def test_spec_required_theorems_parses_all_layouts(tmp_path: Path) -> None:
    """`spec_required_theorems` handles dict-of-str, dict-of-list, and list-of-dicts shapes."""
    assert 'BotgeLean.Paper.thm_qft_dft' in common.spec_required_theorems(
        REPO / 'quantum' / 'proofs' / 'spec.json'
    )
    assert 'BotgeChemLean.thm_3_2_stoichiometry' in common.spec_required_theorems(
        REPO / 'chemistry' / 'proofs' / 'spec.json'
    )
    assert 'BotgeAnalysisLean.Paper.thm_su3d_area_law' in common.spec_required_theorems(
        REPO / 'analysis' / 'proofs' / 'spec.json'
    )
    mixed = tmp_path / 'mixed.json'
    mixed.write_text('{"theorems": {"a": 42, "b": ["T1", 99]}}', encoding='utf-8')
    assert common.spec_required_theorems(mixed) == ('T1',)
    bad = tmp_path / 'bad.json'
    bad.write_text('{"theorems": "invalid"}', encoding='utf-8')
    with pytest.raises(SystemExit, match='Missing or malformed `theorems`'):
        common.spec_required_theorems(bad)


def _fake_write_owned(cmd: list[str] | tuple[str, ...], _cwd: Path) -> None:
    cmd_list = list(cmd)
    if '--write-owned' in cmd_list:
        Path(cmd_list[-1]).write_text('BotgeLean.One\n', encoding='utf-8')


def test_run_paranoid_checkers_executes_all_kernels(tmp_path: Path) -> None:
    """`run_paranoid_checkers` exports once and invokes all 5 bundled Lean 4 kernels."""
    ran: list[list[str]] = []
    seen_nanoda_cfg: list[dict[str, object]] = []

    def fake_subproc_run(
        cmd: list[str],
        *,
        stdout: object = None,
        **_kwargs: object,
    ) -> subprocess.CompletedProcess[str]:
        ran.append(list(cmd))
        if 'leanexport' in cmd and hasattr(stdout, 'write'):
            stdout.write(b'{"in":1,"str":{"pre":0,"str":"propext"}}\n')  # type: ignore[union-attr]
        if 'nanoda_bin' in cmd:
            seen_nanoda_cfg.append(json.loads(Path(cmd[-1]).read_text(encoding='utf-8')))
        return subprocess.CompletedProcess(cmd, 0, stdout='', stderr='')

    with (
        patch.object(common, 'run_proof_cmd', side_effect=_fake_write_owned),
        patch.object(common.subprocess, 'run', side_effect=fake_subproc_run),
        patch.object(common, 'paranoid_jobs', return_value=3),
    ):
        common.run_paranoid_checkers(
            'lake', 'BotgeLean', tmp_path, config=common.ParanoidConfig(include_nanoda=True)
        )

    assert len(seen_nanoda_cfg) == 1
    assert seen_nanoda_cfg[0]['num_threads'] == 1
    assert seen_nanoda_cfg[0]['unpermitted_axiom_hard_error'] is True
    assert any('con-leche' in c and '--jobs=3' in c for c in ran)
    assert any('con-ron' in c and '--jobs=3' in c for c in ran)


def test_run_paranoid_checkers_handles_failures(tmp_path: Path) -> None:
    """`run_paranoid_checkers` formats exit reasons, empty owned lists, and export failures."""

    def fail_con_ron(
        cmd: list[str], *, stdout: object = None, **_kwargs: object
    ) -> subprocess.CompletedProcess[str]:
        if 'leanexport' in cmd and hasattr(stdout, 'write'):
            stdout.write(b'{"in":1,"str":{"pre":0,"str":"propext"}}\n')  # type: ignore[union-attr]
            return subprocess.CompletedProcess(cmd, 0, stdout='', stderr='')
        if 'con-ron' in cmd:
            return subprocess.CompletedProcess(cmd, 2, stdout='', stderr='declined')
        return subprocess.CompletedProcess(cmd, 0, stdout='', stderr='')

    with (
        patch.object(common, 'run_proof_cmd', side_effect=_fake_write_owned),
        patch.object(common.subprocess, 'run', side_effect=fail_con_ron),
        pytest.raises(SystemExit, match=r'con-ron declined inductive block class \(status 2\)'),
    ):
        common.run_paranoid_checkers(
            'lake',
            'BotgeLean',
            tmp_path,
            config=common.ParanoidConfig(include_nanoda=False),
        )

    def empty_owned(cmd: list[str] | tuple[str, ...], _cwd: Path) -> None:
        Path(cmd[-1]).write_text('\n', encoding='utf-8')

    with (
        patch.object(common, 'run_proof_cmd', side_effect=empty_owned),
        pytest.raises(SystemExit, match='produced no declarations'),
    ):
        common.run_paranoid_checkers('lake', 'BotgeLean', tmp_path)

    def fail_export(cmd: list[str], **_kwargs: object) -> subprocess.CompletedProcess[bytes]:
        return subprocess.CompletedProcess(cmd, 1, stdout=b'', stderr=b'export boom')

    with (
        patch.object(common, 'run_proof_cmd', side_effect=_fake_write_owned),
        patch.object(common.subprocess, 'run', side_effect=fail_export),
        pytest.raises(SystemExit, match='leanexport BotgeLean failed with status 1'),
    ):
        common.run_paranoid_checkers('lake', 'BotgeLean', tmp_path)

    def fail_silent_con_leche(
        cmd: list[str], *, stdout: object = None, **_kwargs: object
    ) -> subprocess.CompletedProcess[str]:
        if 'leanexport' in cmd and hasattr(stdout, 'write'):
            stdout.write(b'{"in":1,"str":{"pre":0,"str":"propext"}}\n')  # type: ignore[union-attr]
            return subprocess.CompletedProcess(cmd, 0, stdout='', stderr='')
        if 'con-leche' in cmd:
            return subprocess.CompletedProcess(cmd, 1, stdout='', stderr='')
        return subprocess.CompletedProcess(cmd, 0, stdout='', stderr='')

    with (
        patch.object(common, 'run_proof_cmd', side_effect=_fake_write_owned),
        patch.object(common.subprocess, 'run', side_effect=fail_silent_con_leche),
        pytest.raises(SystemExit, match=r'con-leche rejected proof \(status 1\)'),
    ):
        common.run_paranoid_checkers(
            'lake',
            'BotgeLean',
            tmp_path,
            config=common.ParanoidConfig(include_nanoda=False),
        )


def test_run_paranoid_checkers_reuses_preowned(tmp_path: Path) -> None:
    """`run_paranoid_checkers` reuses `owned_path` and checks required theorems."""
    preowned = tmp_path / 'preowned.txt'
    preowned.write_text('BotgeLean.One\n', encoding='utf-8')

    def fake_preowned_run(
        cmd: list[str], *, stdout: object = None, **_kwargs: object
    ) -> subprocess.CompletedProcess[str]:
        if 'leanexport' in cmd and hasattr(stdout, 'write'):
            stdout.write(  # type: ignore[union-attr]
                b'{"in":1,"str":{"pre":0,"str":"BotgeLean"}}\n'
                b'{"in":2,"str":{"pre":1,"str":"One"}}\n'
                b'{"thm":{"name":2}}\n'
            )
        return subprocess.CompletedProcess(cmd, 0, stdout='', stderr='')

    with (
        patch.object(common, 'run_proof_cmd') as rpc_mock,
        patch.object(common.subprocess, 'run', side_effect=fake_preowned_run),
    ):
        common.run_paranoid_checkers(
            'lake',
            'BotgeLean',
            tmp_path,
            config=common.ParanoidConfig(
                include_nanoda=False,
                owned_path=preowned,
                required_theorems=('BotgeLean.One',),
            ),
        )
    rpc_mock.assert_not_called()

    with pytest.raises(SystemExit, match='missing required theorem'):
        common.run_paranoid_checkers(
            'lake',
            'BotgeLean',
            tmp_path,
            config=common.ParanoidConfig(
                include_nanoda=False,
                owned_path=preowned,
                required_theorems=('BotgeLean.Two',),
            ),
        )

    assert common.discover_leanchecker_modules(tmp_path / 'missing', 'Pkg') == ()
