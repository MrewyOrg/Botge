"""Exercise the chemistry proof modules without Lean, Cargo, or sidecar HTTP calls."""

import re
import subprocess
import sys
import types
from dataclasses import replace
from pathlib import Path
from unittest.mock import ANY, MagicMock, patch

import pytest
from botge_dev.core.paths import repo_root
from botge_dev.proofs import chemistry as chem_check
from botge_dev.proofs import chemistry_tex as chem_tex
from botge_dev.proofs import common, vertical

REPO = repo_root()
REAL_RUST_ATLAS = REPO / 'crates' / 'botge-chemistry' / 'src' / 'atlas.rs'

_CANONICAL_SMILES: dict[str, str] = {
    'CC(=C)C=C': 'C=CC(=C)C',
    'C1=CC=CCC1': 'C1=CCCC=C1',
    'O=C1OC(=O)C=C1': 'O=C1C=CC(=O)O1',
    'COC(=O)C=C': 'C=CC(=O)OC',
    'CC(=O)C=C': 'C=CC(C)=O',
    'CC(=O)C': 'CC(C)=O',
    'CC(=O)CC(=O)C': 'CC(=O)CC(C)=O',
}

_FORMULAS_BY_CANONICAL: dict[str, str] = {
    'C=CC=C': 'C4H6',
    'C=CC(=C)C': 'C5H8',
    'C1=CCCC=C1': 'C6H8',
    'C1=CCC=C1': 'C5H6',
    'O=C1C=CC(=O)O1': 'C4H2O3',
    'C=CC(=O)OC': 'C4H6O2',
    'C=CC#N': 'C3H3N',
    'C=CC(C)=O': 'C4H6O',
    'CC(=O)O': 'C2H4O2',
    'CCC(=O)O': 'C3H6O2',
    'O=C(O)c1ccccc1': 'C7H6O2',
    'CO': 'CH4O',
    'CCO': 'C2H6O',
    'OCc1ccccc1': 'C7H8O',
    'CN': 'CH5N',
    'CCN': 'C2H7N',
    'Nc1ccccc1': 'C6H7N',
    'C1CCNC1': 'C4H9N',
    'CC=O': 'C2H4O',
    'CCC=O': 'C3H6O',
    'O=Cc1ccccc1': 'C7H6O',
    'CC(C)=O': 'C3H6O',
    'CC(=O)Cl': 'C2H3ClO',
    'O=C(Cl)c1ccccc1': 'C7H5ClO',
    'CCCCBr': 'C4H9Br',
    'BrCc1ccccc1': 'C7H7Br',
    'Brc1ccccc1': 'C6H5Br',
    'COc1ccc(Br)cc1': 'C7H7BrO',
    'OB(O)c1ccccc1': 'C6H7BO2',
    'Cc1ccc(B(O)O)cc1': 'C7H9BO2',
    'CC(=O)CC(C)=O': 'C5H8O2',
    'COC(=O)CC(=O)OC': 'C5H8O4',
}

_RUST_MASK_NAMES: dict[str, str] = {
    'heat': 'COMPAT_HEAT',
    'acid': 'COMPAT_ACID',
    'base': 'COMPAT_BASE',
    'palladium': 'COMPAT_PALLADIUM',
}


def _load_real_rust_masks() -> dict[str, list[int]]:
    text = REAL_RUST_ATLAS.read_text(encoding='utf-8')
    masks: dict[str, list[int]] = {}
    for cond, const_name in _RUST_MASK_NAMES.items():
        match = re.search(
            rf'const\s+{const_name}:\s*\[u32;[^\]]+\]\s*=\s*\[([^\]]+)\]',
            text,
        )
        assert match is not None
        masks[cond] = [
            int(token.replace('_', ''), 16)
            for token in re.findall(r'0x[0-9a-fA-F_]+', match.group(1))
        ]
    return masks


def _fake_rdkit_modules() -> dict[str, types.ModuleType]:
    counts = {
        'diels_alder': 32,
        'fischer_esterification': 18,
        'imine_condensation': 36,
        'amide_coupling': 16,
        'williamson_sn2': 12,
        'aldol_condensation': 32,
        'michael_addition': 12,
        'suzuki_miyaura': 8,
    }

    def _verify_matrix() -> dict[str, object]:
        return {
            'explicit_counts': dict(counts),
            'auto_counts': dict(counts),
            'non_reactive_explicit': 3930,
            'non_reactive_auto': 858,
            'max_png_bytes': 8743,
        }

    def _mol_from_smiles(smiles: str) -> str:
        return smiles

    def _mol_to_smiles(mol: str, **_kwargs: bool) -> str:
        return _CANONICAL_SMILES.get(mol, mol)

    def _calc_mol_formula(mol: str) -> str:
        return _FORMULAS_BY_CANONICAL[_CANONICAL_SMILES.get(mol, mol)]

    verify_matrix_mod = types.ModuleType('verify_matrix')
    verify_matrix_mod.__dict__['verify_matrix'] = _verify_matrix

    rdkit_mod = types.ModuleType('rdkit')
    chem_mod = types.ModuleType('rdkit.Chem')
    desc_mod = types.ModuleType('rdkit.Chem.rdMolDescriptors')
    chem_mod.__dict__['MolFromSmiles'] = _mol_from_smiles
    chem_mod.__dict__['MolToSmiles'] = _mol_to_smiles
    desc_mod.__dict__['CalcMolFormula'] = _calc_mol_formula
    chem_mod.__dict__['rdMolDescriptors'] = desc_mod
    rdkit_mod.__dict__['Chem'] = chem_mod

    masks = _load_real_rust_masks()

    class _ReactedOutcome:
        pass

    class _PoolTarget:
        def __init__(
            self,
            base: object,
            overlay: object,
            *,
            include_diagram: bool = False,
        ) -> None:
            self.base = base
            self.overlay = overlay
            self.include_diagram = include_diagram

    class _ChemistryEngine:
        def react(
            self,
            a: int,
            b: int,
            cond: str,
            _target: _PoolTarget,
        ) -> _ReactedOutcome | None:
            return _ReactedOutcome() if (masks[cond][a] >> b) & 1 else None

    engine_mod = types.ModuleType('engine')
    engine_mod.__dict__['ReactedOutcome'] = _ReactedOutcome
    engine_mod.__dict__['PoolTarget'] = _PoolTarget
    engine_mod.__dict__['ChemistryEngine'] = _ChemistryEngine

    return {
        'verify_matrix': verify_matrix_mod,
        'rdkit': rdkit_mod,
        'rdkit.Chem': chem_mod,
        'rdkit.Chem.rdMolDescriptors': desc_mod,
        'engine': engine_mod,
    }


def _seed_chem_tree(root: Path, tex_content: str, rust_content: str | None = None) -> None:
    tex_path = root / 'chemistry' / 'docs' / 'botge-chemistry.tex'
    tex_path.parent.mkdir(parents=True, exist_ok=True)
    tex_path.write_text(tex_content, encoding='utf-8')
    audit_path = root / 'chemistry' / 'proofs' / 'lean' / 'BotgeChemLean' / 'AuditAxioms.lean'
    audit_path.parent.mkdir(parents=True, exist_ok=True)
    real_audit = REPO / 'chemistry' / 'proofs' / 'lean' / 'BotgeChemLean' / 'AuditAxioms.lean'
    audit_path.write_text(real_audit.read_text(encoding='utf-8'), encoding='utf-8')
    spec_path = root / 'chemistry' / 'proofs' / 'spec.json'
    spec_path.parent.mkdir(parents=True, exist_ok=True)
    real_spec = REPO / 'chemistry' / 'proofs' / 'spec.json'
    spec_path.write_text(real_spec.read_text(encoding='utf-8'), encoding='utf-8')
    if rust_content is not None:
        rust_path = root / 'crates' / 'botge-chemistry' / 'src' / 'atlas.rs'
        rust_path.parent.mkdir(parents=True, exist_ok=True)
        rust_path.write_text(rust_content, encoding='utf-8')


def test_verify_tex_constants_passes_repo_spec() -> None:
    """Committed `botge-chemistry.tex` passes scope, Lean label, and matrix checks."""
    with patch.dict(sys.modules, _fake_rdkit_modules()):
        chem_tex.verify_chemistry_tex(REPO)


def test_verify_tex_constants_rejects_broken_inputs(tmp_path: Path) -> None:
    """Forbidden tokens, missing labels, and mismatched counts exit cleanly."""
    with pytest.raises(SystemExit):
        chem_tex.require(condition=False, message='bad')
    with pytest.raises(SystemExit, match='Missing tab:reactions'):
        chem_tex.parse_table_rows('no table here')
    with pytest.raises(SystemExit, match='Missing tab:substrates'):
        chem_tex.check_substrate_table('no substrate table', root=REPO)

    tex = (REPO / 'chemistry' / 'docs' / 'botge-chemistry.tex').read_text(encoding='utf-8')
    cases = (
        ('RDKit leaked here.\n', 'Forbidden implementation token'),
        (tex + '\n\\label{thm:unmapped}\n', 'Unmapped .tex labels'),
        (
            re.sub(r'\\label\{(?:thm|prop|lem|cor|rem|def):', r'\\label{eq:', tex),
            'Expected environment labels',
        ),
        (tex.replace('Total reactive & & 166', 'Total reactive & & 999'), 'Total reactive row'),
        (tex.replace('valid PNG of at most', 'valid PNG of'), 'Printed max PNG byte bound'),
        (tex.replace('10{,}000', '1{,}000'), 'exceeds printed bound'),
        (tex.replace(r'\smiles{C=CC(=C)C}', r'\smiles{CC(=C)C=C}'), 'does not match canonical'),
        (tex.replace('Diels--Alder', 'DielsXAlder'), 'Missing or duplicate Table 1 row'),
    )
    with patch.dict(sys.modules, _fake_rdkit_modules()):
        for bad_content, expected_msg in cases:
            _seed_chem_tree(tmp_path, bad_content)
            with pytest.raises(SystemExit, match=expected_msg):
                chem_tex.verify_chemistry_tex(tmp_path)

        _seed_chem_tree(tmp_path, tex)
        audit_path = (
            tmp_path / 'chemistry' / 'proofs' / 'lean' / 'BotgeChemLean' / 'AuditAxioms.lean'
        )
        audit_path.write_text(
            audit_path.read_text(encoding='utf-8') + '\n("lem:extra", [`x])\n',
            encoding='utf-8',
        )
        with pytest.raises(SystemExit, match=r'AuditAxioms\.lean labels missing'):
            chem_tex.verify_chemistry_tex(tmp_path)

        _seed_chem_tree(tmp_path, tex)
        audit_text = audit_path.read_text(encoding='utf-8')
        atlas_mod = chem_tex.importlib.import_module('atlas')
        fake_summary = _fake_rdkit_modules()['verify_matrix'].verify_matrix()
        spec_path = tmp_path / 'chemistry' / 'proofs' / 'spec.json'
        real_spec = spec_path.read_text(encoding='utf-8')
        spec_path.write_text(
            real_spec.replace('"max_base_pool": 1024', '"max_base_pool": 512'),
            encoding='utf-8',
        )
        with pytest.raises(SystemExit, match=r'spec\.json budget mismatch'):
            chem_tex.check_spec_json(
                root=tmp_path,
                audit_text=audit_text,
                summary=fake_summary,
                atlas_mod=atlas_mod,
            )
        spec_path.write_text(
            real_spec.replace('"suzuki_miyaura": {', '"suzuki_x": {'),
            encoding='utf-8',
        )
        with pytest.raises(SystemExit, match=r'spec\.json byproducts mismatch'):
            chem_tex.check_spec_json(
                root=tmp_path,
                audit_text=audit_text,
                summary=fake_summary,
                atlas_mod=atlas_mod,
            )


def test_rust_atlas_sync_missing_and_mismatched(tmp_path: Path) -> None:
    """Rust/Python atlas cross-check rejects missing file and catches drift."""
    with patch.dict(sys.modules, _fake_rdkit_modules()):
        with pytest.raises(SystemExit, match='Missing Rust chemistry atlas'):
            chem_tex.check_rust_python_atlas_sync(root=tmp_path)

        rust_path = tmp_path / 'crates' / 'botge-chemistry' / 'src' / 'atlas.rs'
        rust_path.parent.mkdir(parents=True)
        rust_path.write_text(
            'SubstrateInfo { name: "wrong", group: "wrong" }',
            encoding='utf-8',
        )
        with pytest.raises(SystemExit, match='Rust/Python atlas mismatch'):
            chem_tex.check_rust_python_atlas_sync(root=tmp_path)

        real_rust = REAL_RUST_ATLAS.read_text(encoding='utf-8')
        rust_path.write_text(real_rust.replace('0x0000_00f0', '0x0000_0000', 1), encoding='utf-8')
        with pytest.raises(SystemExit, match='compatibility mask mismatch'):
            chem_tex.check_rust_python_atlas_sync(root=tmp_path)

        rust_path.write_text(
            real_rust.replace('const COMPAT_HEAT:', 'const OTHER_HEAT:', 1), encoding='utf-8'
        )
        with pytest.raises(SystemExit, match='Missing Rust compatibility mask'):
            chem_tex.check_rust_python_atlas_sync(root=tmp_path)


def test_scan_lean_comments_and_hygiene_violations(tmp_path: Path) -> None:
    """Comment blanker preserves strings/newlines and scanner reports all violations."""
    raw = 'def x := "-- sorry" /- nested /- sorry -/ -/\n-- sorry\naxiom bad : Prop\n'
    blanked = common.blank_lean_comments(raw)
    assert '"-- sorry"' in blanked
    assert 'axiom bad' in blanked
    assert raw.count('\n') == blanked.count('\n')

    clean = tmp_path / 'Clean.lean'
    clean.write_text('def ok : Nat := 1\n', encoding='utf-8')
    assert common.scan_lean([clean], root=tmp_path) == []

    dirty = tmp_path / 'Dirty.lean'
    dirty.write_bytes(b'def a := 1  \r\n\tsorry\n' + b'x' * 101 + b'\n')
    joined = '\n'.join(common.scan_lean([dirty], root=tmp_path))
    assert 'CRLF line endings' in joined
    assert 'trailing whitespace' in joined
    assert 'tab character' in joined
    assert 'line longer than' in joined
    assert '`sorry`' in joined


def test_chemistry_leanchecker_modules_and_export_spec(tmp_path: Path) -> None:
    """`leanchecker_modules` excludes CLI modules and `verify_export_spec` catches drift."""
    modules = chem_check.leanchecker_modules(REPO)
    assert modules == (
        'BotgeChemLean.Budget',
        'BotgeChemLean.Commutativity',
        'BotgeChemLean.HuckelTheory',
        'BotgeChemLean.MolecularGraph',
        'BotgeChemLean.Paper',
        'BotgeChemLean.Projection',
        'BotgeChemLean.ProjectionTheory',
        'BotgeChemLean.QuantumChemistry',
        'BotgeChemLean.ReactionNetwork',
        'BotgeChemLean.Stoichiometry',
    )

    with pytest.raises(SystemExit, match='Missing Lean specification manifest'):
        chem_check.verify_export_spec(tmp_path, lake='lake')

    spec_dir = tmp_path / 'chemistry' / 'proofs'
    (spec_dir / 'lean').mkdir(parents=True)
    spec_path = spec_dir / 'spec.json'
    spec_path.write_text('{"ok": true}\n', encoding='utf-8')
    ok_spec_proc = subprocess.CompletedProcess[str](['lake'], 0, stdout='{"ok": true}\n', stderr='')
    with (
        patch.object(vertical, 'run_proof_cmd') as spec_run,
        patch.object(vertical.subprocess, 'run', return_value=ok_spec_proc),
    ):
        chem_check.verify_export_spec(tmp_path, lake='lake')
    spec_run.assert_called_once_with(
        ('lake', 'build', 'BotgeChemLean.ExportSpec'),
        spec_dir / 'lean',
    )

    drift_proc = subprocess.CompletedProcess[str](['lake'], 0, stdout='{"ok": false}\n', stderr='')
    with (
        patch.object(vertical, 'run_proof_cmd'),
        patch.object(vertical.subprocess, 'run', return_value=drift_proc),
        pytest.raises(SystemExit, match='out of sync'),
    ):
        chem_check.verify_export_spec(tmp_path, lake='lake')


def test_check_chemistry_stages_and_scan_lean_cli() -> None:
    """Stage runners, tool lookup, and `scan-lean` / `--only` work cleanly."""
    ok = subprocess.CompletedProcess[str](['cmd'], 0)
    fail_proc = subprocess.CompletedProcess[str](['cmd'], 2)
    tex_mock = MagicMock()
    with (
        patch.object(vertical, 'require_tool', return_value='/usr/bin/fake'),
        patch.object(common.subprocess, 'run', return_value=ok) as run_mock,
        patch.object(chem_check, 'SPEC', replace(chem_check.SPEC, tex_verifier=tex_mock)),
        patch.object(vertical, 'verify_export_spec') as export_mock,
        patch.object(vertical, 'run_paranoid_checkers') as paranoid_mock,
        patch.object(common, 'require_tool', return_value='lake'),
    ):
        chem_check.check_lean(REPO)
        chem_check.check_lean(REPO, paranoid=True, include_nanoda=False)
        chem_check.check_symbolic(REPO)
        chem_check.check_certificate(REPO)
        chem_check.check_rust(REPO)
        chem_check.chemistry_command(only=('symbolic',))
        chem_check.chemistry_command(only=('tex',))
        chem_check.chemistry_command(only=('lean',), paranoid=True, skip_nanoda=True)
    export_mock.assert_called()
    assert paranoid_mock.call_count == 2

    with (
        patch.object(vertical.common, 'scan_lean', return_value=['bad.lean:1: `sorry`']),
        pytest.raises(SystemExit, match='`sorry`'),
    ):
        chem_check.check_lean(REPO)
    paranoid_mock.assert_called_with(
        'lake',
        'BotgeChemLean',
        REPO / 'chemistry' / 'proofs' / 'lean',
        config=common.ParanoidConfig(
            include_nanoda=False,
            owned_path=ANY,
            required_theorems=common.spec_required_theorems(
                REPO / 'chemistry' / 'proofs' / 'spec.json'
            ),
        ),
    )
    cmds = [list(call.args[0]) for call in run_mock.call_args_list]
    assert ['lake', 'build'] in cmds
    assert ['lake', 'exe', 'audit_axioms'] in cmds
    assert any(cmd[:4] == ['lake', 'exe', 'audit_axioms', '--write-owned'] for cmd in cmds)
    assert any(str(cmd[-1]).endswith('verify_chem_symbolic.py') for cmd in cmds)
    assert any(str(cmd[-1]).endswith('verify_matrix.py') for cmd in cmds)
    assert ['/usr/bin/fake', 'fmt', '--check', '-p', 'botge-chemistry'] in cmds
    assert [
        '/usr/bin/fake',
        'clippy',
        '--locked',
        '-p',
        'botge-chemistry',
        '--all-targets',
        '--',
        '-D',
        'warnings',
    ] in cmds
    assert ['/usr/bin/fake', 'test', '--locked', '-p', 'botge-chemistry', '--release'] in cmds
    tex_mock.assert_called_once_with(REPO)

    with (
        patch.object(common.subprocess, 'run', return_value=fail_proc),
        pytest.raises(SystemExit, match='failed with status 2'),
    ):
        common.run_proof_cmd(['fake'], REPO)


def test_scan_lean_command_hygiene_and_root_bounds(tmp_path: Path) -> None:
    """`scan-lean` rejects forbidden constructs inside strict roots and outside-repo paths."""
    lean_file = tmp_path / 'Good.lean'
    lean_file.write_text('def ok : Nat := 0\n', encoding='utf-8')
    with patch.object(common, 'repo_root', return_value=tmp_path):
        common.scan_lean_command(lean_file)

    bad_file = tmp_path / 'Bad.lean'
    bad_file.write_text('theorem x : False := by admit\n', encoding='utf-8')
    with (
        patch.object(common, 'repo_root', return_value=tmp_path),
        pytest.raises(SystemExit, match='`admit`'),
    ):
        common.scan_lean_command(bad_file)

    strict_bad = tmp_path / 'proofs' / 'lean' / 'Strict.lean'
    strict_bad.parent.mkdir(parents=True)
    strict_bad.write_text('opaque hidden : Nat\n', encoding='utf-8')
    with (
        patch.object(common, 'repo_root', return_value=tmp_path),
        pytest.raises(SystemExit, match='opaque'),
    ):
        common.scan_lean_command(strict_bad)

    chem_strict = tmp_path / 'chemistry' / 'proofs' / 'lean' / 'Strict.lean'
    chem_strict.parent.mkdir(parents=True)
    chem_strict.write_text('opaque hidden : Nat\n', encoding='utf-8')
    with (
        patch.object(common, 'repo_root', return_value=tmp_path),
        pytest.raises(SystemExit, match='opaque'),
    ):
        common.scan_lean_command(chem_strict)

    with (
        patch.object(common, 'repo_root', return_value=tmp_path),
        pytest.raises(SystemExit, match='outside repository root'),
    ):
        common.scan_lean([tmp_path.parent / 'Outside.lean'], root=tmp_path)

    with pytest.raises(SystemExit, match='at least one Lean file'):
        common.scan_lean_command()
