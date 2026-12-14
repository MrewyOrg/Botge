"""Check chemistry/docs/botge-chemistry.tex scope, Table 1 constants, and Lean traceability."""

import importlib
import json
import re
import sys
import types
from pathlib import Path
from typing import Any, cast

from botge_dev.core.paths import repo_root
from botge_dev.proofs.common import verify_lean_map

CHEM_IDENT = re.compile(r'BotgeChemLean\.[A-Za-z0-9_]+')
ENVIRONMENT_LABEL = re.compile(r'\\label\{((?:thm|prop|lem|cor|rem|def):[A-Za-z0-9-]+)\}')
AUDIT_LABEL = re.compile(r'\("((?:thm|prop|lem|cor|rem|def):[A-Za-z0-9-]+)",\s*\[')
FORBIDDEN_TOKENS = (
    'BotgeMuted',
    'enumitem',
    'RDKit',
    'FastAPI',
    'Discord',
    'Rust',
    'Python',
    'HTTP',
    'emote',
    'sidecar',
    '7TV',
    'semaphore',
    'timeout',
)
TABLE_ROW = re.compile(
    r'^(?P<label>[^&\n]+?)\s*&\s*(?P<cond>[^&\n]*?)\s*&\s*(?P<explicit>[\d{,}]+)\s*&\s*(?P<auto>[\d{,}]+)\s*\\\\'
)
SUBSTRATE_ROW = re.compile(
    r'^(?P<index>\d+)\s*&\s*(?P<name>[^&\n]+?)\s*&\s*(?P<group>[^&\n]+?)\s*&\s*'
    r'\\chem\{(?P<formula>[^}]+)\}\s*&\s*\\smiles\{(?P<smiles>[^}]+)\}\s*\\\\$'
)
MAX_PNG_BOUND = re.compile(r'valid PNG of at most \\\(\s*([0-9{,}]+)\s*\\\)\s*bytes')
MAX_PNG_LIMIT = 131_072
TEX_TABLE_MAPPING = (
    ('Diels--Alder', 'diels_alder'),
    ('Fischer esterification', 'fischer_esterification'),
    ('Imine condensation', 'imine_condensation'),
    ('Acylation / amide coupling', 'amide_coupling'),
    ('Williamson', 'williamson_sn2'),
    ('Aldol condensation', 'aldol_condensation'),
    ('Michael conjugate addition', 'michael_addition'),
    ('Suzuki--Miyaura cross-coupling', 'suzuki_miyaura'),
)


def require(condition: object, message: str) -> None:
    """Exit with `message` unless `condition` holds."""
    if not bool(condition):
        raise SystemExit(message)


def parse_table_rows(tex: str) -> dict[str, tuple[int, int]]:
    """Extract `(explicit_pairs, auto_pairs)` rows from Table 1 of the specification."""
    start = tex.find(r'\label{tab:reactions}')
    end = tex.find(r'\end{tabular}', start)
    require(start >= 0 and end > start, 'Missing tab:reactions tabular body')
    body = tex[start:end]
    rows: dict[str, tuple[int, int]] = {}
    for raw_line in body.splitlines():
        match = TABLE_ROW.match(raw_line.strip())
        if match:
            rows[match.group('label').strip()] = (
                int(match.group('explicit').replace('{,}', '')),
                int(match.group('auto').replace('{,}', '')),
            )
    return rows


def _parse_rust_mask_table(rust_text: str, const_name: str) -> list[int]:
    """Parse a `const COMPAT_*: [u32; ATLAS_SIZE as usize] = [...];` array from Rust."""
    match = re.search(rf'const {const_name}:\s*\[u32;[^\]]+\]\s*=\s*\[([^\]]+)\];', rust_text)
    body = match.group(1) if match is not None else ''
    require(bool(body), f'Missing Rust compatibility mask table {const_name}')
    return [int(tok, 16) for tok in re.findall(r'0x[0-9a-fA-F_]+', body)]


def check_substrate_table(tex: str, *, root: Path) -> None:
    """Verify every substrate index, class, Hill formula, and canonical SMILES in Table 1."""
    start = tex.find(r'\label{tab:substrates}')
    end = tex.find(r'\end{tabular}', start)
    require(start >= 0 and end > start, 'Missing tab:substrates tabular body')
    if str(root / 'chemistry') not in sys.path:
        sys.path.insert(0, str(root / 'chemistry'))
    atlas_mod: Any = importlib.import_module('atlas')
    chem_mod: Any = importlib.import_module('rdkit.Chem')
    mol_desc: Any = importlib.import_module('rdkit.Chem.rdMolDescriptors')

    parsed: list[tuple[int, str, str, str, str]] = []
    for raw_line in tex[start:end].splitlines():
        match = SUBSTRATE_ROW.match(raw_line.strip())
        if match:
            formula = match.group('formula').replace('_', '').replace('{', '').replace('}', '')
            smiles = match.group('smiles').replace(r'\#', '#')
            parsed.append(
                (
                    int(match.group('index')),
                    match.group('name').strip(),
                    match.group('group').strip(),
                    formula,
                    smiles,
                )
            )

    expected: list[tuple[int, str, str, str, str]] = []
    for entry in cast('tuple[Any, ...]', atlas_mod.SUBSTRATES):
        mol = chem_mod.MolFromSmiles(entry.smiles)
        canon_smiles = str(chem_mod.MolToSmiles(mol, isomericSmiles=True, canonical=True))
        hill_formula = str(mol_desc.CalcMolFormula(mol))
        expected.append(
            (int(entry.index), str(entry.name), str(entry.group), hill_formula, canon_smiles)
        )
    require(
        parsed == expected,
        'Table 1 (tab:substrates) does not match canonical RDKit substrates',
    )


def check_rust_python_atlas_sync(*, root: Path) -> None:
    """Verify Rust `atlas.rs` and Python `atlas.py` substrates and compatibility masks match."""
    rust_atlas_path = root / 'crates' / 'botge-chemistry' / 'src' / 'atlas.rs'
    require(rust_atlas_path.is_file(), f'Missing Rust chemistry atlas: {rust_atlas_path}')
    if str(root / 'chemistry') not in sys.path:
        sys.path.insert(0, str(root / 'chemistry'))
    atlas_mod: Any = importlib.import_module('atlas')
    engine_mod: Any = importlib.import_module('engine')
    substrates = cast('tuple[Any, ...]', atlas_mod.SUBSTRATES)

    rust_text = rust_atlas_path.read_text(encoding='utf-8')
    pattern = r'SubstrateInfo\s*\{\s*name:\s*"([^"]+)",\s*group:\s*"([^"]+)",?\s*\}'
    rust_pairs = re.findall(pattern, rust_text)
    py_pairs = [(str(entry.name), str(entry.group)) for entry in substrates]
    require(
        rust_pairs == py_pairs,
        f'Rust/Python atlas mismatch: {len(rust_pairs)} vs {len(py_pairs)}',
    )

    eng = engine_mod.ChemistryEngine()
    target = engine_mod.PoolTarget(4, 4, include_diagram=False)
    for cond, const_name in (
        ('heat', 'COMPAT_HEAT'),
        ('acid', 'COMPAT_ACID'),
        ('base', 'COMPAT_BASE'),
        ('palladium', 'COMPAT_PALLADIUM'),
    ):
        expected = [0] * int(atlas_mod.ATLAS_SIZE)
        for a in range(int(atlas_mod.ATLAS_SIZE)):
            for b in range(int(atlas_mod.ATLAS_SIZE)):
                if isinstance(eng.react(a, b, cond, target), engine_mod.ReactedOutcome):
                    expected[a] |= 1 << b
        actual = _parse_rust_mask_table(rust_text, const_name)
        require(actual == expected, f'Rust/Python {const_name} compatibility mask mismatch')


def check_spec_json(
    *,
    root: Path,
    audit_text: str,
    summary: dict[str, object],
    atlas_mod: types.ModuleType,
) -> None:
    """Verify `chemistry/proofs/spec.json` agrees with Lean labels, atlas, and matrix counts."""
    spec_path = root / 'chemistry' / 'proofs' / 'spec.json'
    require(spec_path.is_file(), f'Missing Lean specification manifest: {spec_path}')
    spec = cast('dict[str, Any]', json.loads(spec_path.read_text(encoding='utf-8')))

    atlas_size = int(cast('int', atlas_mod.ATLAS_SIZE))
    reactions = cast('tuple[Any, ...]', atlas_mod.REACTIONS)
    condition_count = len(cast('frozenset[str]', atlas_mod.VALID_CONDITIONS))
    expected_budget = {
        'min_pool': 2,
        'max_base_pool': 1024,
        'max_overlay_pool': 128,
        'atlas_size': atlas_size,
        'reaction_count': len(reactions),
        'condition_count': condition_count,
        'max_avoid_shifts': 2,
        'avoid_min_base_pool': 3,
    }
    require(
        spec.get('budget') == expected_budget,
        f'spec.json budget mismatch: {spec.get("budget")}',
    )

    explicit_counts = cast('dict[str, int]', summary['explicit_counts'])
    auto_counts = cast('dict[str, int]', summary['auto_counts'])
    non_reactive_explicit = int(cast('int', summary['non_reactive_explicit']))
    non_reactive_auto = int(cast('int', summary['non_reactive_auto']))
    exp_react = sum(explicit_counts.values())
    auto_react = sum(auto_counts.values())
    expected_cert = {
        'explicit_reactive': exp_react,
        'auto_reactive': auto_react,
        'total_reactive': exp_react + auto_react,
        'non_reactive_explicit': non_reactive_explicit,
        'non_reactive_auto': non_reactive_auto,
        'total_non_reactive': non_reactive_explicit + non_reactive_auto,
        'total_triples': atlas_size * atlas_size * condition_count,
    }
    require(
        spec.get('certificate') == expected_cert,
        f'spec.json certificate mismatch: {spec.get("certificate")}',
    )

    elements = ('C', 'O', 'N', 'Cl', 'Br', 'B')
    expected_byproducts = {
        str(r.id): {
            el: int(cast('dict[str, int]', r.byproduct_atoms).get(el, 0)) for el in elements
        }
        for r in reactions
    }
    require(
        spec.get('byproducts') == expected_byproducts,
        'spec.json byproducts mismatch with chemistry/atlas.py',
    )

    spec_theorems = cast('dict[str, list[str]]', spec.get('theorems', {}))
    audit_labels = set(AUDIT_LABEL.findall(audit_text))
    require(
        set(spec_theorems) == audit_labels,
        f'spec.json labels {sorted(spec_theorems)} differ from AuditAxioms {sorted(audit_labels)}',
    )
    for label, thm_names in spec_theorems.items():
        require(bool(thm_names), f'spec.json label {label} has no theorems')
        for thm_name in thm_names:
            require(
                thm_name in audit_text,
                f'spec.json theorem {thm_name} for {label} missing from AuditAxioms.lean',
            )


def verify_chemistry_tex(root: Path | None = None) -> None:
    """Verify chemistry `.tex` scope, Lean label traceability, Table 1 counts, and atlas sync."""
    resolved = root if root is not None else repo_root()
    tex_path = resolved / 'chemistry' / 'docs' / 'botge-chemistry.tex'
    audit_path = resolved / 'chemistry' / 'proofs' / 'lean' / 'BotgeChemLean' / 'AuditAxioms.lean'
    cert_dir = resolved / 'chemistry' / 'proofs' / 'certificate'

    tex = tex_path.read_text(encoding='utf-8')
    for token in FORBIDDEN_TOKENS:
        require(token not in tex, f'Forbidden implementation token in .tex: {token}')

    tex_labels = set(ENVIRONMENT_LABEL.findall(tex))
    require(bool(tex_labels), 'Expected environment labels in botge-chemistry.tex')
    audit_text = audit_path.read_text(encoding='utf-8')
    audit_labels = set(AUDIT_LABEL.findall(audit_text))
    missing = sorted(tex_labels - audit_labels)
    require(not missing, f'Unmapped .tex labels in AuditAxioms.lean: {missing}')
    unexpected = sorted(audit_labels - tex_labels)
    require(not unexpected, f'AuditAxioms.lean labels missing from .tex: {unexpected}')

    if str(cert_dir) not in sys.path:
        sys.path.insert(0, str(cert_dir))
    matrix_mod: Any = importlib.import_module('verify_matrix')

    summary = cast('dict[str, Any]', matrix_mod.verify_matrix())
    explicit_counts = summary['explicit_counts']
    auto_counts = summary['auto_counts']
    require(
        isinstance(explicit_counts, dict) and isinstance(auto_counts, dict),
        'Invalid certificate',
    )

    rows = parse_table_rows(tex)
    for prefix, reaction_id in TEX_TABLE_MAPPING:
        matched = [counts for label, counts in rows.items() if label.startswith(prefix)]
        require(len(matched) == 1, f'Missing or duplicate Table 1 row for {prefix}')
        require(
            matched[0] == (explicit_counts[reaction_id], auto_counts[reaction_id]),
            f'Table 1 mismatch for {reaction_id}: {matched[0]}',
        )

    require(
        rows.get('Total reactive') == (166, 166),
        f'Total reactive row mismatch: {rows.get("Total reactive")}',
    )
    require(
        rows.get('Total non-reactive')
        == (summary['non_reactive_explicit'], summary['non_reactive_auto']),
        f'Total non-reactive row mismatch: {rows.get("Total non-reactive")}',
    )
    max_png = summary['max_png_bytes']
    png_match = MAX_PNG_BOUND.search(tex)
    if png_match is None:
        require(condition=False, message='Printed max PNG byte bound missing from .tex')
        return
    printed_bound = int(png_match.group(1).replace('{,}', ''))
    require(
        isinstance(max_png, int) and 0 < max_png <= printed_bound < MAX_PNG_LIMIT,
        f'Observed max PNG {max_png} B exceeds printed bound {printed_bound} B',
    )
    check_substrate_table(tex, root=resolved)
    check_rust_python_atlas_sync(root=resolved)
    atlas_mod = importlib.import_module('atlas')
    check_spec_json(
        root=resolved,
        audit_text=audit_text,
        summary=summary,
        atlas_mod=atlas_mod,
    )
    verify_lean_map(tex, audit_text=audit_text, ident_pattern=CHEM_IDENT)
    print(f'Chemistry .tex verification passed ({len(tex_labels)} labels, max PNG {max_png} B).')
