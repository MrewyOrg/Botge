"""Exhaustive 5,120-triple RDKit matrix certificate for chemistry/docs/botge-chemistry.tex."""

import base64
import json
import sys
from collections import Counter
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
CHEMISTRY_DIR = REPO_ROOT / 'chemistry'
if str(CHEMISTRY_DIR) not in sys.path:
    sys.path.insert(0, str(CHEMISTRY_DIR))

from atlas import ATLAS_SIZE, CONDITIONS, REACTIONS, SUBSTRATES  # noqa: E402
from depict import MAX_DIAGRAM_BYTES, PNG_MAGIC  # noqa: E402
from engine import (  # noqa: E402
    ChemistryEngine,
    NoReactionOutcome,
    PoolTarget,
    ReactedOutcome,
    heavy_atom_counts,
    molecular_topology,
)
from rdkit import Chem  # noqa: E402

EXPECTED_EXPLICIT_COUNTS: dict[str, int] = {
    'diels_alder': 32,
    'fischer_esterification': 18,
    'imine_condensation': 36,
    'amide_coupling': 16,
    'williamson_sn2': 12,
    'aldol_condensation': 32,
    'michael_addition': 12,
    'suzuki_miyaura': 8,
}
EXPECTED_TOTAL_REACTED = 332
EXPECTED_TOTAL_NON_REACTIVE = 4788
EXPECTED_TOPOLOGY_DELTAS: dict[str, tuple[int, int, int]] = {
    'diels_alder': (1, -2, -1),
    'fischer_esterification': (0, 0, 0),
    'imine_condensation': (0, 0, 0),
    'amide_coupling': (0, 0, 0),
    'williamson_sn2': (0, 0, 0),
    'aldol_condensation': (0, 0, 0),
    'michael_addition': (0, -1, -1),
    'suzuki_miyaura': (0, 0, 0),
}
FULL_BYPRODUCTS: dict[str, Counter[str]] = {
    'diels_alder': Counter(),
    'fischer_esterification': Counter({'H': 2, 'O': 1}),
    'imine_condensation': Counter({'H': 2, 'O': 1}),
    'amide_coupling': Counter({'H': 1, 'Cl': 1}),
    'williamson_sn2': Counter({'H': 1, 'Br': 1}),
    'aldol_condensation': Counter({'H': 2, 'O': 1}),
    'michael_addition': Counter(),
    'suzuki_miyaura': Counter({'H': 2, 'O': 2, 'B': 1, 'Br': 1}),
}


def _full_atom_counts(mol: Chem.Mol) -> Counter[str]:
    """Count all atoms including explicit hydrogens."""
    with_h = Chem.AddHs(mol)  # pyright: ignore[reportUnknownMemberType]
    return Counter(atom.GetSymbol() for atom in with_h.GetAtoms())


def _verify_topology_and_balance(
    engine: ChemistryEngine,
    pair: tuple[int, int, str],
    fwd: ReactedOutcome,
    prod_mol: Chem.Mol,
) -> None:
    """Validate 7-element conservation (with H), Nitrogen Rule, and `(dR, dPi, dIHD)` deltas."""
    i, j, _condition = pair
    full_a = _full_atom_counts(engine.substrate_mol(i))
    full_b = _full_atom_counts(engine.substrate_mol(j))
    full_p = _full_atom_counts(prod_mol)
    if full_a + full_b != full_p + FULL_BYPRODUCTS[fwd.reaction_id]:
        msg = f'7-element conservation mismatch on {pair}'
        raise SystemExit(msg)
    odd_valence = full_p['H'] + full_p['N'] + full_p['B'] + full_p['Cl'] + full_p['Br']
    if odd_valence % 2 != 0:
        msg = f'Nitrogen rule violated on {pair}'
        raise SystemExit(msg)
    ihd_a, _b_a, _p_a = molecular_topology(engine.substrate_mol(i))
    ihd_b, _b_b, _p_b = molecular_topology(engine.substrate_mol(j))
    ihd_p, beta1_p, pi_p = molecular_topology(prod_mol)
    if ihd_p != beta1_p + pi_p or ihd_p != fwd.product_ihd:
        msg = f'IHD mismatch on {pair}'
        raise SystemExit(msg)
    delta_tuple = (fwd.delta_rings, fwd.delta_pi, ihd_p - ihd_a - ihd_b)
    if delta_tuple != EXPECTED_TOPOLOGY_DELTAS[fwd.reaction_id]:
        msg = f'Topology delta mismatch on {pair}: {delta_tuple}'
        raise SystemExit(msg)


def _verify_reacted_triple(
    engine: ChemistryEngine,
    byproduct_map: dict[str, Counter[str]],
    pair: tuple[int, int, str],
    fwd: ReactedOutcome,
    rev: ReactedOutcome | NoReactionOutcome,
) -> int:
    """Validate commutativity, avoidance, PNG bounds, and atom balance for one triple."""
    i, j, _condition = pair
    if not isinstance(rev, ReactedOutcome):
        msg = f'Commutativity failure on {pair}'
        raise SystemExit(msg)
    if (
        fwd.reaction_id != rev.reaction_id
        or fwd.product_smiles != rev.product_smiles
        or fwd.inchi_key != rev.inchi_key
        or fwd.base_index != rev.base_index
        or fwd.overlay_index != rev.overlay_index
    ):
        msg = f'Order variance on {pair}'
        raise SystemExit(msg)
    if fwd.base_index in {0, 1}:
        msg = f'Avoidance failure on {pair}'
        raise SystemExit(msg)
    if fwd.diagram_png_b64 is None:
        msg = f'Missing PNG diagram on {pair}'
        raise SystemExit(msg)
    png = base64.b64decode(fwd.diagram_png_b64, validate=True)
    if not png.startswith(PNG_MAGIC) or not (1 <= len(png) <= MAX_DIAGRAM_BYTES):
        msg = f'Invalid PNG bytes on {pair}: {len(png)}'
        raise SystemExit(msg)

    prod_mol = Chem.MolFromSmiles(fwd.product_smiles)  # pyright: ignore[reportUnknownMemberType]
    if prod_mol is None:  # pyright: ignore[reportUnnecessaryComparison]
        msg = f'Product failed re-parse: {fwd.product_smiles}'
        raise SystemExit(msg)
    expected_atoms = (
        heavy_atom_counts(engine.substrate_mol(i))
        + heavy_atom_counts(engine.substrate_mol(j))
        - byproduct_map[fwd.reaction_id]
    )
    if heavy_atom_counts(prod_mol) != expected_atoms:
        msg = f'Stoichiometry mismatch on {pair}'
        raise SystemExit(msg)
    _verify_topology_and_balance(engine, pair, fwd, prod_mol)
    return len(png)


def verify_matrix() -> dict[str, object]:
    """Run all 5,120 triples and verify stoichiometry, commutativity, and PNG bounds."""
    engine = ChemistryEngine()
    target = PoolTarget(base_pool_size=64, overlay_pool_size=16, exclude_base_indices=(0, 1))
    explicit_counts: Counter[str] = Counter()
    auto_counts: Counter[str] = Counter()
    non_reactive_explicit = 0
    non_reactive_auto = 0
    max_png_bytes = 0
    byproduct_map = {r.id: Counter(r.byproduct_atoms) for r in REACTIONS}

    for condition in ('auto', *CONDITIONS):
        for i in range(ATLAS_SIZE):
            for j in range(i, ATLAS_SIZE):
                weight = 1 if i == j else 2
                fwd = engine.react(i, j, condition, target)
                rev = fwd if i == j else engine.react(j, i, condition, target)
                if isinstance(fwd, ReactedOutcome):
                    png_len = _verify_reacted_triple(
                        engine,
                        byproduct_map,
                        (i, j, condition),
                        fwd,
                        rev,
                    )
                    max_png_bytes = max(max_png_bytes, png_len)
                    target_counter = auto_counts if condition == 'auto' else explicit_counts
                    target_counter[fwd.reaction_id] += weight
                else:
                    if not isinstance(rev, NoReactionOutcome):
                        msg = f'Commutativity failure on non-reactive {(i, j, condition)}'
                        raise SystemExit(msg)
                    if condition == 'auto':
                        non_reactive_auto += weight
                    else:
                        non_reactive_explicit += weight

    if dict(explicit_counts) != EXPECTED_EXPLICIT_COUNTS:
        msg = f'Explicit counts mismatch: {dict(explicit_counts)}'
        raise SystemExit(msg)
    if dict(auto_counts) != EXPECTED_EXPLICIT_COUNTS:
        msg = f'Auto counts mismatch: {dict(auto_counts)}'
        raise SystemExit(msg)
    total_reacted = sum(explicit_counts.values()) + sum(auto_counts.values())
    total_non_reactive = non_reactive_explicit + non_reactive_auto
    if total_reacted != EXPECTED_TOTAL_REACTED or total_non_reactive != EXPECTED_TOTAL_NON_REACTIVE:
        msg = f'Totals mismatch: reacted={total_reacted}, non_reactive={total_non_reactive}'
        raise SystemExit(msg)

    return {
        'atlas_size': len(SUBSTRATES),
        'triples_checked': ATLAS_SIZE * ATLAS_SIZE * (1 + len(CONDITIONS)),
        'total_reacted': total_reacted,
        'total_non_reactive': total_non_reactive,
        'explicit_counts': dict(explicit_counts),
        'auto_counts': dict(auto_counts),
        'non_reactive_explicit': non_reactive_explicit,
        'non_reactive_auto': non_reactive_auto,
        'max_png_bytes': max_png_bytes,
    }


if __name__ == '__main__':
    summary = verify_matrix()
    print(json.dumps(summary, sort_keys=True))
