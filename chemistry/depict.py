"""Dark-mode 2D skeletal reaction diagram renderer backed by RDKit Cairo."""

import base64
from dataclasses import dataclass
from typing import Final

from rdkit import Chem
from rdkit.Chem import rdChemReactions, rdDepictor
from rdkit.Chem.Draw import rdMolDraw2D
from rdkit.Geometry import Point2D

DIAGRAM_WIDTH: Final[int] = 320
DIAGRAM_HEIGHT: Final[int] = 120
QUANTUM_DIAGRAM_HEIGHT: Final[int] = 160
MAX_DIAGRAM_BYTES: Final[int] = 131_072
PNG_MAGIC: Final[bytes] = b'\x89PNG\r\n\x1a\n'

# Botge dark theme palette matching botge-quantum.tex / docs/diagrams/mermaid.config.json.
BG_COLOUR: Final[tuple[float, float, float, float]] = (14 / 255, 17 / 255, 23 / 255, 1.0)
TRACK_COLOUR: Final[tuple[float, float, float, float]] = (33 / 255, 40 / 255, 51 / 255, 1.0)
DIVIDER_COLOUR: Final[tuple[float, float, float, float]] = (64 / 255, 74 / 255, 92 / 255, 1.0)
FG_COLOUR: Final[tuple[float, float, float, float]] = (233 / 255, 237 / 255, 244 / 255, 1.0)
ACCENT_BLUE: Final[tuple[float, float, float, float]] = (88 / 255, 166 / 255, 255 / 255, 1.0)
ACCENT_RED: Final[tuple[float, float, float, float]] = (248 / 255, 81 / 255, 73 / 255, 1.0)
ACCENT_GREEN: Final[tuple[float, float, float, float]] = (63 / 255, 185 / 255, 80 / 255, 1.0)
ACCENT_AMBER: Final[tuple[float, float, float, float]] = (210 / 255, 153 / 255, 34 / 255, 1.0)

DARK_PALETTE: Final[dict[int, tuple[float, float, float, float]]] = {
    -1: FG_COLOUR,
    0: FG_COLOUR,
    1: FG_COLOUR,
    5: ACCENT_AMBER,
    6: FG_COLOUR,
    7: ACCENT_BLUE,
    8: ACCENT_RED,
    9: ACCENT_GREEN,
    17: ACCENT_GREEN,
    35: ACCENT_AMBER,
}


@dataclass(frozen=True, slots=True)
class QuantumHuckelSpec:
    """Validated Q# Trotterized Hückel-4 π-electron density overlay for Cairo rendering."""

    circuit_label: str
    trotter_steps: int
    site_densities: tuple[float, float, float, float]
    homo_lumo_gap: float | None = None


def _prepared_copy(mol: Chem.Mol) -> Chem.Mol:
    """Clone an RDKit molecule and compute deterministic 2D coordinates."""
    copy = Chem.Mol(mol)
    rdDepictor.Compute2DCoords(copy)  # pyright: ignore[reportUnknownMemberType]
    return copy


def _build_reaction(
    mol_a: Chem.Mol,
    mol_b: Chem.Mol,
    product: Chem.Mol,
) -> rdChemReactions.ChemicalReaction:
    """Build a 2D reaction object with deterministic coordinates for reactants and product."""
    reaction = rdChemReactions.ChemicalReaction()
    reaction.AddReactantTemplate(_prepared_copy(mol_a))  # pyright: ignore[reportUnknownMemberType]
    reaction.AddReactantTemplate(_prepared_copy(mol_b))  # pyright: ignore[reportUnknownMemberType]
    reaction.AddProductTemplate(_prepared_copy(product))  # pyright: ignore[reportUnknownMemberType]
    return reaction


def _configure_drawer(drawer: rdMolDraw2D.MolDraw2DCairo) -> None:
    """Apply Botge's dark-mode palette and bond styling to a Cairo drawer."""
    options = drawer.drawOptions()
    options.setBackgroundColour(BG_COLOUR)  # pyright: ignore[reportUnknownMemberType]
    options.setSymbolColour(FG_COLOUR)  # pyright: ignore[reportUnknownMemberType]
    options.setLegendColour(FG_COLOUR)  # pyright: ignore[reportUnknownMemberType]
    options.updateAtomPalette(DARK_PALETTE)
    options.bondLineWidth = 1.5


def _validate_png(raw: object) -> bytes:
    """Ensure RDKit returned PNG bytes within the 128 KiB limit."""
    if (
        not isinstance(raw, bytes)
        or not raw.startswith(PNG_MAGIC)
        or not (1 <= len(raw) <= MAX_DIAGRAM_BYTES)
    ):
        msg = 'Rendered diagram failed PNG bounds or signature check'
        raise ValueError(msg)
    return raw


def _set_colour(
    drawer: rdMolDraw2D.MolDraw2DCairo,
    colour: tuple[float, float, float, float],
) -> None:
    drawer.SetColour(colour)  # pyright: ignore[reportUnknownMemberType]


def _draw_rect(
    drawer: rdMolDraw2D.MolDraw2DCairo,
    p0: Point2D,
    p1: Point2D,
) -> None:
    drawer.DrawRect(p0, p1, rawCoords=True)  # pyright: ignore[reportUnknownMemberType]


def _draw_line(
    drawer: rdMolDraw2D.MolDraw2DCairo,
    p0: Point2D,
    p1: Point2D,
) -> None:
    drawer.DrawLine(p0, p1, rawCoords=True)  # pyright: ignore[reportUnknownMemberType]


def _draw_string(
    drawer: rdMolDraw2D.MolDraw2DCairo,
    text: str,
    pos: Point2D,
    align: int,
) -> None:
    drawer.DrawString(text, pos, align, rawCoords=True)  # pyright: ignore[reportUnknownMemberType]


def _draw_huckel_strip(drawer: rdMolDraw2D.MolDraw2DCairo, spec: QuantumHuckelSpec) -> None:
    """Draw the 40 px bottom Hückel-4 π-electron density bar strip using raw pixel coordinates."""
    fill_polys = True
    drawer.SetFillPolys(fill_polys)
    _set_colour(drawer, BG_COLOUR)
    _draw_rect(
        drawer,
        Point2D(0, DIAGRAM_HEIGHT),
        Point2D(DIAGRAM_WIDTH, QUANTUM_DIAGRAM_HEIGHT),
    )

    drawer.SetLineWidth(1.0)
    _set_colour(drawer, DIVIDER_COLOUR)
    _draw_line(
        drawer,
        Point2D(8, DIAGRAM_HEIGHT + 1),
        Point2D(DIAGRAM_WIDTH - 8, DIAGRAM_HEIGHT + 1),
    )

    drawer.SetFontSize(9.0)
    _set_colour(drawer, FG_COLOUR)
    _draw_string(
        drawer,
        f'{spec.circuit_label} (s={spec.trotter_steps})',
        Point2D(10, DIAGRAM_HEIGHT + 12),
        1,
    )
    _set_colour(drawer, ACCENT_BLUE)
    right_label = (
        f'gap={spec.homo_lumo_gap:.2f} | sum n={sum(spec.site_densities):.2f}'
        if spec.homo_lumo_gap is not None
        else f'sum n={sum(spec.site_densities):.2f}'
    )
    _draw_string(
        drawer,
        right_label,
        Point2D(DIAGRAM_WIDTH - 10, DIAGRAM_HEIGHT + 12),
        2,
    )

    bar_width = 56
    bar_gap = 20
    start_x = 18
    bar_top = DIAGRAM_HEIGHT + 22
    bar_bottom = DIAGRAM_HEIGHT + 30
    for idx, density in enumerate(spec.site_densities):
        clamped = min(1.0, max(0.0, density))
        x0 = start_x + idx * (bar_width + bar_gap)
        x1 = x0 + bar_width
        _set_colour(drawer, TRACK_COLOUR)
        _draw_rect(drawer, Point2D(x0, bar_top), Point2D(x1, bar_bottom))
        if clamped > 0.0:
            _set_colour(drawer, ACCENT_BLUE)
            _draw_rect(drawer, Point2D(x0, bar_top), Point2D(x0 + bar_width * clamped, bar_bottom))
        drawer.SetFontSize(8.0)
        _set_colour(drawer, FG_COLOUR)
        _draw_string(drawer, f'n{idx}={clamped:.2f}', Point2D((x0 + x1) / 2, bar_bottom + 7), 0)


def render_reaction_png(mol_a: Chem.Mol, mol_b: Chem.Mol, product: Chem.Mol) -> bytes:
    """Render a 320x120 dark-mode 2D skeletal reaction PNG (`A + B -> Product`).

    Raises:
        ValueError: If RDKit produces an invalid or oversized PNG payload.

    """
    reaction = _build_reaction(mol_a, mol_b, product)
    drawer = rdMolDraw2D.MolDraw2DCairo(DIAGRAM_WIDTH, DIAGRAM_HEIGHT)
    _configure_drawer(drawer)
    drawer.DrawReaction(reaction)
    drawer.FinishDrawing()
    return _validate_png(drawer.GetDrawingText())


def render_reaction_png_b64(mol_a: Chem.Mol, mol_b: Chem.Mol, product: Chem.Mol) -> str:
    """Render a 2D reaction PNG and return standard base64 text."""
    return base64.b64encode(render_reaction_png(mol_a, mol_b, product)).decode('ascii')


def render_chemistry_reaction_png(
    mol_a: Chem.Mol,
    mol_b: Chem.Mol,
    product: Chem.Mol,
    *,
    quantum_huckel: QuantumHuckelSpec | None = None,
) -> bytes:
    """Render a dark-mode 2D reaction PNG with an optional 40 px Hückel-4 π-density strip."""
    if quantum_huckel is None:
        return render_reaction_png(mol_a, mol_b, product)
    reaction = _build_reaction(mol_a, mol_b, product)
    drawer = rdMolDraw2D.MolDraw2DCairo(
        DIAGRAM_WIDTH,
        QUANTUM_DIAGRAM_HEIGHT,
        DIAGRAM_WIDTH,
        DIAGRAM_HEIGHT,
    )
    _configure_drawer(drawer)
    drawer.DrawReaction(reaction)
    _draw_huckel_strip(drawer, quantum_huckel)
    drawer.FinishDrawing()
    return _validate_png(drawer.GetDrawingText())


def render_chemistry_reaction_png_b64(
    mol_a: Chem.Mol,
    mol_b: Chem.Mol,
    product: Chem.Mol,
    *,
    quantum_huckel: QuantumHuckelSpec | None = None,
) -> str:
    """Render a chemistry reaction PNG (with optional Hückel-4 strip) as standard base64 text."""
    raw = render_chemistry_reaction_png(mol_a, mol_b, product, quantum_huckel=quantum_huckel)
    return base64.b64encode(raw).decode('ascii')
