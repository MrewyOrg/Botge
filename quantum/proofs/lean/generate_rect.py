"""Generate the retained-rectangle multiplicity identities at wide width 10."""

from pathlib import Path

ROOT = Path(__file__).with_name('BotgeLean')


def sum_lemma(name: str, count: int) -> str:
    terms = [f'f {i}' for i in range(count)]
    lines = [f'theorem {name} (f : ℕ → ℝ) :', f'    ∑ i ∈ Finset.range {count}, f i =']
    chunk = '      '
    for index, term in enumerate(terms):
        piece = term if index == 0 else ' + ' + term
        if len(chunk) + len(piece) > 90:
            lines.append(chunk)
            chunk = '        + ' + term
        else:
            chunk += piece
    lines.append(chunk + ' := by')
    lines.append('  simp [Finset.sum_range_succ]')
    return '\n'.join(lines) + '\n'


def copies(narrow: int, index: int, count: int) -> str:
    if count == 0:
        return (
            f'  have hc{index} : highCopies 10 {narrow} {index} = 0 := by\n'
            f'    simpa using highCopies_zero (wide := 10) (narrow := {narrow})'
            f' (h := {index})\n'
            f'      (by omega) (by omega) (by decide)\n'
        )
    if count == 1:
        return (
            f'  have hc{index} : highCopies 10 {narrow} {index} = 1 := by\n'
            f'    simpa using highCopies_edge (wide := 10) (narrow := {narrow})\n'
            f'      (by omega) (by omega)\n'
        )
    return (
        f'  have hc{index} : highCopies 10 {narrow} {index} = {count} := by\n'
        f'    simpa using highCopies_bulk (wide := 10) (narrow := {narrow})'
        f' (h := {index})\n'
        f'      (by omega) (by omega) (by decide)\n'
    )


def cycle(narrow: int, overlay: int, high: int) -> str:
    size = 1 << narrow
    residue = (overlay - high) % size
    return (
        f'  have hd{overlay}_{high} : fejer {size}'
        f' (({overlay} : ℝ) - {high} - shift) =\n'
        f'      fejer {size} (({residue} : ℝ) - shift) := by\n'
        f'    have hmove := fejer_sub_size {size} (({residue} : ℝ) - shift)\n'
        f'    have harg : ({overlay} : ℝ) - {high} - shift =\n'
        f'        (({residue} : ℝ) - shift) - (({size} : ℕ) : ℝ) := by ring\n'
        f'    rw [harg]\n'
        f'    exact hmove\n'
    )


def wrap_names(names: list[str]) -> str:
    lines = []
    current = names[0]
    for name in names[1:]:
        if len(current) + 2 + len(name) > 76:
            lines.append(current + ',')
            current = '    ' + name
        else:
            current += ', ' + name
    lines.append(current)
    return '\n'.join(lines)


def rectangle(narrow: int) -> str:
    size = 1 << narrow
    half = size // 2
    block = 1 << (10 - narrow)
    retained = half + 1
    mult = []
    for residue in range(size):
        total = 0
        for overlay in range(retained):
            for high in range(size):
                count = block if high < half else 1 if high == half else 0
                if (overlay - high) % size == residue:
                    total += count
        mult.append(total)
    rhs = '\n        + '.join(
        f'({count} : ℝ) * fejer {size} (({residue} : ℝ) - shift)'
        for residue, count in enumerate(mult)
    )
    lines = [
        f'/-- Wide width 10 and narrow width {narrow}, for an arbitrary shift. -/',
        f'theorem rectangle_10_{narrow} (shift : ℝ) :',
        f'    rectangleMass 10 {narrow} shift =',
        f'      {rhs} := by',
    ]
    for high in range(size):
        count = block if high < half else 1 if high == half else 0
        lines.append(copies(narrow, high, count).rstrip('\n'))
    lines += [
        f'  have hretained : 2 ^ ({narrow} - 1) + 1 = {retained} := by norm_num',
        f'  have hsize : 2 ^ {narrow} = {size} := by norm_num',
        '  unfold rectangleMass mmin',
        '  rw [hretained, hsize]',
        '  simp only ['
        + wrap_names(
            [f'sum_range_{retained}', f'sum_range_{size}']
            + [f'hc{high}' for high in range(size)]
        )
        + ']',
        '  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, sub_zero]',
    ]
    cycles = []
    for overlay in range(retained):
        for high in range(size):
            if high > overlay:
                lines.append(cycle(narrow, overlay, high).rstrip('\n'))
                cycles.append(f'hd{overlay}_{high}')
    lines += [
        '  simp only [' + wrap_names(cycles + ['zero_mul', 'add_zero']) + ']',
        '  ring',
        '',
    ]
    return '\n'.join(lines)


def main() -> None:
    sizes = {3, 4, 5, 8, 9, 16}
    parts = [
        '/-',
        'Copyright (c) 2026 MrewyOrg. All rights reserved.',
        'Released under the MIT license as described in the file LICENSE.txt.',
        'Authors: Mrewy',
        '-/',
        'module',
        '',
        'public import BotgeLean.Acceptance',
        '',
        '/-!',
        '# Retained rectangles at wide width 10.',
        '-/',
        '',
        'namespace BotgeLean',
        '',
        '@[expose] public section',
        '',
    ]
    for count in sorted(sizes):
        parts.append(sum_lemma(f'sum_range_{count}', count))
    parts.append(rectangle(3))
    parts.append(rectangle(4))
    parts.append('end\n\nend BotgeLean\n')
    text = '\n'.join(parts)
    path = ROOT / 'RectMass.lean'
    path.write_text(text)
    print(path.name, text.count('\n') + 1)


if __name__ == '__main__':
    main()
