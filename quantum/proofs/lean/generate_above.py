"""Lower-bound every other widest rectangle above the (10, 2, 6) window."""

import re
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).with_name('BotgeLean')
THRESHOLD = Fraction(4690309924, 10**10)
SHIFTS = {
    1: '1 / 4',
    2: '11 / 40',
    3: '3 / 10',
    4: '13 / 40',
    5: '7 / 20',
    6: '3 / 8',
}


def rat(value: Fraction) -> str:
    return f'{value.numerator} / {value.denominator}'


def bounds() -> dict[tuple[int, int, int], tuple[Fraction, Fraction]]:
    found: dict[tuple[int, int, int], tuple[Fraction, Fraction]] = {}
    pattern = re.compile(
        r'theorem fejer_(\d+)_(\d+)_(\d+) :\n'
        r'    \(([-0-9 /]+) : ℝ\) ≤ .*?\n'
        r'      .*?≤ \(([-0-9 /]+) : ℝ\)',
        re.S,
    )
    for path in ROOT.glob('Kernel*.lean'):
        for match in pattern.finditer(path.read_text()):
            found[(int(match.group(1)), int(match.group(2)), int(match.group(3)))] = (
                Fraction(match.group(4).replace(' ', '')),
                Fraction(match.group(5).replace(' ', '')),
            )
    return found


def multiplicities(narrow: int) -> list[int]:
    size = 1 << narrow
    half = size // 2
    block = 1 << (10 - narrow)
    retained = half + 1
    counts = [0] * size
    for overlay in range(retained):
        for high in range(size):
            copies = block if high < half else 1 if high == half else 0
            counts[(overlay - high) % size] += copies
    return counts


def wrap(text: str, indent: str) -> list[str]:
    words = text.split(' + ')
    lines = []
    current = indent + words[0]
    for word in words[1:]:
        piece = ' + ' + word
        if len(current) + len(piece) > 96:
            lines.append(current)
            current = indent + '  + ' + word
        else:
            current += piece
    lines.append(current)
    return lines


def emit(narrow: int, level: int, windows: dict) -> str:
    size = 1 << narrow
    copies = multiplicities(narrow)
    shift = SHIFTS[level]
    terms = []
    lows = []
    for residue, count in enumerate(copies):
        lo, _hi = windows[(size, level, residue)]
        terms.append(f'({count} : ℝ) * fejer {size} (({residue} : ℝ) - ({shift} : ℝ))')
        lows.append(f'({count} : ℝ) * ({rat(lo)} : ℝ)')
    hyps = '\n'.join(
        f'  have h{residue} := fejer_{size}_{level}_{residue}' for residue in range(size)
    )
    low_lines = wrap(' + '.join(lows), '      ')
    term_lines = wrap(' + '.join(terms), '        ')
    names = ', '.join(f'h{residue}' for residue in range(size))
    body = [
        f'theorem above_10_{narrow}_{level} :',
        f'    ({rat(THRESHOLD)} : ℝ) < rectangleMass 10 {narrow} ({shift}) / 1024 := by',
        f'  rw [rectangle_10_{narrow}]',
        hyps,
        f'  have hlo : ({rat(THRESHOLD)} : ℝ) * 1024 <',
        *low_lines,
        '      := by',
        '    norm_num',
        '  have hsum :',
        *low_lines,
        '      ≤',
        *term_lines,
        f'      := by nlinarith [{names}]',
        '  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 1024)]',
        '  exact lt_of_lt_of_le hlo hsum',
        '',
    ]
    return '\n'.join(body)


def main() -> None:
    windows = bounds()
    parts = [
        '/-',
        'Copyright (c) 2026 MrewyOrg. All rights reserved.',
        'Released under the MIT license as described in the file LICENSE.txt.',
        'Authors: Mrewy',
        '-/',
        'module',
        '',
        'public import BotgeLean.KernelMin',
        'public import BotgeLean.KernelW2',
        'public import BotgeLean.KernelW3_0',
        'public import BotgeLean.KernelW3_1',
        'public import BotgeLean.KernelW3_2',
        'public import BotgeLean.KernelW4_0',
        'public import BotgeLean.KernelW4_1',
        'public import BotgeLean.KernelW4_2',
        'public import BotgeLean.KernelW4_3',
        'public import BotgeLean.KernelW4_4',
        'public import BotgeLean.KernelW4_5',
        'public import BotgeLean.RectMass',
        '',
        '/-!',
        '# The other widest rectangles sit above `(10, 2, 6)`.',
        '-/',
        '',
        'namespace BotgeLean',
        '',
        '@[expose] public section',
        '',
    ]
    for narrow in (2, 3, 4):
        for level in range(1, 7):
            if narrow == 2 and level == 6:
                continue
            parts.append(emit(narrow, level, windows))
    parts.append('end\n\nend BotgeLean\n')
    text = '\n'.join(parts)
    path = ROOT / 'RectAbove.lean'
    path.write_text(text)
    print(path.name, text.count('\n') + 1)
    long = [i + 1 for i, line in enumerate(text.splitlines()) if len(line) > 100]
    print('long', long[:8])


if __name__ == '__main__':
    main()
