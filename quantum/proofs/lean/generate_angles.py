"""Generate BotgeLean/Angles.lean: sine enclosures for the evaluation table."""

from fractions import Fraction
from pathlib import Path

PI_LO = Fraction(314159265358979323846, 10**20)
PI_HI = Fraction(314159265358979323847, 10**20)
SCALE = 10**14
DELTA = Fraction(1, SCALE)
DIGITS = 12


def fold(value: Fraction) -> Fraction:
    """Reduce `value` so that `sin(π value) = ± sin(π fold(value))` and the image is in [0, 1/2]."""
    reduced = abs(value) % 2
    if reduced > 1:
        reduced = 2 - reduced
    if reduced > Fraction(1, 2):
        reduced = 1 - reduced
    return reduced


def midpoint(t: Fraction) -> Fraction:
    """14-decimal midpoint of `π t / 2` that the proved pi bounds cover."""
    half = t / 2
    center = (half * PI_LO + half * PI_HI) / 2
    mid = Fraction(round(center * SCALE), SCALE)
    if not (mid - DELTA <= half * PI_LO and half * PI_HI <= mid + DELTA and abs(mid) <= 1):
        raise SystemExit(f'midpoint does not cover {t}')
    return mid


def poly_sin(x: Fraction) -> Fraction:
    return (
        x
        - x**3 / 6
        + x**5 / 120
        - x**7 / 5040
        + x**9 / 362880
        - x**11 / 39916800
        + x**13 / 6227020800
        - x**15 / 1307674368000
    )


def poly_cos(x: Fraction) -> Fraction:
    return (
        1
        - x**2 / 2
        + x**4 / 24
        - x**6 / 720
        + x**8 / 40320
        - x**10 / 3628800
        + x**12 / 479001600
        - x**14 / 87178291200
    )


def short_bounds(value: Fraction) -> tuple[Fraction, Fraction]:
    """12-decimal rationals strictly around `value`."""
    unit = Fraction(1, 10**DIGITS)
    lo = Fraction(int(value * 10**DIGITS), 10**DIGITS)
    if lo == value:
        lo -= unit
    hi = lo + unit
    if not hi > value:
        hi += unit
    if not (lo <= value <= hi):
        raise SystemExit(f'bounds {lo}, {hi} miss {value}')
    return lo, hi


def needed_angles() -> list[Fraction]:
    """Folded arguments of every sine the evaluation table differentiates."""
    shifts = [Fraction(level + 9, 40) for level in range(1, 7)]
    by_width = {
        1: {1, 3, 6},
        2: {3, 6},
        4: {3, 6},
        5: set(range(1, 7)),
        6: {3, 6},
        7: {1, 3, 6},
    }
    found: set[Fraction] = set()
    for width, levels in by_width.items():
        size = 1 << width
        for level in levels:
            shift = Fraction(level + 9, 40)
            found.add(fold(shift))
            for offset in range(size):
                found.add(fold((Fraction(offset) - shift) / size))
    found.add(fold(Fraction(3, 16)))
    for offset in range(128):
        found.add(fold((Fraction(offset) - Fraction(3, 16)) / 128))
    found.add(fold(Fraction(19, 50)))
    for offset in range(4):
        found.add(fold((Fraction(offset) - Fraction(19, 50)) / 4))
    found.discard(Fraction(0))
    return sorted(found)


def rat(value: Fraction) -> str:
    return f'{value.numerator} / {value.denominator}'


def accessor(index: int, last: int) -> str:
    """Projection of a right-nested conjunction, each conjunct itself a pair."""
    if index == last:
        prefix = '.2' * index
        return f'h{prefix}'
    prefix = '.2' * index + '.1'
    return f'h{prefix}'


HEADER = """/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Enclose

/-!
# Sine enclosures for the evaluation table

Each folded argument `t ∈ (0, 1/2]` has `sin(π t)` inside a 12-decimal
window of the degree-16 double-angle polynomial, plus `angleErr`.
-/

namespace BotgeLean

@[expose] public section

"""


def emit_file(records, first_batch: int) -> str:
    """One module, at most four 16-angle batches, under the 1500-line limit."""
    lines = [HEADER.rstrip('\n')]
    batch = 16
    for local, start in enumerate(range(0, len(records), batch)):
        batch_index = first_batch + local
        chunk = records[start : start + batch]
        lines.append(f'theorem sinCenters_{batch_index} :')
        for offset, (angle, mid, lo, hi) in enumerate(chunk):
            joiner = '∧' if offset + 1 < len(chunk) else ':='
            lines.append(f'    ({rat(lo)} ≤')
            lines.append(f'        2 * sinPoly ({rat(mid)}) *')
            lines.append(f'          cosPoly ({rat(mid)}) ∧')
            lines.append(f'      2 * sinPoly ({rat(mid)}) *')
            lines.append(f'          cosPoly ({rat(mid)}) ≤')
            lines.append(f'        {rat(hi)}) {joiner}')
        lines.append('  by')
        lines.append('  decide +kernel')
        lines.append('')
        for offset, (angle, mid, lo, hi) in enumerate(chunk):
            name = f'sinIv_{angle.numerator}_{angle.denominator}'
            left = accessor(offset, len(chunk) - 1)
            # A pair's two fields: if this conjunct is not last, accessor already ends at the pair.
            if offset == len(chunk) - 1:
                pair = left
            else:
                pair = left
            lines.append(f'theorem {name} :')
            lines.append(f'    ({rat(lo)} : ℚ) - angleErr ≤ Real.sin (Real.pi * ({rat(angle)} : ℚ)) ∧')
            lines.append(f'      Real.sin (Real.pi * ({rat(angle)} : ℚ)) ≤ ({rat(hi)} : ℚ) + angleErr := by')
            lines.append(f'  have h := sinCenters_{batch_index}')
            lines.append(f'  refine sin_interval (mid := {rat(mid)}) ?_ ?_ ?_')
            lines.append('  · simpa [angleErr] using')
            lines.append('      (sin_pi_double')
            lines.append(f'        (t := {rat(angle)}) (mid := {rat(mid)})')
            lines.append(f'        (δ := 1 / {SCALE})')
            lines.append('        (by norm_num) (by norm_num) (by norm_num)')
            lines.append('        (by norm_num [piLo]) (by norm_num [piHi]))')
            lines.append(f'  · exact {pair}.1')
            lines.append(f'  · exact {pair}.2')
            lines.append('')
    lines.append('end')
    lines.append('')
    lines.append('end BotgeLean')
    lines.append('')
    return '\n'.join(lines)


def main() -> None:
    angles = needed_angles()
    records = []
    for angle in angles:
        mid = midpoint(angle)
        center = 2 * poly_sin(mid) * poly_cos(mid)
        lo, hi = short_bounds(center)
        records.append((angle, mid, lo, hi))
    per_file = 64
    directory = Path(__file__).with_name('BotgeLean')
    for old in directory.glob('Angles*.lean'):
        old.unlink()
    names = []
    for index, start in enumerate(range(0, len(records), per_file)):
        text = emit_file(records[start : start + per_file], start // 16)
        path = directory / f'Angles{index}.lean'
        path.write_text(text)
        names.append(path.name)
        long = [i for i, line in enumerate(text.splitlines(), 1) if len(line) > 100]
        print(f'{path.name}: {text.count(chr(10))} lines, long {long[:4]}')
    print(f'{len(records)} angles in {len(names)} files')


if __name__ == '__main__':
    main()
