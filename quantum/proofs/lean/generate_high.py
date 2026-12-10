"""Lower-bound widths 6 and 7 by the first few Fejer differences."""

from fractions import Fraction
from pathlib import Path

from generate_cells import emit_q, q_window, sin_bounds

ROOT = Path(__file__).with_name('BotgeLean')
THRESHOLD = '1172577481 / 2500000000'
TARGET = Fraction(1172577481, 2500000000) + Fraction(2, 1000)


def choose(width: int, bounds: dict) -> dict[int, list[int]]:
    size = 1 << width
    half = size // 2
    chosen: dict[int, list[int]] = {}
    for level in range(1, 7):
        shift = Fraction(level + 9, 40)
        low = {residue: q_window(shift, residue, size, bounds)['q_lo'] for residue in range(size)}
        total = half * low[0]
        diffs: list[int] = []
        for diff in range(1, half):
            if total / size > TARGET:
                break
            total += (half - diff) * (low[diff] + low[size - diff])
            diffs.append(diff)
        if total / size <= TARGET:
            raise SystemExit(f'width {width} level {level} stays at {total / size}')
        chosen[level] = diffs
    return chosen


def jobs_for(width: int, chosen: dict[int, list[int]], bounds: dict) -> list[tuple]:
    size = 1 << width
    rows = []
    for level, diffs in chosen.items():
        shift = Fraction(level + 9, 40)
        residues = [0, *diffs, *[size - diff for diff in diffs]]
        for residue in residues:
            info = q_window(shift, residue, size, bounds)
            rows.append((level, shift, residue, info))
    return rows


def write_kernels(width: int, rows: list[tuple]) -> None:
    per_file = 12
    for index, start in enumerate(range(0, len(rows), per_file)):
        chunk = rows[start : start + per_file]
        modules = sorted({info['smod'] for *_, info in chunk} | {info['tmod'] for *_, info in chunk})
        lines = [
            '/-',
            'Copyright (c) 2026 MrewyOrg. All rights reserved.',
            'Released under the MIT license as described in the file LICENSE.txt.',
            'Authors: Mrewy',
            '-/',
            'module',
            '',
        ]
        lines += [f'public import BotgeLean.{name}' for name in modules]
        lines += [
            'public import BotgeLean.Spectral',
            '',
            '/-!',
            f'# Fejer weights used by the width-{width} quadrant bound.',
            '-/',
            '',
            'namespace BotgeLean',
            '',
            '@[expose] public section',
            '',
        ]
        size = 1 << width
        for level, shift, residue, info in chunk:
            lines.append(emit_q(f'fejer_{size}_{level}_{residue}', shift, residue, size, info))
        lines += ['end', '', 'end BotgeLean', '']
        path = ROOT / f'KernelW{width}_{index}.lean'
        path.write_text('\n'.join(lines))
        count = sum(1 for _ in path.open())
        print(path.name, count)
        if count > 1500:
            raise SystemExit(f'{path.name} is too long')


def rat(value: Fraction) -> str:
    return f'{value.numerator} / {value.denominator}'


def write_quad(width: int, chosen: dict[int, list[int]], bounds: dict, files: int) -> None:
    size = 1 << width
    half = size // 2
    lines = [
        '/-',
        'Copyright (c) 2026 MrewyOrg. All rights reserved.',
        'Released under the MIT license as described in the file LICENSE.txt.',
        'Authors: Mrewy',
        '-/',
        'module',
        '',
    ]
    lines += [f'public import BotgeLean.KernelW{width}_{index}' for index in range(files)]
    lines += [
        'public import BotgeLean.Quadrant',
        '',
        '/-!',
        f'# Width {width} clears the `(10, 2, 6)` window.',
        '',
        'The first few differences of each scheduled quadrant already exceed',
        '`0.4690309924`, and the remaining weights are nonnegative.',
        '-/',
        '',
        'namespace BotgeLean',
        '',
        '@[expose] public section',
        '',
    ]
    for level, diffs in chosen.items():
        shift = Fraction(level + 9, 40)
        shift_text = rat(shift)
        low = {
            residue: q_window(shift, residue, size, bounds)['q_lo']
            for residue in [0, *diffs, *[size - diff for diff in diffs]]
        }
        lines += [
            f'theorem quad_above_{width}_{level} :',
            f'    ({THRESHOLD} : ℝ) <',
            f'      quadrantSum {width} ({shift_text}) / ((2 ^ {width} : ℕ) : ℝ) := by',
            f'  have hsplit := quadrant_split {width} ({shift_text}) (by omega)',
            '  rw [hsplit]',
            f'  have hpow : 2 ^ ({width} - 1) = {half} := by norm_num',
            f'  have hsize : 2 ^ {width} = {size} := by norm_num',
            '  simp only [hpow, hsize]',
            f'  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < (({size} : ℕ) : ℝ))]',
            '  let f : ℕ → ℝ := fun d =>',
            f'    (({half} - d : ℕ) : ℝ) *',
            f'      (fejer {size} ((d : ℝ) - ({shift_text})) +',
            f'        fejer {size} (((({size} - d : ℕ) : ℝ)) - ({shift_text})))',
        ]
        erased = 'Finset.Ico 1 ' + str(half)
        for position, diff in enumerate(diffs):
            lines.append(f'  have m{diff} : ({diff} : ℕ) ∈ {erased} := by')
            if position == 0:
                lines.append('    decide')
            else:
                lines.append('    exact Finset.mem_erase.mpr ⟨by decide, by decide⟩')
            lines.append(f'  have s{diff} := Finset.sum_erase_add ({erased}) f m{diff}')
            erased = f'({erased}).erase {diff}'
        lines += [
            f'  have hrest : 0 ≤ ∑ d ∈ {erased}, f d := by',
            '    refine Finset.sum_nonneg fun d _ => ?_',
            '    exact mul_nonneg (Nat.cast_nonneg _)',
            '      (add_nonneg (cor_sampling _ _) (cor_sampling _ _))',
            '  have htail : ' + ' + '.join(f'f {diff}' for diff in diffs) + ' ≤',
            f'      ∑ d ∈ Finset.Ico 1 {half}, f d := by',
            '    linarith [' + ', '.join(f's{diff}' for diff in diffs) + ', hrest]',
            f'  have h0 : ↑{half} * ({rat(low[0])} : ℝ) ≤',
            f'      ↑{half} * fejer {size} ((0 : ℝ) - ({shift_text})) := by',
            f'    exact mul_le_mul_of_nonneg_left (by simpa using fejer_{size}_{level}_0.1)',
            '      (by positivity)',
        ]
        lo_terms = [f'↑{half} * ({rat(low[0])} : ℝ)']
        for diff in diffs:
            coeff = half - diff
            other = size - diff
            lines += [
                f'  have p{diff} : ↑{coeff} * (({rat(low[diff])} : ℝ) + ({rat(low[other])} : ℝ)) ≤',
                f'      f {diff} := by',
                f'    have hid : f {diff} =',
                f'        ↑{coeff} * (fejer {size} (↑{diff} - ({shift_text})) +',
                f'          fejer {size} (↑{other} - ({shift_text}))) := by',
                '      simp [f,',
                f'        show ({half} - {diff} : ℕ) = {coeff} by norm_num,',
                f'        show ({size} - {diff} : ℕ) = {other} by norm_num]',
                '    rw [hid]',
                '    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)',
                f'    · simpa using fejer_{size}_{level}_{diff}.1',
                f'    · simpa using fejer_{size}_{level}_{other}.1',
            ]
            lo_terms.append(
                f'↑{coeff} * (({rat(low[diff])} : ℝ) + ({rat(low[other])} : ℝ))'
            )
        lines.append(f'  have hlo : ({THRESHOLD} : ℝ) * {size} <')
        lines.append('      ' + lo_terms[0])
        for term in lo_terms[1:]:
            lines.append(f'      + {term}')
        lines += [
            '      := by',
            '    norm_num',
            '  linarith [hlo, h0, htail, ' + ', '.join(f'p{diff}' for diff in diffs) + ']',
            '',
        ]
    lines += ['end', '', 'end BotgeLean', '']
    path = ROOT / f'QuadW{width}.lean'
    text = '\n'.join(lines)
    path.write_text(text)
    long = [(number, len(line)) for number, line in enumerate(text.splitlines(), 1) if len(line) > 100]
    print(path.name, text.count('\n'), 'long', len(long))
    if long[:8]:
        print(long[:8])


def main() -> None:
    bounds = sin_bounds()
    for width in (6, 7):
        chosen = choose(width, bounds)
        rows = jobs_for(width, chosen, bounds)
        write_kernels(width, rows)
        files = (len(rows) + 11) // 12
        write_quad(width, chosen, bounds, files)
        print(width, {level: diffs for level, diffs in chosen.items()})


if __name__ == '__main__':
    main()
