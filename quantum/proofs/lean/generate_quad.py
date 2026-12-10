"""Lower-bound the width-5 quadrant by every proved Fejer weight."""

from pathlib import Path
import re

ROOT = Path(__file__).with_name('BotgeLean')
THRESHOLD = '1172577481 / 2500000000'
SHIFTS = {
    1: '1 / 4',
    2: '11 / 40',
    3: '3 / 10',
    4: '13 / 40',
    5: '7 / 20',
    6: '3 / 8',
}


def fejer_lo() -> dict[tuple[int, int], str]:
    found: dict[tuple[int, int], str] = {}
    pattern = re.compile(
        r'theorem fejer_32_(\d+)_(\d+) :\n    \(([^:]+) : ℝ\) ≤',
    )
    for path in sorted(ROOT.glob('KernelW5_*.lean')):
        for match in pattern.finditer(path.read_text()):
            found[(int(match.group(1)), int(match.group(2)))] = match.group(3).strip()
    return found


def wrap(parts: list[str], indent: str) -> list[str]:
    """Break a sum so that every line stays within 100 columns."""
    lines = [indent + parts[0]]
    for part in parts[1:]:
        piece = f' + {part}'
        if len(lines[-1]) + len(piece) <= 96:
            lines[-1] += piece
        else:
            lines.append(f'{indent}+ {part}')
    return lines


def emit(level: int, bounds: dict[tuple[int, int], str]) -> str:
    shift = SHIFTS[level]
    names = [f'h{residue}' for residue in range(32)]
    facts = '\n'.join(
        f'  have h{residue} := fejer_32_{level}_{residue}' for residue in range(32)
    )
    lo_parts = [f'↑16 * ({bounds[(level, 0)]} : ℝ)']
    fejer_parts = [f'↑16 * fejer 32 ((0 : ℝ) - ({shift}))']
    casts = []
    for diff in range(1, 16):
        coeff = 16 - diff
        other = 32 - diff
        casts.append(f'show (16 - {diff} : ℕ) = {coeff} by norm_num')
        casts.append(f'show (32 - {diff} : ℕ) = {other} by norm_num')
        lo_parts.append(
            f'↑{coeff} * (({bounds[(level, diff)]} : ℝ) + ({bounds[(level, other)]} : ℝ))'
        )
        fejer_parts.append(
            f'↑{coeff} * (fejer 32 (↑{diff} - ({shift})) + fejer 32 (↑{other} - ({shift})))'
        )
    lo_lines = wrap(lo_parts, '      ')
    comparisons = [
        (
            f'↑16 * ({bounds[(level, 0)]} : ℝ)',
            f'↑16 * fejer 32 ((0 : ℝ) - ({shift}))',
            'h0',
        )
    ]
    for diff in range(1, 16):
        coeff = 16 - diff
        other = 32 - diff
        comparisons.append(
            (
                f'↑{coeff} * (({bounds[(level, diff)]} : ℝ) + ({bounds[(level, other)]} : ℝ))',
                f'↑{coeff} * (fejer 32 (↑{diff} - ({shift})) + fejer 32 (↑{other} - ({shift})))',
                f'h{diff}, h{other}',
            )
        )
    cast_lines = ['  simp only [']
    current = '    '
    for cast in casts:
        piece = cast if current.strip() == '' else f', {cast}'
        if len(current) + len(piece) > 96:
            cast_lines.append(current + ',')
            current = f'    {cast}'
        else:
            current += piece
    cast_lines.append(current + ']')
    step_lines: list[str] = []
    for index, (left, right, hyps) in enumerate(comparisons):
        step_lines.append(f'  have t{index} : {left} ≤')
        step_lines.append(f'      {right} := by')
        if index == 0:
            step_lines.append('    exact mul_le_mul_of_nonneg_left (by simpa using h0.1) (by positivity)')
        else:
            first, second = hyps.split(', ')
            step_lines.append('    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)')
            step_lines.append(f'    · simpa using {first}.1')
            step_lines.append(f'    · simpa using {second}.1')
    used = ', '.join(f't{index}' for index in range(len(comparisons)))
    body = [
        f'theorem quad_above_5_{level} :',
        f'    ({THRESHOLD} : ℝ) <',
        f'      quadrantSum 5 ({shift}) / ((2 ^ 5 : ℕ) : ℝ) := by',
        f'  have hsplit := quadrant_split 5 ({shift}) (by omega)',
        '  rw [hsplit]',
        '  have hpow : 2 ^ (5 - 1) = 16 := by norm_num',
        '  have hsize : 2 ^ 5 = 32 := by norm_num',
        '  simp only [hpow, hsize, sum_Ico_1_16]',
        '  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < ((32 : ℕ) : ℝ))]',
        *cast_lines,
        facts,
        f'  have hlo : ({THRESHOLD} : ℝ) * 32 <',
        *lo_lines,
        '      := by',
        '    norm_num',
        *step_lines,
        f'  linarith [hlo, {used}]',
        '',
    ]
    return '\n'.join(body)


def main() -> None:
    bounds = fejer_lo()
    missing = [(level, residue) for level in range(1, 7) for residue in range(32)
               if (level, residue) not in bounds]
    if missing:
        raise SystemExit(f'missing bounds: {missing[:8]}')
    lines = [
        '/-',
        'Copyright (c) 2026 MrewyOrg. All rights reserved.',
        'Released under the MIT license as described in the file LICENSE.txt.',
        'Authors: Mrewy',
        '-/',
        'module',
        '',
    ]
    lines += [f'public import BotgeLean.KernelW5_{index}' for index in range(12)]
    lines += [
        'public import BotgeLean.Quadrant',
        '',
        '/-!',
        '# Width 5 clears the `(10, 2, 6)` window.',
        '',
        'Every scheduled quadrant at width 5 is a weighted sum of the proved Fejer weights,',
        'and that sum sits strictly above `0.4690309924`.',
        '-/',
        '',
        'namespace BotgeLean',
        '',
        '@[expose] public section',
        '',
    ]
    for level in range(1, 7):
        lines.append(emit(level, bounds))
    lines += ['end', '', 'end BotgeLean', '']
    path = ROOT / 'QuadW5.lean'
    path.write_text('\n'.join(lines))
    long = [f'{number} {len(line)}' for number, line in enumerate(path.read_text().splitlines(), 1)
            if len(line) > 100]
    print(path.name, sum(1 for _ in path.open()), 'long', len(long))
    if long:
        print('\n'.join(long[:20]))


if __name__ == '__main__':
    main()
