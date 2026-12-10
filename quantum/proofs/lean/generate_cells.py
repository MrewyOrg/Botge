"""Generate Fejer-weight enclosures from the proved sine intervals."""

from fractions import Fraction
import math
from pathlib import Path
import re

ROOT = Path(__file__).with_name('BotgeLean')
UNIT = Fraction(17, math.factorial(16) * 16)
ANGLE_ERR = 4 * (Fraction(1, 10**14) + UNIT) + 2 * (Fraction(1, 10**14) + UNIT) ** 2


def rat(value: Fraction) -> str:
    return f'{value.numerator} / {value.denominator}'


def sin_bounds() -> dict[Fraction, tuple[Fraction, Fraction, str]]:
    """Each folded angle, its proved window, and the module that proves it."""
    found: dict[Fraction, tuple[Fraction, Fraction, str]] = {}
    pattern = re.compile(
        r'theorem sinIv_(\d+)_(\d+) :\n'
        r'    \(([-0-9 /]+) : ℚ\) - angleErr ≤ .*?\n'
        r'      .*?≤ \(([-0-9 /]+) : ℚ\) \+ angleErr',
        re.S,
    )
    for path in sorted(ROOT.glob('Angles*.lean')):
        for match in pattern.finditer(path.read_text()):
            angle = Fraction(int(match.group(1)), int(match.group(2)))
            lo = Fraction(match.group(3).replace(' ', ''))
            hi = Fraction(match.group(4).replace(' ', ''))
            found[angle] = (lo, hi, path.stem)
    return found


def fold(value: Fraction) -> tuple[str, Fraction]:
    """`neg`, `one`, or `id`, and the image in `[0, 1/2]`."""
    current = value
    kind = 'id'
    if current < 0:
        kind = 'neg'
        current = -current
    if current > Fraction(1, 2):
        if kind == 'neg':
            raise SystemExit(f'negative argument folded past 1/2: {value}')
        kind = 'one'
        current = 1 - current
    if not (0 <= current <= Fraction(1, 2)):
        raise SystemExit(f'unfolded {value} -> {current}')
    return kind, current


def short(value: Fraction, digits: int, *, up: bool) -> Fraction:
    scale = 10**digits
    if up:
        return Fraction(math.floor(value * scale) + 1, scale)
    return Fraction(math.ceil(value * scale) - 1, scale)


def q_window(shift: Fraction, residue: int, size: int,
             bounds: dict[Fraction, tuple[Fraction, Fraction, str]]) -> dict:
    kind, folded = fold((Fraction(residue) - shift) / size)
    slo, shi, smod = bounds[shift]
    tlo, thi, tmod = bounds[folded]
    num_lo = (slo - ANGLE_ERR) ** 2
    num_hi = (shi + ANGLE_ERR) ** 2
    den_lo = (tlo - ANGLE_ERR) ** 2
    den_hi = (thi + ANGLE_ERR) ** 2
    scale = size * size
    q_lo = num_lo / (scale * den_hi)
    q_hi = num_hi / (scale * den_lo)
    return {
        'kind': kind,
        'folded': folded,
        'slo': slo,
        'shi': shi,
        'tlo': tlo,
        'thi': thi,
        'smod': smod,
        'tmod': tmod,
        'q_lo': short(q_lo, 10, up=False),
        'q_hi': short(q_hi, 10, up=True),
    }


def emit_q(name: str, shift: Fraction, residue: int, size: int, info: dict) -> str:
    delta = f'(({residue} : ℝ) - ({rat(shift)} : ℝ))'
    lines = [
        f'theorem {name} :',
        f'    ({rat(info["q_lo"])} : ℝ) ≤ fejer {size} {delta} ∧',
        f'      fejer {size} {delta} ≤ ({rat(info["q_hi"])} : ℝ) := by',
        f'  have hs := sin_sq_bounds sinIv_{shift.numerator}_{shift.denominator}',
        '    (by norm_num [angleErr, unitRem])',
        f'  have ht := sin_sq_bounds sinIv_{info["folded"].numerator}_{info["folded"].denominator}',
        '    (by norm_num [angleErr, unitRem])',
        f'  have hcmp_lo : ({rat(info["q_lo"])} : ℚ) ≤',
        f'      (({rat(info["slo"])} - angleErr) ^ 2) /',
        f'        ({size * size} * (({rat(info["thi"])} + angleErr) ^ 2)) := by',
        '    norm_num [angleErr, unitRem]',
        '  have hcmp_hi :',
        f'      (({rat(info["shi"])} + angleErr) ^ 2) /',
        f'          ({size * size} * (({rat(info["tlo"])} - angleErr) ^ 2)) ≤',
        f'        ({rat(info["q_hi"])} : ℚ) := by',
        '    norm_num [angleErr, unitRem]',
        '  have hdlo : (0 : ℝ) <',
        f'      ((({rat(info["tlo"])} : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by',
        f'    have hlt : (0 : ℚ) < {rat(info["tlo"])} - angleErr := by',
        '      norm_num [angleErr, unitRem]',
        '    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt',
        '    rw [Rat.cast_sub] at hcast',
        '    exact pow_pos hcast 2',
        '  have hnlo :=',
        f'    sq_nonneg ((({rat(info["slo"])} : ℚ) : ℝ) - (angleErr : ℝ))',
        '  have hquot :=',
        f'    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < ({size * size} : ℚ)) hdlo hnlo',
        f'  have hsame_s : ({rat(shift)} : ℝ) = (({rat(shift)} : ℚ) : ℝ) := by norm_num',
        f'  have hsame_t : ({rat(info["folded"])} : ℝ) =',
        f'      (({rat(info["folded"])} : ℚ) : ℝ) := by norm_num',
        f'  have hfejer : fejer {size} {delta} =',
        f'      Real.sin (Real.pi * (({rat(shift)} : ℚ) : ℝ)) ^ 2 /',
        f'        ({size * size} * Real.sin (Real.pi * (({rat(info["folded"])} : ℚ) : ℝ)) ^ 2) := by',
        '    unfold fejer',
        '    rw [div_pow, mul_pow]',
    ]
    # Numerator: sin²(π(d - s)) = sin²(π s), concrete for this residue.
    lines += [
        f'    have hshift : Real.sin (Real.pi * (({residue} : ℝ) - ({rat(shift)} : ℝ))) ^ 2 =',
        f'        Real.sin (Real.pi * ({rat(shift)} : ℝ)) ^ 2 := by',
        f'      have harg : Real.pi * (({residue} : ℝ) - ({rat(shift)} : ℝ)) =',
        f'          ({residue} : ℤ) * Real.pi - Real.pi * ({rat(shift)} : ℝ) := by ring',
        '      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]',
        '      norm_num',
        '    rw [hshift]',
        f'    have hassoc : Real.pi * (({residue} : ℝ) - ({rat(shift)} : ℝ)) /',
        f'        (({size} : ℕ) : ℝ) =',
        f'        Real.pi * ((({residue} : ℝ) - ({rat(shift)} : ℝ)) / {size}) := by ring',
        '    rw [hassoc]',
    ]
    if info['kind'] == 'neg':
        lines += [
            f'    have hfold : (({residue} : ℝ) - ({rat(shift)} : ℝ)) / {size} =',
            f'        -({rat(info["folded"])} : ℝ) := by norm_num',
            '    rw [hfold,',
            f'      show Real.pi * -({rat(info["folded"])} : ℝ) =',
            f'          -(Real.pi * ({rat(info["folded"])} : ℝ)) by ring,',
            '      Real.sin_neg, neg_sq]',
        ]
    elif info['kind'] == 'one':
        lines += [
            f'    have hfold : (({residue} : ℝ) - ({rat(shift)} : ℝ)) / {size} =',
            f'        1 - ({rat(info["folded"])} : ℝ) := by norm_num',
            '    rw [hfold, sin_sq_one_sub]',
        ]
    else:
        lines += [
            f'    have hfold : (({residue} : ℝ) - ({rat(shift)} : ℝ)) / {size} =',
            f'        ({rat(info["folded"])} : ℝ) := by norm_num',
            '    rw [hfold]',
        ]
    lines += [
        '    rw [hsame_s, hsame_t]',
        '    norm_num',
        f'  have hlo_eq := rat_cast_sq_quot ({rat(info["slo"])}) angleErr {size * size}',
        f'    ({rat(info["thi"])})',
        f'  have hhi_eq := rat_cast_sq_quot_sub ({rat(info["shi"])}) angleErr {size * size}',
        f'    ({rat(info["tlo"])})',
        '  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo',
        '  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi',
        '  rw [hlo_eq] at hlo_cast',
        '  rw [hhi_eq] at hhi_cast',
        f'  have hfloor : ({rat(info["q_lo"])} : ℝ) = (({rat(info["q_lo"])} : ℚ) : ℝ) := by',
        '    norm_num',
        f'  have hceil : ({rat(info["q_hi"])} : ℝ) = (({rat(info["q_hi"])} : ℚ) : ℝ) := by',
        '    norm_num',
        '  rw [hfejer, hfloor, hceil]',
        '  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩',
        '',
    ]
    return '\n'.join(lines)


def main() -> None:
    bounds = sin_bounds()
    # Narrow width 3, every scheduled level. Width 2 is already KernelW2/KernelMin.
    width = 3
    size = 1 << width
    jobs = []
    for level in range(1, 7):
        shift = Fraction(level + 9, 40)
        for residue in range(size):
            info = q_window(shift, residue, size, bounds)
            jobs.append((level, shift, residue, info))
    modules = sorted({info['smod'] for *_, info in jobs} | {info['tmod'] for *_, info in jobs})
    header = [
        '-/',
        'Copyright (c) 2026 MrewyOrg. All rights reserved.',
        'Released under the MIT license as described in the file LICENSE.txt.',
        'Authors: Mrewy',
        '-/',
        'module',
        '',
    ]
    header += [f'public import BotgeLean.{name}' for name in modules]
    header += [
        'public import BotgeLean.Spectral',
        '',
        '/-!',
        '# Fejer weights at narrow width 3.',
        '-/',
        '',
        'namespace BotgeLean',
        '',
        '@[expose] public section',
        '',
    ]
    # The copyright block is assembled the same way as the angle generator.
    body = '\n'.join(header).split('module', 1)[1]
    text = (
        'Copyright (c) 2026 MrewyOrg. All rights reserved.\n'
        'Released under the MIT license as described in the file LICENSE.txt.\n'
        'Authors: Mrewy\n'
        '-/\n'
        'module' + body
    )
    # Fix the opening comment that the split dropped.
    text = '/-\n' + text
    # The header above names every module; each chunk only needs its own, so rebuild per chunk.
    per_file = 16
    for index, start in enumerate(range(0, len(jobs), per_file)):
        chunk = jobs[start : start + per_file]
        chunk_modules = sorted(
            {info['smod'] for *_, info in chunk} | {info['tmod'] for *_, info in chunk}
        )
        # Replace the import block by regenerating a small header.
        lines = [
            '/-',
            'Copyright (c) 2026 MrewyOrg. All rights reserved.',
            'Released under the MIT license as described in the file LICENSE.txt.',
            'Authors: Mrewy',
            '-/',
            'module',
            '',
        ]
        lines += [f'public import BotgeLean.{name}' for name in chunk_modules]
        lines += [
            'public import BotgeLean.Spectral',
            '',
            '/-!',
            '# Fejer weights at narrow width 3.',
            '-/',
            '',
            'namespace BotgeLean',
            '',
            '@[expose] public section',
            '',
        ]
        parts = ['\n'.join(lines)]
        for level, shift, residue, info in chunk:
            parts.append(emit_q(f'fejer_{size}_{level}_{residue}', shift, residue, size, info))
        parts.append('end\n\nend BotgeLean\n')
        path = ROOT / f'KernelW3_{index}.lean'
        path.write_text('\n'.join(parts))
        count = sum(1 for _ in path.open())
        print(path.name, count)
        if count > 1500:
            raise SystemExit('file too long')


if __name__ == '__main__':
    main()
