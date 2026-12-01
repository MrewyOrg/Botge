"""Run every Milestone 1 formal verification check for core `botge-app` state machines.

Checks:
* Static hygiene scan of `proofs/lean/BotgeCoreLean/**/*.lean` (no `sorry`, `admit`,
  `axiom`, `native_decide`, `#print axioms`, or `set_option`).
* `lake build`, `lake exe audit_axioms`, and `lake exe conformance_traces` in `proofs/lean`.
* Rust `conformance_trace_matches_lean_specification` output matches Lean's `conformance_traces`
  line-for-line.
"""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPO_ROOT = ROOT.parents[1]
LEAN_ROOT = REPO_ROOT / 'proofs' / 'lean'

FORBIDDEN_LEAN: tuple[tuple[re.Pattern[str], str], ...] = (
    (re.compile(r'\bsorry\b'), '`sorry`'),
    (re.compile(r'\badmit\b'), '`admit`'),
    (
        re.compile(
            r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|partial|unsafe)\s+)*axiom\s'
        ),
        'axiom declaration',
    ),
    (re.compile(r'\bnative_decide\b'), '`native_decide` (trusts the compiler)'),
    (re.compile(r'^\s*#print\s+axioms\b'), '`#print axioms` (use `lake exe audit_axioms`)'),
    (re.compile(r'\bset_option\b'), '`set_option` (configure options in lakefile.toml)'),
)


def blank_lean_comments(text: str) -> str:
    """Replace Lean comments with spaces while preserving line numbers."""
    out: list[str] = []
    depth, index, in_string = 0, 0, False
    while index < len(text):
        pair = text[index : index + 2]
        char = text[index]
        if depth == 0 and not in_string and pair == '--':
            end = text.find('\n', index)
            end = len(text) if end < 0 else end
            out.append(' ' * (end - index))
            index = end
            continue
        if not in_string and pair == '/-':
            depth += 1
            out.append('  ')
            index += 2
            continue
        if depth > 0 and pair == '-/':
            depth -= 1
            out.append('  ')
            index += 2
            continue
        if depth == 0:
            if char == '\\' and in_string and index + 1 < len(text):
                out.append(text[index : index + 2])
                index += 2
                continue
            if char == '"':
                in_string = not in_string
        out.append(char if char == '\n' or depth == 0 else ' ')
        index += 1
    return ''.join(out)


def scan_lean_hygiene() -> list[str]:
    """Return any forbidden-construct violations in `BotgeCoreLean`."""
    failures: list[str] = []
    for path in sorted(LEAN_ROOT.glob('BotgeCoreLean/**/*.lean')):
        cleaned = blank_lean_comments(path.read_text(encoding='utf-8'))
        rel = path.relative_to(REPO_ROOT)
        for line_no, line in enumerate(cleaned.splitlines(), start=1):
            for pattern, label in FORBIDDEN_LEAN:
                if pattern.search(line):
                    failures.append(f'{rel}:{line_no}: forbidden {label}')
    return failures


def run_checked(cmd: list[str], *, cwd: Path) -> str:
    """Run `cmd` in `cwd`, raising `RuntimeError` on non-zero exit."""
    proc = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True, check=False)  # noqa: S603
    if proc.returncode != 0:
        msg = f'command failed ({proc.returncode}): {" ".join(cmd)}\n{proc.stdout}\n{proc.stderr}'
        raise RuntimeError(msg)
    return proc.stdout


def main() -> int:
    """Run Lean hygiene, build, axiom audit, and Lean-vs-Rust conformance."""
    violations = scan_lean_hygiene()
    if violations:
        for item in violations:
            print(item, file=sys.stderr)
        return 1

    run_checked(['lake', 'build'], cwd=LEAN_ROOT)
    audit_out = run_checked(['lake', 'exe', 'audit_axioms'], cwd=LEAN_ROOT).strip()
    print(audit_out)

    lean_trace = [
        line.strip()
        for line in run_checked(['lake', 'exe', 'conformance_traces'], cwd=LEAN_ROOT).splitlines()
        if line.strip()
    ]

    rust_out = run_checked(
        [
            'cargo',
            'test',
            '-p',
            'botge-app',
            'tickets::tests::conformance_trace_matches_lean_specification',
            '--',
            '--nocapture',
        ],
        cwd=REPO_ROOT,
    )
    prefix = 'CONFORMANCE: '
    rust_trace = [
        line.removeprefix(prefix).strip()
        for line in rust_out.splitlines()
        if line.startswith(prefix)
    ]

    if not lean_trace or lean_trace != rust_trace:
        print(
            f'conformance mismatch:\n  lean: {lean_trace}\n  rust: {rust_trace}',
            file=sys.stderr,
        )
        return 1

    print(f'conformance: {len(lean_trace)} trace steps match between Lean and Rust.')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
