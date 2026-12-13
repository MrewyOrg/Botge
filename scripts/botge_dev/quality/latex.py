"""Run ChkTeX, LaCheck, dark/light LaTeX builds, and log/directory audits."""

import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from botge_dev.core.paths import repo_root

TEX_FILES = (
    'quantum/docs/botge-quantum.tex',
    'chemistry/docs/botge-chemistry.tex',
    'analysis/docs/botge-analysis.tex',
)

LOG_FINDING = re.compile(r'(warning|overfull|underfull|error|undefined|multiply)', re.IGNORECASE)
LOG_ALLOWED = re.compile(r'(file:line:error|warning about old commands|Package nag Info|infwarerr)')


def audit_log(log_file: Path) -> None:
    """Verify nag confirmation and fail on any unexpected LaTeX warnings or errors."""
    content = log_file.read_text(encoding='utf-8', errors='replace')
    if 'No complaints by nag.' not in content:
        msg = f'Expected nag confirmation in {log_file}.'
        raise SystemExit(msg)
    findings = [
        line
        for line in content.splitlines()
        if LOG_FINDING.search(line) and not LOG_ALLOWED.search(line)
    ]
    if findings:
        print('\n'.join(findings), file=sys.stderr)
        raise SystemExit(1)


def print_log_tail(log_file: Path, *, max_lines: int = 60) -> None:
    """Print the trailing lines of a failed `latexmk` log before its temp dir vanishes."""
    if not log_file.is_file():
        return
    lines = log_file.read_text(encoding='utf-8', errors='replace').splitlines()
    if not lines:
        return
    print(f'--- {log_file.name} (last {min(len(lines), max_lines)} lines) ---', file=sys.stderr)
    print('\n'.join(lines[-max_lines:]), file=sys.stderr)


def check_latex(root: Path) -> None:
    """Run ChkTeX, LaCheck, dark/light latexmk builds, log audit, and directory audit."""
    tools: dict[str, str] = {}
    for tool in ('chktex', 'lacheck', 'latexmk'):
        resolved = shutil.which(tool)
        if resolved is None:
            msg = f'Missing {tool}; install TeX Live before running LaTeX checks.'
            raise SystemExit(msg)
        tools[tool] = resolved

    with (
        tempfile.TemporaryDirectory(prefix='botge-latex-') as dark_tmp,
        tempfile.TemporaryDirectory(prefix='botge-latex-light-') as light_tmp,
    ):
        for rel in TEX_FILES:
            tex_file = root / rel
            doc_dir = tex_file.parent
            stem = tex_file.stem

            chktex_res = subprocess.run(  # noqa: S603 - Fixed TeX linter on repo .tex files.
                (tools['chktex'], '-eall', '-n22', '-n30', '-q', str(tex_file)),
                cwd=root,
                check=False,
            )
            if chktex_res.returncode:
                raise SystemExit(chktex_res.returncode)

            lacheck_res = subprocess.run(  # noqa: S603 - Fixed TeX linter on repo .tex files.
                (tools['lacheck'], str(tex_file)),
                cwd=root,
                capture_output=True,
                text=True,
                check=False,
            )
            lacheck_out = (lacheck_res.stdout + lacheck_res.stderr).strip()
            if lacheck_res.returncode or lacheck_out:
                if lacheck_out:
                    print(lacheck_out, file=sys.stderr)
                raise SystemExit(lacheck_res.returncode or 1)

            dark_res = subprocess.run(  # noqa: S603 - Fixed latexmk build on repo .tex files.
                (
                    tools['latexmk'],
                    '-pdf',
                    '-emulate-aux-dir',
                    f'-auxdir={dark_tmp}',
                    f'-outdir={doc_dir}',
                    '-interaction=nonstopmode',
                    '-halt-on-error',
                    '-file-line-error',
                    '-synctex=0',
                    '-g',
                    str(tex_file),
                ),
                cwd=root,
                stdout=subprocess.DEVNULL,
                check=False,
            )
            if dark_res.returncode:
                print_log_tail(Path(dark_tmp) / f'{stem}.log')
                raise SystemExit(dark_res.returncode)

            light_res = subprocess.run(  # noqa: S603 - Fixed latexmk build on repo .tex files.
                (
                    tools['latexmk'],
                    '-pdf',
                    '-emulate-aux-dir',
                    f'-auxdir={light_tmp}',
                    f'-outdir={light_tmp}',
                    '-interaction=nonstopmode',
                    '-halt-on-error',
                    '-file-line-error',
                    '-synctex=0',
                    r'-usepretex=\def\BotgeDarkMode{0}',
                    '-g',
                    str(tex_file),
                ),
                cwd=root,
                stdout=subprocess.DEVNULL,
                check=False,
            )
            if light_res.returncode:
                print_log_tail(Path(light_tmp) / f'{stem}.log')
                raise SystemExit(light_res.returncode)

            audit_log(Path(dark_tmp) / f'{stem}.log')
            audit_log(Path(light_tmp) / f'{stem}.log')

            entries = sorted(entry.name for entry in doc_dir.iterdir())
            expected = sorted([f'{stem}.pdf', f'{stem}.tex'])
            if entries != expected:
                print(
                    f'Unexpected artifacts in {doc_dir}:\n' + '\n'.join(entries),
                    file=sys.stderr,
                )
                raise SystemExit(1)

    print('LaTeX lint, dark/light PDF builds, log audit, and output directory checks passed.')


def latex_command() -> None:
    """Run ChkTeX, LaCheck, dark/light LaTeX builds, and log/directory audits."""
    check_latex(repo_root())
