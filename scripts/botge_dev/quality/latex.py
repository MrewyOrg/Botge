"""Run ChkTeX, LaCheck, dark/light LaTeX builds, and log/directory audits."""

import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

from botge_dev.core.paths import repo_root

TEX_FILES = (
    'quantum/docs/botge-quantum.tex',
    'chemistry/docs/botge-chemistry.tex',
    'analysis/docs/botge-analysis.tex',
)

REQUIRED_PREAMBLE = (
    r'\RequirePackage[l2tabu, orthodox]{nag}',
    r'\pdfinfoomitdate=1',
    r'\pdfsuppressptexinfo=15',
    r'\pdftrailerid{}',
)

SHELL_ESCAPE_RE = re.compile(r'\\write18\b|\\(?:input|openin|openout)\s*\{\s*\|')
LABEL_RE = re.compile(r'\\label\{([^}]+)\}')
BIBITEM_RE = re.compile(r'\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}')
CITE_RE = re.compile(r'\\cite(?:\[[^\]]*\])?\{([^}]+)\}')
UNRESOLVED_PDF_RE = re.compile(r'\?\?|\[(?:\?)\]')

LOG_FINDING = re.compile(r'(warning|overfull|underfull|error|undefined|multiply)', re.IGNORECASE)
LOG_ALLOWED = re.compile(
    r'(file:line:error|warning about old commands|Package nag Info|infwarerr'
    r'|Package epstopdf Warning: Shell escape feature is not enabled\.)'
)


def _strip_tex_comments(text: str) -> str:
    """Strip unescaped LaTeX `%` comments from each line."""
    return '\n'.join(re.sub(r'(?<!\\)%.*', '', line) for line in text.splitlines())


def _latexmk_env() -> dict[str, str]:
    """Return environment forcing disabled TeX shell escapes and paranoid output paths."""
    return {**os.environ, 'shell_escape': 'f', 'openout_any': 'p'}


def _audit_tex_whitespace(tex_file: Path, raw: bytes, text: str) -> list[str]:
    """Check LF endings, absence of tabs, and absence of trailing spaces."""
    findings = [f'{tex_file}: CRLF line endings found'] if b'\r' in raw else []
    for idx, line in enumerate(text.splitlines(), start=1):
        if '\t' in line:
            findings.append(f'{tex_file}:{idx}: tab indentation found')
        if line.endswith(' '):
            findings.append(f'{tex_file}:{idx}: trailing whitespace found')
    return findings


def audit_tex_source(tex_file: Path) -> None:
    """Verify source encoding hygiene, reproducible preamble, safety, labels, and citations."""
    raw = tex_file.read_bytes()
    text = raw.decode('utf-8')
    findings = _audit_tex_whitespace(tex_file, raw, text)
    findings.extend(
        f'{tex_file}: missing required preamble directive {item}'
        for item in REQUIRED_PREAMBLE
        if item not in text
    )

    stripped = _strip_tex_comments(text)
    if SHELL_ESCAPE_RE.search(stripped):
        findings.append(f'{tex_file}: shell-escape primitive forbidden')

    label_counts = Counter(match.group(1).strip() for match in LABEL_RE.finditer(stripped))
    findings.extend(
        f'{tex_file}: duplicate \\label{{{label}}}'
        for label in sorted(name for name, count in label_counts.items() if count > 1)
    )

    cites = {
        key.strip()
        for match in CITE_RE.finditer(stripped)
        for key in match.group(1).split(',')
        if key.strip()
    }
    findings.extend(
        f'{tex_file}: uncited \\bibitem{{{bib.strip()}}}'
        for bib in BIBITEM_RE.findall(stripped)
        if bib.strip() not in cites
    )

    if findings:
        print('\n'.join(findings), file=sys.stderr)
        raise SystemExit(1)


def audit_pdf(pdf_file: Path, pdftotext: str | None) -> None:
    """Verify the built PDF header and scan extracted text for unresolved reference markers."""
    if not pdf_file.is_file() or not pdf_file.read_bytes()[:5].startswith(b'%PDF-'):
        print(f'Missing or invalid PDF header in {pdf_file}', file=sys.stderr)
        raise SystemExit(1)
    if pdftotext is None:
        return
    res = subprocess.run(  # noqa: S603 - Fixed pdftotext check on repo PDF.
        (pdftotext, str(pdf_file), '-'),
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode:
        if res.stderr.strip():
            print(res.stderr.strip(), file=sys.stderr)
        raise SystemExit(res.returncode)
    if UNRESOLVED_PDF_RE.search(res.stdout):
        print(f'Unresolved reference marker in {pdf_file}', file=sys.stderr)
        raise SystemExit(1)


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


def _run_latexmk(
    latexmk: str,
    tex_file: Path,
    dirs: tuple[str, str],
    root: Path,
    extra_args: tuple[str, ...] = (),
) -> None:
    """Run an isolated, shell-escape-disabled `latexmk` PDF build and fail with log tail."""
    aux_dir, out_dir = dirs
    res = subprocess.run(  # noqa: S603 - Fixed latexmk build on repo .tex files.
        (
            latexmk,
            '-norc',
            '-no-shell-escape',
            '-pdf',
            '-emulate-aux-dir',
            f'-auxdir={aux_dir}',
            f'-outdir={out_dir}',
            '-interaction=nonstopmode',
            '-halt-on-error',
            '-file-line-error',
            '-synctex=0',
            *extra_args,
            '-g',
            str(tex_file),
        ),
        cwd=root,
        env=_latexmk_env(),
        stdout=subprocess.DEVNULL,
        check=False,
    )
    if res.returncode:
        print_log_tail(Path(aux_dir) / f'{tex_file.stem}.log')
        raise SystemExit(res.returncode)


def _check_one_tex(
    root: Path,
    tex_file: Path,
    tools: dict[str, str],
    pdftotext: str | None,
    dirs: tuple[str, str],
) -> None:
    """Lint, build dark/light PDFs, audit logs/artifacts, and verify PDF for one `.tex` spec."""
    dark_tmp, light_tmp = dirs
    doc_dir = tex_file.parent
    stem = tex_file.stem

    audit_tex_source(tex_file)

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

    _run_latexmk(tools['latexmk'], tex_file, (dark_tmp, str(doc_dir)), root)
    _run_latexmk(
        tools['latexmk'],
        tex_file,
        (light_tmp, light_tmp),
        root,
        extra_args=(r'-usepretex=\def\BotgeDarkMode{0}',),
    )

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

    audit_pdf(doc_dir / f'{stem}.pdf', pdftotext)


def check_latex(root: Path) -> None:
    """Run static `.tex` audits, ChkTeX, LaCheck, dark/light builds, log, dir, and PDF audits."""
    tools: dict[str, str] = {}
    for tool in ('chktex', 'lacheck', 'latexmk'):
        resolved = shutil.which(tool)
        if resolved is None:
            msg = f'Missing {tool}; install TeX Live before running LaTeX checks.'
            raise SystemExit(msg)
        tools[tool] = resolved
    pdftotext = shutil.which('pdftotext')

    with (
        tempfile.TemporaryDirectory(prefix='botge-latex-') as dark_tmp,
        tempfile.TemporaryDirectory(prefix='botge-latex-light-') as light_tmp,
    ):
        for rel in TEX_FILES:
            _check_one_tex(root, root / rel, tools, pdftotext, (dark_tmp, light_tmp))

    print('LaTeX static, ChkTeX, LaCheck, dark/light PDF builds, log, dir, and PDF checks passed.')


def latex_command() -> None:
    """Run ChkTeX, LaCheck, dark/light LaTeX builds, and log/directory audits."""
    check_latex(repo_root())
