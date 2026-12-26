"""Run ChkTeX, LaCheck, dark/light LaTeX builds, and log/directory audits."""

import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import TYPE_CHECKING, Annotated

import cyclopts

from botge_dev.core.paths import repo_root

if TYPE_CHECKING:
    from collections.abc import Sequence

STYLE_FILE = 'docs/latex/botge-spec.sty'
CHRISTMAS_STYLE_FILE = 'docs/latex/botge-christmas.sty'

TEX_FILES = (
    'quantum/docs/botge-quantum.tex',
    'chemistry/docs/botge-chemistry.tex',
    'analysis/docs/botge-analysis.tex',
    'analysis/docs/botge-analysis-book.tex',
    'analysis2/docs/botge-analysis2.tex',
    'analysis2/docs/botge-analysis2-book.tex',
    'analysis3/docs/botge-analysis3.tex',
    'analysis3/docs/botge-analysis3-book.tex',
    'theorem/docs/botge-theorem.tex',
    'robotics/docs/botge-robotics.tex',
    'orbital/docs/botge-orbital.tex',
    'pqc/docs/botge-pqc.tex',
)

CHRISTMAS_TEX_FILES = (
    'analysis/docs/botge-analysis-book.tex',
    'analysis2/docs/botge-analysis2-book.tex',
    'analysis3/docs/botge-analysis3.tex',
    'analysis3/docs/botge-analysis3-book.tex',
)

REQUIRED_PREAMBLE = (
    r'\RequirePackage[l2tabu, orthodox]{nag}',
    r'\pdfinfoomitdate=1',
    r'\pdfsuppressptexinfo=15',
    r'\pdftrailerid{}',
    r'\pdfobjcompresslevel=2',
    r'\pdfcompresslevel=9',
    r'\providecommand{\BotgeDarkMode}{1}',
    r'\usepackage{botge-spec}',
    r'\date{}',
)

SHELL_ESCAPE_RE = re.compile(r'\\write18\b|\\(?:input|openin|openout)\s*\{\s*\|')
LABEL_RE = re.compile(r'\\label\{([^}]+)\}')
BIBITEM_RE = re.compile(r'\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}')
CITE_RE = re.compile(r'\\cite(?:\[[^\]]*\])?\{([^}]+)\}')
UNRESOLVED_PDF_RE = re.compile(r'\?\?|\[(?:\?)\]')
PDFTITLE_RE = re.compile(r'pdftitle=\{([^}]+)\}')
PDFFONTS_DIVIDER_RE = re.compile(r'^-{3,}(?:\s+-{3,})+\s*$')

LOG_FINDING = re.compile(r'(warning|overfull|underfull|error|undefined|multiply)', re.IGNORECASE)
LOG_ALLOWED = re.compile(
    r'(file:line:error|warning about old commands|Package nag Info|infwarerr'
    r'|Package epstopdf Warning: Shell escape feature is not enabled\.)'
)


@dataclass(frozen=True, slots=True)
class PopplerTools:
    """Resolved Poppler PDF inspection executables (optional locally, required in CI)."""

    pdftotext: str | None
    pdfinfo: str | None
    pdffonts: str | None


@dataclass(frozen=True, slots=True)
class CheckContext:
    """Bundled paths, executables, and options for checking each `.tex` file."""

    root: Path
    tools: dict[str, str]
    poppler: PopplerTools
    dirs: tuple[str, str]
    light_out: Path | None = None
    check_fresh: bool = False


def resolve_poppler(*, ci: bool) -> PopplerTools:
    """Resolve `pdftotext`, `pdfinfo`, and `pdffonts`, failing in CI if any is missing."""
    resolved = {tool: shutil.which(tool) for tool in ('pdftotext', 'pdfinfo', 'pdffonts')}
    if ci:
        missing = [tool for tool, path in resolved.items() if path is None]
        if missing:
            joined = ', '.join(missing)
            msg = f'Missing {joined}; install poppler-utils before running CI LaTeX checks.'
            raise SystemExit(msg)
    return PopplerTools(
        pdftotext=resolved['pdftotext'],
        pdfinfo=resolved['pdfinfo'],
        pdffonts=resolved['pdffonts'],
    )


def _strip_tex_comments(text: str) -> str:
    """Strip unescaped LaTeX `%` comments from each line."""
    return '\n'.join(re.sub(r'(?<!\\)%.*', '', line) for line in text.splitlines())


def _latexmk_env(root: Path) -> dict[str, str]:
    """Return env adding `docs/latex` to `TEXINPUTS`, blocking shell escapes and openout."""
    sty_dir = str(root / 'docs' / 'latex')
    existing = os.environ.get('TEXINPUTS')
    texinputs = f'{sty_dir}{os.pathsep}{existing}' if existing else f'{sty_dir}{os.pathsep}'
    return {**os.environ, 'TEXINPUTS': texinputs, 'shell_escape': 'f', 'openout_any': 'p'}


def _audit_tex_whitespace(tex_file: Path, raw: bytes, text: str) -> list[str]:
    """Check LF endings, absence of tabs, and absence of trailing spaces."""
    findings = [f'{tex_file}: CRLF line endings found'] if b'\r' in raw else []
    for idx, line in enumerate(text.splitlines(), start=1):
        if '\t' in line:
            findings.append(f'{tex_file}:{idx}: tab indentation found')
        if line.endswith(' '):
            findings.append(f'{tex_file}:{idx}: trailing whitespace found')
    return findings


def audit_tex_source(tex_file: Path, *, require_preamble: bool = True) -> None:
    """Verify source encoding hygiene, reproducible preamble, safety, labels, and citations."""
    raw = tex_file.read_bytes()
    text = raw.decode('utf-8')
    findings = _audit_tex_whitespace(tex_file, raw, text)
    if require_preamble:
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


def _read_pdfinfo_meta(pdf_file: Path, pdfinfo: str) -> dict[str, str]:
    """Read key-value metadata lines from `pdfinfo`."""
    res = subprocess.run(  # noqa: S603 - Fixed pdfinfo check on repo PDF.
        (pdfinfo, str(pdf_file)),
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode:
        if res.stderr.strip():
            print(res.stderr.strip(), file=sys.stderr)
        raise SystemExit(res.returncode)

    meta: dict[str, str] = {}
    for line in res.stdout.splitlines():
        if ':' not in line:
            continue
        key, value = line.split(':', 1)
        meta[key.strip()] = value.strip()
    return meta


def _audit_pdfinfo(pdf_file: Path, pdfinfo: str) -> None:
    """Verify omitted timestamps, title/author presence, and positive page count via `pdfinfo`."""
    meta = _read_pdfinfo_meta(pdf_file, pdfinfo)

    for forbidden_key in ('CreationDate', 'ModDate'):
        if meta.get(forbidden_key):
            print(f'Unexpected {forbidden_key} metadata in {pdf_file}', file=sys.stderr)
            raise SystemExit(1)
    for required_key in ('Title', 'Author'):
        if not meta.get(required_key):
            print(f'Missing {required_key} metadata in {pdf_file}', file=sys.stderr)
            raise SystemExit(1)
    pages_raw = meta.get('Pages', '')
    if not pages_raw.isdigit() or int(pages_raw) < 1:
        print(f'Invalid page count ({pages_raw!r}) in {pdf_file}', file=sys.stderr)
        raise SystemExit(1)


def _audit_pdffonts(pdf_file: Path, pdffonts: str) -> None:
    """Verify every font in `pdf_file` is embedded, subsetted, and not Type 3."""
    res = subprocess.run(  # noqa: S603 - Fixed pdffonts check on repo PDF.
        (pdffonts, str(pdf_file)),
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode:
        if res.stderr.strip():
            print(res.stderr.strip(), file=sys.stderr)
        raise SystemExit(res.returncode)

    lines = res.stdout.splitlines()
    divider_idx = next(
        (idx for idx, line in enumerate(lines) if PDFFONTS_DIVIDER_RE.match(line)), -1
    )
    if divider_idx < 0:
        print(f'Malformed pdffonts output for {pdf_file}', file=sys.stderr)
        raise SystemExit(1)

    spans = [(match.start(), match.end()) for match in re.finditer(r'-+', lines[divider_idx])]
    min_cols = 5
    rows = [line for line in lines[divider_idx + 1 :] if line.strip()]
    if len(spans) < min_cols or not rows:
        print(f'No embedded fonts found in {pdf_file}', file=sys.stderr)
        raise SystemExit(1)

    type_span = spans[1]
    for row in rows:
        font_type = row[type_span[0] : type_span[1]].strip()
        fields = row.split()
        emb, sub = fields[-5], fields[-4]
        if font_type == 'Type 3' or emb != 'yes' or sub != 'yes':
            print(
                f'Font policy violation in {pdf_file}: {row.strip()}',
                file=sys.stderr,
            )
            raise SystemExit(1)


def _read_pdftotext(pdf_file: Path, pdftotext: str) -> str:
    """Extract plain text from `pdf_file` via `pdftotext`."""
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
    return res.stdout


def audit_pdf(pdf_file: Path, poppler: PopplerTools) -> None:
    """Verify PDF header, unresolved markers, metadata invariants, and embedded fonts."""
    if not pdf_file.is_file() or not pdf_file.read_bytes()[:5].startswith(b'%PDF-'):
        print(f'Missing or invalid PDF header in {pdf_file}', file=sys.stderr)
        raise SystemExit(1)
    if poppler.pdftotext is not None and UNRESOLVED_PDF_RE.search(
        _read_pdftotext(pdf_file, poppler.pdftotext)
    ):
        print(f'Unresolved reference marker in {pdf_file}', file=sys.stderr)
        raise SystemExit(1)
    if poppler.pdfinfo is not None:
        _audit_pdfinfo(pdf_file, poppler.pdfinfo)
    if poppler.pdffonts is not None:
        _audit_pdffonts(pdf_file, poppler.pdffonts)


def audit_committed_pdf_freshness(tex_file: Path, pdf_file: Path, poppler: PopplerTools) -> None:
    """Verify the pre-build committed PDF reflects the spec `pdftitle` and Appendix heading."""
    if poppler.pdftotext is None and poppler.pdfinfo is None:
        return
    if not pdf_file.is_file():
        print(f'Missing committed PDF {pdf_file}', file=sys.stderr)
        raise SystemExit(1)
    tex = tex_file.read_text(encoding='utf-8')
    title_match = PDFTITLE_RE.search(tex)
    if title_match is None:
        print(f'Missing pdftitle in {tex_file}', file=sys.stderr)
        raise SystemExit(1)
    title_words = re.sub(r'\s+', ' ', title_match.group(1)).strip()

    if poppler.pdfinfo is not None:
        meta = _read_pdfinfo_meta(pdf_file, poppler.pdfinfo)
        pdf_title = re.sub(r'\s+', ' ', meta.get('Title', '')).strip()
        if pdf_title != title_words:
            print(
                f'Stale committed PDF {pdf_file}; rebuild locally with `botge-dev quality latex`',
                file=sys.stderr,
            )
            raise SystemExit(1)

    if poppler.pdftotext is not None:
        normalized_pdf = re.sub(r'\s+', ' ', _read_pdftotext(pdf_file, poppler.pdftotext))
        if 'Formal Proof Inventory' not in normalized_pdf:
            print(
                f'Stale committed PDF {pdf_file}; rebuild locally with `botge-dev quality latex`',
                file=sys.stderr,
            )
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
    ctx: CheckContext,
    tex_file: Path,
    dirs: tuple[str, str],
    *,
    extra_args: tuple[str, ...] = (),
    jobname: str | None = None,
) -> None:
    """Run an isolated, shell-escape-disabled `latexmk` PDF build and fail with log tail."""
    aux_dir, out_dir = dirs
    job_args = (f'-jobname={jobname}',) if jobname is not None else ()
    log_stem = jobname if jobname is not None else tex_file.stem
    res = subprocess.run(  # noqa: S603 - Fixed latexmk build on repo .tex files.
        (
            ctx.tools['latexmk'],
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
            *job_args,
            *extra_args,
            '-g',
            str(tex_file),
        ),
        cwd=ctx.root,
        env=_latexmk_env(ctx.root),
        stdout=subprocess.DEVNULL,
        check=False,
    )
    if res.returncode:
        print_log_tail(Path(aux_dir) / f'{log_stem}.log')
        raise SystemExit(res.returncode)


def _check_christmas_variant(tex_file: Path, ctx: CheckContext) -> None:
    """Build and audit dark/light Christmas Edition PDFs without staging to docs."""
    dark_tmp, light_tmp = ctx.dirs
    doc_dir = tex_file.parent
    jobname = f'{tex_file.stem}-christmas'
    dark_pdf = doc_dir / f'{jobname}.pdf'
    light_pdf = Path(light_tmp) / f'{jobname}.pdf'

    if ctx.check_fresh:
        audit_committed_pdf_freshness(tex_file, dark_pdf, ctx.poppler)

    _run_latexmk(
        ctx,
        tex_file,
        (dark_tmp, str(doc_dir)),
        extra_args=(r'-usepretex=\def\BotgeChristmasMode{1}',),
        jobname=jobname,
    )
    _run_latexmk(
        ctx,
        tex_file,
        (light_tmp, light_tmp),
        extra_args=(r'-usepretex=\def\BotgeDarkMode{0}\def\BotgeChristmasMode{1}',),
        jobname=jobname,
    )

    audit_log(Path(dark_tmp) / f'{jobname}.log')
    audit_log(Path(light_tmp) / f'{jobname}.log')

    audit_pdf(dark_pdf, ctx.poppler)
    audit_pdf(light_pdf, ctx.poppler)


def _check_one_tex(tex_file: Path, ctx: CheckContext) -> None:
    """Lint, build dark/light PDFs, audit logs/artifacts, and verify PDFs for one `.tex` spec."""
    dark_tmp, light_tmp = ctx.dirs
    doc_dir = tex_file.parent
    stem = tex_file.stem
    dark_pdf = doc_dir / f'{stem}.pdf'
    light_pdf = Path(light_tmp) / f'{stem}.pdf'

    audit_tex_source(tex_file)
    if ctx.check_fresh:
        audit_committed_pdf_freshness(tex_file, dark_pdf, ctx.poppler)

    chktex_res = subprocess.run(  # noqa: S603 - Fixed TeX linter on repo .tex files.
        (ctx.tools['chktex'], '-eall', '-n22', '-n30', '-q', str(tex_file)),
        cwd=ctx.root,
        check=False,
    )
    if chktex_res.returncode:
        raise SystemExit(chktex_res.returncode)

    lacheck_res = subprocess.run(  # noqa: S603 - Fixed TeX linter on repo .tex files.
        (ctx.tools['lacheck'], str(tex_file)),
        cwd=ctx.root,
        capture_output=True,
        text=True,
        check=False,
    )
    lacheck_out = (lacheck_res.stdout + lacheck_res.stderr).strip()
    if lacheck_res.returncode or lacheck_out:
        if lacheck_out:
            print(lacheck_out, file=sys.stderr)
        raise SystemExit(lacheck_res.returncode or 1)

    _run_latexmk(ctx, tex_file, (dark_tmp, str(doc_dir)))
    _run_latexmk(
        ctx,
        tex_file,
        (light_tmp, light_tmp),
        extra_args=(r'-usepretex=\def\BotgeDarkMode{0}',),
    )

    audit_log(Path(dark_tmp) / f'{stem}.log')
    audit_log(Path(light_tmp) / f'{stem}.log')

    audit_pdf(dark_pdf, ctx.poppler)
    audit_pdf(light_pdf, ctx.poppler)
    if ctx.light_out is not None:
        ctx.light_out.mkdir(parents=True, exist_ok=True)
        shutil.copy2(light_pdf, ctx.light_out / f'{stem}-light.pdf')


def select_tex_files(only: Sequence[str]) -> tuple[str, ...]:
    """Select canonical `.tex` entries matching vertical names, stems, or relative paths."""
    if not only:
        return TEX_FILES
    selected: set[str] = set()
    for raw in only:
        token = raw.strip().replace('\\', '/').removeprefix('./')
        matches = [
            rel
            for rel in TEX_FILES
            if token
            in {
                rel,
                Path(rel).parts[0],
                Path(rel).stem,
                Path(rel).stem.removeprefix('botge-'),
            }
        ]
        if not matches:
            valid = sorted(
                {
                    item
                    for rel in TEX_FILES
                    for item in (Path(rel).parts[0], Path(rel).stem.removeprefix('botge-'))
                }
            )
            msg = f'Unknown LaTeX target {raw!r}; expected one of: {", ".join(valid)}.'
            raise SystemExit(msg)
        selected.update(matches)
    return tuple(rel for rel in TEX_FILES if rel in selected)


def check_latex(
    root: Path,
    *,
    light_out: Path | None = None,
    check_fresh: bool = False,
    only: Sequence[str] = (),
    skip_christmas: bool = False,
) -> None:
    """Run static `.tex`/`.sty` audits, ChkTeX, LaCheck, dark/light builds, and PDF audits."""
    selected = select_tex_files(only)
    tools: dict[str, str] = {}
    for tool in ('chktex', 'lacheck', 'latexmk'):
        resolved = shutil.which(tool)
        if resolved is None:
            msg = f'Missing {tool}; install TeX Live before running LaTeX checks.'
            raise SystemExit(msg)
        tools[tool] = resolved

    ci = os.environ.get('CI') == 'true'
    poppler = resolve_poppler(ci=ci)
    audit_tex_source(root / STYLE_FILE, require_preamble=False)
    audit_tex_source(root / CHRISTMAS_STYLE_FILE, require_preamble=False)

    with (
        tempfile.TemporaryDirectory(prefix='botge-latex-') as dark_tmp,
        tempfile.TemporaryDirectory(prefix='botge-latex-light-') as light_tmp,
    ):
        ctx = CheckContext(
            root=root,
            tools=tools,
            poppler=poppler,
            dirs=(dark_tmp, light_tmp),
            light_out=light_out,
            check_fresh=check_fresh or ci,
        )
        for rel in selected:
            tex_file = root / rel
            _check_one_tex(tex_file, ctx)
            if not skip_christmas and rel in CHRISTMAS_TEX_FILES:
                _check_christmas_variant(tex_file, ctx)

        expected_by_dir: dict[Path, list[str]] = {}
        for rel in TEX_FILES:
            tex_path = root / rel
            expected = [f'{tex_path.stem}.pdf', f'{tex_path.stem}.tex']
            if rel in CHRISTMAS_TEX_FILES:
                expected.append(f'{tex_path.stem}-christmas.pdf')
            expected_by_dir.setdefault(tex_path.parent, []).extend(expected)
        selected_dirs = {(root / rel).parent for rel in selected}
        for doc_dir, expected in expected_by_dir.items():
            if doc_dir not in selected_dirs:
                continue
            entries = sorted(entry.name for entry in doc_dir.iterdir())
            if entries != sorted(expected):
                print(
                    f'Unexpected artifacts in {doc_dir}:\n' + '\n'.join(entries),
                    file=sys.stderr,
                )
                raise SystemExit(1)

    print('LaTeX static, ChkTeX, LaCheck, dark/light PDF builds, log, dir, and PDF checks passed.')


def latex_command(
    *,
    light_out: Annotated[
        Path | None,
        cyclopts.Parameter(help='Copy built light-mode PDFs into this directory.'),
    ] = None,
    check_fresh: Annotated[
        bool,
        cyclopts.Parameter(help='Verify committed PDFs match current titles before rebuilding.'),
    ] = False,
    only: Annotated[
        tuple[str, ...],
        cyclopts.Parameter(help='Check only selected vertical(s), stem(s), or `.tex` path(s).'),
    ] = (),
    skip_christmas: Annotated[
        bool,
        cyclopts.Parameter(help='Skip rebuilding Christmas Edition PDF variants.'),
    ] = False,
) -> None:
    """Run static, ChkTeX, LaCheck, dark/light LaTeX builds, log, dir, and PDF audits."""
    check_latex(
        repo_root(),
        light_out=light_out,
        check_fresh=check_fresh,
        only=only,
        skip_christmas=skip_christmas,
    )
