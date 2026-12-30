"""Modular, cached builder for Botge Beamer lecture decks emitting 16:9 `.pptx` files.

Supports multi-vertical discovery (`quantum`, `chemistry`, `analysis`, `analysis2`, `analysis3`,
`theorem`, `robotics`, `orbital`, `pqc`), per-lecture and per-variant (`dark`, `light`,
`christmas`, `all`) parallel builds beside each `.tex` source (or into an optional `--out-dir`),
SHA-256 incremental caching with persistent `latexmk` aux directories, and ECMA-376 structural
auditing via `botge_dev.quality.pptx_ooxml.audit_pptx`.
"""

import concurrent.futures
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import TYPE_CHECKING, Annotated

import cyclopts

from botge_dev.core.paths import repo_root
from botge_dev.quality.pptx_ooxml import (
    PRISM_DARK_THEME,
    PRISM_LIGHT_THEME,
    XMAS_DARK_THEME,
    ThemePalette,
    audit_pptx,
    package_pptx,
)

if TYPE_CHECKING:
    from collections.abc import Sequence

SLIDES_STYLE_FILE = 'docs/latex/botge-slides.sty'
KNOWN_VERTICALS: tuple[str, ...] = (
    'quantum',
    'quantum2',
    'quantum3',
    'chemistry',
    'analysis',
    'analysis2',
    'analysis3',
    'theorem',
    'robotics',
    'orbital',
    'pqc',
)

LOG_FINDING_RE = re.compile(r'(warning|overfull|underfull|error|undefined|multiply)', re.IGNORECASE)
LOG_ALLOWED_RE = re.compile(
    r'(file:line:error|warning about old commands|Package nag Info|infwarerr'
    r'|Package epstopdf Warning: Shell escape feature is not enabled\.'
    r'|Class beamer Warning: Option)'
)
PDFFONTS_DIVIDER_RE = re.compile(r'^-{3,}(?:\s+-{3,})+\s*$')
SHELL_ESCAPE_RE = re.compile(r'\\write18\b|\\(?:input|openin|openout)\s*\{\s*\|')

FRAME_BEGIN_RE = re.compile(r'\\begin\{frame\}(?:\[[^\]]*\])?(?:\{[^}]*\})?(?:\{[^}]*\})?')
FRAME_END = r'\end{frame}'
BOTGENOTE_CMD = r'\botgenote{'
LECTURE_NUM_RE = re.compile(r'^lecture-(\d+)-')
MIN_PDFFONTS_COLS = 5
VARIANT_NAMES = ('dark', 'light', 'christmas')


@dataclass(frozen=True, slots=True)
class VariantSpec:
    """Visual build variant, filename suffix, and matching OOXML palette."""

    name: str
    filename_suffix: str
    dark_mode: bool
    christmas_mode: bool
    palette: ThemePalette
    cover_icon: str


VARIANTS: dict[str, VariantSpec] = {
    'dark': VariantSpec(
        name='dark',
        filename_suffix='',
        dark_mode=True,
        christmas_mode=False,
        palette=PRISM_DARK_THEME,
        cover_icon='assets/botge-icon.png',
    ),
    'light': VariantSpec(
        name='light',
        filename_suffix='-light',
        dark_mode=False,
        christmas_mode=False,
        palette=PRISM_LIGHT_THEME,
        cover_icon='assets/botge-icon.png',
    ),
    'christmas': VariantSpec(
        name='christmas',
        filename_suffix='-christmas',
        dark_mode=True,
        christmas_mode=True,
        palette=XMAS_DARK_THEME,
        cover_icon='assets/botge-icon-christmas.jpeg',
    ),
}


@dataclass(frozen=True, slots=True)
class Tools:
    """Resolved external CLI executables."""

    chktex: str
    lacheck: str
    latexmk: str
    pdftoppm: str
    pdfinfo: str | None
    pdffonts: str | None


@dataclass(frozen=True, slots=True)
class BuildTask:
    """One `(vertical, lecture, variant)` build unit."""

    vertical: str
    tex_file: Path
    variant: VariantSpec
    notes: tuple[str, ...]
    title: str


@dataclass(frozen=True, slots=True)
class BuildConfig:
    """Shared execution options passed to worker tasks."""

    root: Path
    dpi: int
    force: bool
    keep_pdf: bool
    tools: Tools
    out_dir: Path | None = None
    cache_dir: Path | None = None


def discover_lecture_verticals(root: Path) -> tuple[str, ...]:
    """Return canonical verticals that contain at least one `lecture-*.tex` source."""
    return tuple(
        vertical
        for vertical in KNOWN_VERTICALS
        if (lectures_dir := root / vertical / 'lectures').is_dir()
        and any(lectures_dir.glob('lecture-*.tex'))
    )


def select_verticals(only: Sequence[str], root: Path) -> list[str]:
    """Select active lecture verticals, validating requested names in canonical order."""
    active = discover_lecture_verticals(root)
    if not active:
        msg = f'No lecture .tex files found under any known vertical in {root}.'
        raise SystemExit(msg)
    if not only:
        return list(active)

    active_set = set(active)
    known_set = set(KNOWN_VERTICALS)
    requested: set[str] = set()
    for raw in only:
        token = raw.strip().lower()
        if token not in known_set:
            msg = f'Unknown lecture vertical {raw!r}; known: {", ".join(KNOWN_VERTICALS)}.'
            raise SystemExit(msg)
        if token not in active_set:
            msg = (
                f'Vertical {raw!r} has no lecture .tex files under {token}/lectures/; '
                f'active: {", ".join(active)}.'
            )
            raise SystemExit(msg)
        requested.add(token)
    return [vertical for vertical in KNOWN_VERTICALS if vertical in requested]


def resolve_output_paths(
    vertical: str,
    tex_file: Path,
    variant: VariantSpec,
    *,
    out_dir: Path | None = None,
) -> tuple[Path, Path, str]:
    """Return `(pptx_path, pdf_path, display_label)` for one lecture and variant."""
    filename_stem = f'{tex_file.stem}{variant.filename_suffix}'
    if out_dir is None:
        base_dir = tex_file.parent
        label = f'{vertical}/lectures/{filename_stem}.pptx'
    else:
        base_dir = out_dir / vertical
        label = f'{vertical}/{filename_stem}.pptx'
    return base_dir / f'{filename_stem}.pptx', base_dir / f'{filename_stem}.pdf', label


def _cache_base_for(task: BuildTask, config: BuildConfig) -> Path:
    """Return the `.build-cache` root directory for `task`."""
    if config.cache_dir is not None:
        return config.cache_dir / task.vertical
    return task.tex_file.parent / '.build-cache'


def resolve_tools() -> Tools:
    """Locate required TeX/Poppler tools on `PATH`."""
    required = ('chktex', 'lacheck', 'latexmk', 'pdftoppm')
    resolved: dict[str, str] = {}
    for name in required:
        found = shutil.which(name)
        if found is None:
            msg = f'Missing required executable {name!r} on PATH.'
            raise SystemExit(msg)
        resolved[name] = found
    return Tools(
        chktex=resolved['chktex'],
        lacheck=resolved['lacheck'],
        latexmk=resolved['latexmk'],
        pdftoppm=resolved['pdftoppm'],
        pdfinfo=shutil.which('pdfinfo'),
        pdffonts=shutil.which('pdffonts'),
    )


def _strip_tex_comments(text: str) -> str:
    """Strip unescaped LaTeX `%` comments from each line."""
    return '\n'.join(re.sub(r'(?<!\\)%.*', '', line) for line in text.splitlines())


def audit_tex_source(tex_file: Path) -> None:
    """Check LF endings, absence of tabs/trailing spaces, and no shell-escape primitives."""
    raw = tex_file.read_bytes()
    text = raw.decode('utf-8')
    findings: list[str] = []
    if b'\r' in raw:
        findings.append(f'{tex_file}: CRLF line endings found')
    for idx, line in enumerate(text.splitlines(), start=1):
        if '\t' in line:
            findings.append(f'{tex_file}:{idx}: tab indentation found')
        if line.endswith(' '):
            findings.append(f'{tex_file}:{idx}: trailing whitespace found')
    if SHELL_ESCAPE_RE.search(_strip_tex_comments(text)):
        findings.append(f'{tex_file}: shell-escape primitive forbidden')
    if findings:
        print('\n'.join(findings), file=sys.stderr)
        raise SystemExit(1)


def _extract_braced(text: str, open_brace_idx: int) -> tuple[str, int]:
    """Return content inside `{...}` starting at `open_brace_idx` and the index after `}`."""
    depth = 0
    pos = open_brace_idx
    length = len(text)
    while pos < length:
        char = text[pos]
        if char == '\\' and pos + 1 < length:
            pos += 2
            continue
        if char == '{':
            depth += 1
        elif char == '}':
            depth -= 1
            if depth == 0:
                return text[open_brace_idx + 1 : pos], pos + 1
        pos += 1
    msg = f'Unbalanced braces starting at offset {open_brace_idx}.'
    raise ValueError(msg)


def _normalize_note(raw: str) -> str:
    """Convert light LaTeX escapes inside a speaker note into clean plain text."""
    text = raw.replace(r'\_', '_').replace(r'\&', '&').replace(r'\%', '%').replace(r'\#', '#')
    text = text.replace(r'\,', ' ').replace('---', '\u2014').replace('--', '\u2013')
    text = re.sub(r'\\(?:textemdash|emdash)\{\}', '\u2014', text)
    text = re.sub(r'\\(?:textendash|endash)\{\}', '\u2013', text)
    return re.sub(r'\s+', ' ', text).strip()


def extract_frame_notes(tex_file: Path) -> list[str]:
    """Extract one normalized speaker-note string per Beamer `frame` environment."""
    stripped = _strip_tex_comments(tex_file.read_text(encoding='utf-8'))
    notes: list[str] = []
    cursor = 0
    while True:
        match = FRAME_BEGIN_RE.search(stripped, cursor)
        if match is None:
            break
        end_idx = stripped.find(FRAME_END, match.end())
        if end_idx < 0:
            msg = f'{tex_file}: unmatched \\begin{{frame}} near offset {match.start()}'
            raise ValueError(msg)
        body = stripped[match.end() : end_idx]
        frame_notes: list[str] = []
        search_pos = 0
        while True:
            note_idx = body.find(BOTGENOTE_CMD, search_pos)
            if note_idx < 0:
                break
            open_idx = note_idx + len(BOTGENOTE_CMD) - 1
            content, after_idx = _extract_braced(body, open_idx)
            cleaned = _normalize_note(content)
            if cleaned:
                frame_notes.append(cleaned)
            search_pos = after_idx
        notes.append('\n\n'.join(frame_notes))
        cursor = end_idx + len(FRAME_END)
    return notes


def extract_pdftitle(tex_file: Path) -> str:
    """Read `pdftitle` from `hypersetup`, falling back to the lecture stem."""
    match = re.search(r'pdftitle=\{([^}]+)\}', tex_file.read_text(encoding='utf-8'))
    return match.group(1).strip() if match else tex_file.stem


def _match_lecture_token(
    token: str,
    available: Sequence[tuple[str, Path]],
    by_num: dict[str, list[tuple[str, Path]]],
    by_stem: dict[str, list[tuple[str, Path]]],
) -> list[tuple[str, Path]]:
    """Resolve one selector token (`<v>/<num|stem>`, `<num>`, `<stem>`, or path)."""
    normalized = token.replace('\\', '/').removeprefix('./')
    if '/' in normalized:
        prefix, rest = normalized.split('/', 1)
        scoped = [pair for pair in available if pair[0] == prefix]
        if scoped:
            if rest.isdigit():
                num_key = str(int(rest))
                return [
                    pair
                    for pair in scoped
                    if (m := LECTURE_NUM_RE.match(pair[1].stem)) is not None
                    and str(int(m.group(1))) == num_key
                ]
            return [pair for pair in scoped if pair[1].stem == rest]
    if normalized.isdigit():
        return by_num.get(str(int(normalized)), [])
    if normalized in by_stem:
        return by_stem[normalized]
    path = Path(token)
    if path.is_file():
        resolved = path.resolve()
        for vertical, candidate in available:
            if candidate.resolve() == resolved:
                return [(vertical, candidate)]
    return []


def resolve_lectures(
    selectors: Sequence[str],
    root: Path,
    verticals: Sequence[str],
) -> list[tuple[str, Path]]:
    """Resolve lecture selectors into ordered `(vertical, tex_path)` pairs."""
    available: list[tuple[str, Path]] = []
    by_num: dict[str, list[tuple[str, Path]]] = {}
    by_stem: dict[str, list[tuple[str, Path]]] = {}
    for vertical in verticals:
        for path in sorted((root / vertical / 'lectures').glob('lecture-*.tex')):
            pair = (vertical, path)
            available.append(pair)
            by_stem.setdefault(path.stem, []).append(pair)
            match = LECTURE_NUM_RE.match(path.stem)
            if match:
                by_num.setdefault(str(int(match.group(1))), []).append(pair)

    if not selectors or 'all' in [item.strip().lower() for item in selectors]:
        return available

    selected: list[tuple[str, Path]] = []
    seen: set[tuple[str, Path]] = set()
    for raw in selectors:
        token = raw.strip()
        matches = _match_lecture_token(token, available, by_num, by_stem)
        if not matches:
            choices = ', '.join(f'{v}/{p.stem}' for v, p in available)
            msg = f'Unknown lecture selector {raw!r}. Available: {choices}'
            raise SystemExit(msg)
        for pair in matches:
            if pair not in seen:
                seen.add(pair)
                selected.append(pair)
    return selected


def resolve_variants(selectors: Sequence[str]) -> list[VariantSpec]:
    """Resolve variant selectors (`dark`, `light`, `christmas`, `all`) in canonical order."""
    if not selectors:
        return [VARIANTS['dark']]
    lowered = [item.strip().lower() for item in selectors]
    unknown = [item for item in lowered if item not in (*VARIANT_NAMES, 'all')]
    if unknown:
        msg = (
            f'Unknown variant(s): {", ".join(unknown)}; '
            f'expected one of: {", ".join((*VARIANT_NAMES, "all"))}.'
        )
        raise SystemExit(msg)
    chosen = set(VARIANT_NAMES) if 'all' in lowered else set(lowered)
    return [VARIANTS[name] for name in VARIANT_NAMES if name in chosen]


def compute_build_hash(task: BuildTask, config: BuildConfig) -> str:
    """Compute a SHA-256 fingerprint over all inputs affecting `(vertical, lecture, variant)`."""
    digest = hashlib.sha256()
    digest.update(f'{task.vertical}|{task.variant.name}'.encode())
    digest.update(f'|dpi={config.dpi}|keep_pdf={config.keep_pdf}|'.encode())
    module_path = Path(__file__).resolve()
    input_paths = (
        task.tex_file,
        config.root / SLIDES_STYLE_FILE,
        config.root / task.variant.cover_icon,
        module_path,
        module_path.with_name('pptx_ooxml.py'),
    )
    for path in input_paths:
        digest.update(path.name.encode('utf-8'))
        digest.update(b'\0')
        if path.is_file():
            digest.update(path.read_bytes())
        digest.update(b'\0')
    return digest.hexdigest()


def _latexmk_env(root: Path) -> dict[str, str]:
    """Build an isolated TeX environment with `docs/latex` on `TEXINPUTS`."""
    sty_dir = str(root / 'docs' / 'latex')
    existing = os.environ.get('TEXINPUTS')
    texinputs = f'{sty_dir}{os.pathsep}{existing}' if existing else f'{sty_dir}{os.pathsep}'
    return {**os.environ, 'TEXINPUTS': texinputs, 'shell_escape': 'f', 'openout_any': 'p'}


def audit_log(log_file: Path) -> None:
    """Require `nag` confirmation and fail on unexpected LaTeX warnings or errors."""
    content = log_file.read_text(encoding='utf-8', errors='replace')
    if 'No complaints by nag.' not in content:
        msg = f'Expected nag confirmation in {log_file}.'
        raise SystemExit(msg)
    findings = [
        line
        for line in content.splitlines()
        if LOG_FINDING_RE.search(line) and not LOG_ALLOWED_RE.search(line)
    ]
    if findings:
        print(f'--- {log_file.name} findings ---', file=sys.stderr)
        print('\n'.join(findings), file=sys.stderr)
        raise SystemExit(1)


def _audit_pdfinfo(pdf_file: Path, pdfinfo: str) -> int:
    """Verify omitted timestamps, required metadata, and return page count."""
    res = subprocess.run(  # noqa: S603 - Fixed pdfinfo audit on built deck.
        (pdfinfo, str(pdf_file)),
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode:
        raise SystemExit(res.stderr.strip() or res.returncode)
    meta: dict[str, str] = {}
    for line in res.stdout.splitlines():
        if ':' in line:
            key, value = line.split(':', 1)
            meta[key.strip()] = value.strip()
    for forbidden in ('CreationDate', 'ModDate'):
        if meta.get(forbidden):
            msg = f'Unexpected {forbidden} metadata in {pdf_file}'
            raise SystemExit(msg)
    for required in ('Title', 'Author'):
        if not meta.get(required):
            msg = f'Missing {required} metadata in {pdf_file}'
            raise SystemExit(msg)
    pages_raw = meta.get('Pages', '')
    if not pages_raw.isdigit() or int(pages_raw) < 1:
        msg = f'Invalid page count ({pages_raw!r}) in {pdf_file}'
        raise SystemExit(msg)
    return int(pages_raw)


def _audit_pdffonts(pdf_file: Path, pdffonts: str) -> None:
    """Verify every font in `pdf_file` is embedded, subsetted, and not Type 3."""
    res = subprocess.run(  # noqa: S603 - Fixed pdffonts audit on built deck.
        (pdffonts, str(pdf_file)),
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode:
        raise SystemExit(res.stderr.strip() or res.returncode)
    lines = res.stdout.splitlines()
    divider_idx = next(
        (idx for idx, line in enumerate(lines) if PDFFONTS_DIVIDER_RE.match(line)), -1
    )
    if divider_idx < 0:
        msg = f'Malformed pdffonts output for {pdf_file}'
        raise SystemExit(msg)
    spans = [(m.start(), m.end()) for m in re.finditer(r'-+', lines[divider_idx])]
    rows = [line for line in lines[divider_idx + 1 :] if line.strip()]
    if len(spans) < MIN_PDFFONTS_COLS or not rows:
        msg = f'No embedded fonts found in {pdf_file}'
        raise SystemExit(msg)
    type_span = spans[1]
    for row in rows:
        font_type = row[type_span[0] : type_span[1]].strip()
        fields = row.split()
        emb, sub = fields[-5], fields[-4]
        if font_type == 'Type 3' or emb != 'yes' or sub != 'yes':
            msg = f'Font policy violation in {pdf_file}: {row.strip()}'
            raise SystemExit(msg)


def audit_pdf(pdf_file: Path, tools: Tools) -> int:
    """Check PDF header, omitted timestamps, embedded non-Type-3 fonts, and return page count."""
    if not pdf_file.is_file() or not pdf_file.read_bytes()[:5].startswith(b'%PDF-'):
        msg = f'Invalid PDF output: {pdf_file}'
        raise SystemExit(msg)
    pages = _audit_pdfinfo(pdf_file, tools.pdfinfo) if tools.pdfinfo is not None else 0
    if tools.pdffonts is not None:
        _audit_pdffonts(pdf_file, tools.pdffonts)
    return pages


def lint_tex(tex_file: Path, root: Path, tools: Tools) -> None:
    """Run static hygiene, ChkTeX, and LaCheck checks on one lecture source."""
    audit_tex_source(tex_file)
    chktex = subprocess.run(  # noqa: S603 - Fixed chktex invocation on lecture .tex.
        (tools.chktex, '-eall', '-n22', '-n30', '-q', str(tex_file)),
        cwd=root,
        check=False,
    )
    if chktex.returncode:
        raise SystemExit(chktex.returncode)
    lacheck = subprocess.run(  # noqa: S603 - Fixed lacheck invocation on lecture .tex.
        (tools.lacheck, str(tex_file)),
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
    )
    out = (lacheck.stdout + lacheck.stderr).strip()
    if lacheck.returncode or out:
        if out:
            print(out, file=sys.stderr)
        raise SystemExit(lacheck.returncode or 1)


def compile_pdf(
    task: BuildTask,
    config: BuildConfig,
    pdf_out_dir: Path,
) -> tuple[Path, int]:
    """Compile one `(vertical, lecture, variant)` using a persistent incremental aux dir."""
    jobname = f'{task.tex_file.stem}{task.variant.filename_suffix}'
    aux_dir = _cache_base_for(task, config) / 'aux' / task.variant.name / task.tex_file.stem
    if config.force and aux_dir.exists():
        shutil.rmtree(aux_dir)
    aux_dir.mkdir(parents=True, exist_ok=True)
    pdf_out_dir.mkdir(parents=True, exist_ok=True)

    dark_flag = '1' if task.variant.dark_mode else '0'
    xmas_flag = '1' if task.variant.christmas_mode else '0'
    pretex = rf'-usepretex=\def\BotgeDarkMode{{{dark_flag}}}\def\BotgeChristmasMode{{{xmas_flag}}}'
    cmd = [
        config.tools.latexmk,
        '-norc',
        '-no-shell-escape',
        '-pdf',
        '-emulate-aux-dir',
        f'-auxdir={aux_dir}',
        f'-outdir={pdf_out_dir}',
        '-interaction=nonstopmode',
        '-halt-on-error',
        '-file-line-error',
        '-synctex=0',
        f'-jobname={jobname}',
        pretex,
    ]
    if config.force:
        cmd.append('-g')
    cmd.append(str(task.tex_file))

    res = subprocess.run(  # noqa: S603 - Fixed latexmk build on repo lecture .tex.
        tuple(cmd),
        cwd=config.root,
        env=_latexmk_env(config.root),
        stdout=subprocess.DEVNULL,
        check=False,
    )
    log_file = aux_dir / f'{jobname}.log'
    if res.returncode:
        if log_file.is_file():
            tail = log_file.read_text(encoding='utf-8', errors='replace').splitlines()[-60:]
            print(f'--- {log_file.name} (tail) ---', file=sys.stderr)
            print('\n'.join(tail), file=sys.stderr)
        raise SystemExit(res.returncode)
    audit_log(log_file)
    pdf_path = pdf_out_dir / f'{jobname}.pdf'
    pages = audit_pdf(pdf_path, config.tools)
    return pdf_path, pages


def _rasterize_pdf(pdf_path: Path, tmp_dir: Path, *, dpi: int, pdftoppm: str) -> list[Path]:
    """Rasterize `pdf_path` pages into sorted PNG paths inside `tmp_dir`."""
    prefix = tmp_dir / 'page'
    res = subprocess.run(  # noqa: S603 - Fixed pdftoppm render on built deck PDF.
        (pdftoppm, '-png', '-r', str(dpi), str(pdf_path), str(prefix)),
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode:
        raise SystemExit(res.stderr.strip() or res.returncode)
    pngs = sorted(tmp_dir.glob('page-*.png'))
    if not pngs:
        msg = f'pdftoppm produced no images for {pdf_path}'
        raise SystemExit(msg)
    return pngs


def build_one(task: BuildTask, config: BuildConfig) -> str:
    """Build (or reuse from cache) one `(vertical, lecture, variant)` `.pptx` and audit it."""
    pptx_path, pdf_keep_path, rel_out = resolve_output_paths(
        task.vertical, task.tex_file, task.variant, out_dir=config.out_dir
    )
    stamp_path = (
        _cache_base_for(task, config) / 'stamps' / task.variant.name / f'{task.tex_file.stem}.json'
    )

    build_hash = compute_build_hash(task, config)
    if not config.force and pptx_path.is_file() and stamp_path.is_file():
        stamp: dict[str, object] = json.loads(stamp_path.read_text(encoding='utf-8'))
        pdf_ok = (not config.keep_pdf) or pdf_keep_path.is_file()
        if stamp.get('hash') == build_hash and pdf_ok and not audit_pptx(pptx_path):
            return f'Cached {rel_out}'

    with (
        tempfile.TemporaryDirectory(prefix='botge-pdf-') as pdf_tmp,
        tempfile.TemporaryDirectory(prefix='botge-png-') as png_tmp,
    ):
        pdf_out_dir = pdf_keep_path.parent if config.keep_pdf else Path(pdf_tmp)
        pdf_path, pages = compile_pdf(task, config, pdf_out_dir)
        pngs = _rasterize_pdf(
            pdf_path, Path(png_tmp), dpi=config.dpi, pdftoppm=config.tools.pdftoppm
        )
        package_pptx(pngs, task.notes, pptx_path, task.variant.palette, title=task.title)

    findings = audit_pptx(pptx_path)
    if findings:
        print(f'OOXML audit failed for {rel_out}:\n' + '\n'.join(findings), file=sys.stderr)
        raise SystemExit(1)

    stamp_path.parent.mkdir(parents=True, exist_ok=True)
    stamp_path.write_text(
        json.dumps({'hash': build_hash, 'pages': pages}, indent=2) + '\n',
        encoding='utf-8',
    )
    return f'Built {rel_out} ({pages} slides + presenter notes)'


def audit_lectures(
    targets: Sequence[tuple[str, Path]],
    variants: Sequence[VariantSpec],
    *,
    out_dir: Path | None = None,
) -> int:
    """Audit every expected `.pptx` for the selected `(vertical, lecture)` and variant pairs."""
    if not targets:
        print('No lecture targets selected for audit.', file=sys.stderr)
        return 1
    failed = False
    for vertical, tex_file in targets:
        for spec in variants:
            pptx_path, _, label = resolve_output_paths(vertical, tex_file, spec, out_dir=out_dir)
            findings = audit_pptx(pptx_path)
            if findings:
                failed = True
                details = '\n'.join(f'  - {item}' for item in findings)
                print(f'FAIL {label}:\n{details}', file=sys.stderr)
            else:
                print(f'PASS {label}')
    return 1 if failed else 0


def run_lectures(  # noqa: PLR0913 - Mirrors the lecture CLI options.
    root: Path,
    *,
    only: Sequence[str] = (),
    lecture: Sequence[str] = (),
    variant: Sequence[str] = (),
    out_dir: Path | None = None,
    dpi: int = 200,
    jobs: int = 0,
    force: bool = False,
    keep_pdf: bool = False,
    audit: bool = False,
) -> int:
    """Run static style audit, lecture lint, cached parallel builds, or PPTX audit."""
    resolved_out_dir = out_dir.resolve() if out_dir is not None else None
    verticals = select_verticals(only, root)
    targets = resolve_lectures(lecture, root, verticals)
    variants = resolve_variants(variant)
    if audit:
        return audit_lectures(targets, variants, out_dir=resolved_out_dir)

    audit_tex_source(root / SLIDES_STYLE_FILE)
    tools = resolve_tools()

    tasks: list[BuildTask] = []
    for vertical, tex_file in targets:
        lint_tex(tex_file, root, tools)
        notes = tuple(extract_frame_notes(tex_file))
        title = extract_pdftitle(tex_file)
        tasks.extend(
            BuildTask(
                vertical=vertical,
                tex_file=tex_file,
                variant=spec,
                notes=notes,
                title=title,
            )
            for spec in variants
        )

    config = BuildConfig(
        root=root,
        dpi=dpi,
        force=force,
        keep_pdf=keep_pdf,
        tools=tools,
        out_dir=resolved_out_dir,
    )
    max_workers = jobs if jobs > 0 else min(len(tasks), max(1, (os.cpu_count() or 4) // 2))
    if max_workers == 1 or len(tasks) == 1:
        for task in tasks:
            print(build_one(task, config))
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as pool:
            for line in pool.map(build_one, tasks, [config] * len(tasks)):
                print(line)
    return 0


def lectures_command(  # noqa: PLR0913 - CLI flags mirror lecture build controls.
    *,
    only: Annotated[
        tuple[str, ...],
        cyclopts.Parameter(
            help='Select vertical(s) (e.g. `analysis3`, `analysis2`, `quantum`).',
        ),
    ] = (),
    lecture: Annotated[
        tuple[str, ...],
        cyclopts.Parameter(
            name=('--lecture', '-l'),
            help='Lecture selector (e.g. 1, 01, analysis3/14, stem, path, or all).',
        ),
    ] = (),
    variant: Annotated[
        tuple[str, ...],
        cyclopts.Parameter(
            name=('--variant', '-v'),
            help='Variant selector: dark, light, christmas, or all (default: dark).',
        ),
    ] = (),
    out_dir: Annotated[
        Path | None,
        cyclopts.Parameter(
            help='Optional output root (`<out-dir>/<vertical>/`); defaults to beside `.tex`.',
        ),
    ] = None,
    dpi: Annotated[
        int,
        cyclopts.Parameter(help='Rasterization DPI for slide PNGs.'),
    ] = 200,
    jobs: Annotated[
        int,
        cyclopts.Parameter(help='Parallel worker count (0 = auto based on CPU cores).'),
    ] = 0,
    force: Annotated[
        bool,
        cyclopts.Parameter(help='Ignore build cache and force rebuild.'),
    ] = False,
    keep_pdf: Annotated[
        bool,
        cyclopts.Parameter(help='Also write intermediate PDFs next to each `.pptx`.'),
    ] = False,
    audit: Annotated[
        bool,
        cyclopts.Parameter(help='Audit expected `.pptx` decks without rebuilding.'),
    ] = False,
) -> None:
    """Lint, build, and audit Beamer lecture PPTX decks across verticals (dark by default)."""
    code = run_lectures(
        repo_root(),
        only=only,
        lecture=lecture,
        variant=variant,
        out_dir=out_dir,
        dpi=dpi,
        jobs=jobs,
        force=force,
        keep_pdf=keep_pdf,
        audit=audit,
    )
    if code:
        raise SystemExit(code)
