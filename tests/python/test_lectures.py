"""Unit tests for `botge_dev.quality.pptx_ooxml` and `botge_dev.quality.lectures`."""

import json
import subprocess
import zipfile
from collections.abc import Callable
from pathlib import Path
from unittest.mock import patch

import pytest
from botge_dev.quality import lectures, pptx_ooxml

MINIMAL_PNG = pptx_ooxml.PNG_SIGNATURE + b'\x00\x00\x00\rIHDR\x00\x00\x00\x01\x00\x00\x00\x01'


def _make_pngs(tmp_path: Path, count: int) -> list[Path]:
    paths: list[Path] = []
    for idx in range(1, count + 1):
        path = tmp_path / f'slide-{idx}.png'
        path.write_bytes(MINIMAL_PNG)
        paths.append(path)
    return paths


def _rewrite_zip(src: Path, dst: Path, mutate: Callable[[dict[str, bytes]], object]) -> Path:
    with zipfile.ZipFile(src) as zf:
        entries = {name: zf.read(name) for name in zf.namelist()}
    mutate(entries)
    with zipfile.ZipFile(dst, 'w') as zf:
        for name, data in entries.items():
            zf.writestr(name, data)
    return dst


def _fake_tools(
    pdfinfo: str | None = '/usr/bin/pdfinfo', pdffonts: str | None = '/usr/bin/pdffonts'
) -> lectures.Tools:
    return lectures.Tools(
        chktex='/usr/bin/chktex',
        lacheck='/usr/bin/lacheck',
        latexmk='/usr/bin/latexmk',
        pdftoppm='/usr/bin/pdftoppm',
        pdfinfo=pdfinfo,
        pdffonts=pdffonts,
    )


def _seed_workspace(tmp_path: Path) -> tuple[Path, Path, Path]:
    root = tmp_path / 'repo'
    sty = root / 'docs' / 'latex' / 'botge-slides.sty'
    sty.parent.mkdir(parents=True)
    sty.write_text('\\ProvidesPackage{botge-slides}\n', encoding='utf-8')
    assets = root / 'assets'
    assets.mkdir()
    (assets / 'botge-icon.png').write_bytes(MINIMAL_PNG)
    (assets / 'botge-icon-christmas.jpeg').write_bytes(b'\xff\xd8\xff\xe0')
    lectures_dir = root / 'analysis3' / 'lectures'
    lectures_dir.mkdir(parents=True)
    lec1 = lectures_dir / 'lecture-01-intro.tex'
    lec1.write_text(
        '\\hypersetup{pdftitle={Intro Deck}}\n'
        '\\begin{frame}{Title}\n'
        'Body\n'
        '\\botgenote{First note \\& escape \\_ ok --- fine -- yeah \\, end.}\n'
        '\\end{frame}\n',
        encoding='utf-8',
    )
    lec14 = lectures_dir / 'lecture-14-lookout.tex'
    lec14.write_text(
        '\\begin{frame}[plain]{Lookout}\n'
        '\\botgenote{Lookout note \\textemdash{} great \\textendash{} work.}\n'
        '\\end{frame}\n',
        encoding='utf-8',
    )
    return root, lectures_dir, lec1


def _seed_multi_vertical(tmp_path: Path) -> tuple[Path, Path, Path]:
    root, _, lec1 = _seed_workspace(tmp_path)
    a2_dir = root / 'analysis2' / 'lectures'
    a2_dir.mkdir(parents=True)
    a2_lec1 = a2_dir / 'lecture-01-hodge.tex'
    a2_lec1.write_text(
        '\\begin{frame}{Hodge}\n\\botgenote{Hodge note.}\n\\end{frame}\n',
        encoding='utf-8',
    )
    # Empty directory without lecture-*.tex should not be discovered as active.
    (root / 'quantum' / 'lectures').mkdir(parents=True)
    return root, lec1, a2_lec1


@pytest.mark.parametrize(
    'palette',
    [pptx_ooxml.PRISM_DARK_THEME, pptx_ooxml.PRISM_LIGHT_THEME, pptx_ooxml.XMAS_DARK_THEME],
)
def test_package_and_audit_valid_palettes(tmp_path: Path, palette: pptx_ooxml.ThemePalette) -> None:
    """Valid packages across all three palettes pass `audit_pptx` cleanly."""
    pngs = _make_pngs(tmp_path, 2)
    notes = ['Para 1 <tag> & "quote"\n\nPara 2', 'Second slide note']
    out = tmp_path / 'deck.pptx'
    pptx_ooxml.package_pptx(pngs, notes, out, palette, title='Test & <Deck>')
    assert pptx_ooxml.audit_pptx(out) == []

    with zipfile.ZipFile(out) as zf:
        names = set(zf.namelist())
        assert 'ppt/theme/theme1.xml' in names
        assert 'ppt/theme/theme2.xml' in names
        assert 'ppt/viewProps.xml' not in names
        assert 'docProps/core.xml' in names
        assert 'docProps/app.xml' in names


def test_package_pptx_validation_errors(tmp_path: Path) -> None:
    """Empty PNG lists and count mismatches raise `ValueError`."""
    out = tmp_path / 'bad.pptx'
    with pytest.raises(ValueError, match='No slide PNG'):
        pptx_ooxml.package_pptx([], [], out, pptx_ooxml.PRISM_DARK_THEME, title='X')
    with pytest.raises(ValueError, match='Slide count mismatch'):
        pptx_ooxml.package_pptx(
            _make_pngs(tmp_path, 2), ['only one'], out, pptx_ooxml.PRISM_DARK_THEME, title='X'
        )


def test_audit_pptx_detects_structural_errors(tmp_path: Path) -> None:
    """`audit_pptx` catches broken archives, bad XML, broken rels, themes, and notes."""
    missing = tmp_path / 'missing.pptx'
    assert 'Missing PPTX' in pptx_ooxml.audit_pptx(missing)[0]

    bad_zip = tmp_path / 'corrupt.pptx'
    bad_zip.write_bytes(b'not-a-zip')
    assert 'invalid ZIP' in pptx_ooxml.audit_pptx(bad_zip)[0]

    valid = tmp_path / 'valid.pptx'
    pptx_ooxml.package_pptx(
        _make_pngs(tmp_path, 1),
        ['Speaker note'],
        valid,
        pptx_ooxml.PRISM_DARK_THEME,
        title='Valid',
    )

    no_root = _rewrite_zip(valid, tmp_path / 'no-root.pptx', lambda e: e.pop('docProps/core.xml'))
    assert any('missing required root part' in f for f in pptx_ooxml.audit_pptx(no_root))

    def corrupt_xml(e: dict[str, bytes]) -> None:
        e['ppt/presProps.xml'] = b'<broken'

    assert any(
        'invalid XML' in f
        for f in pptx_ooxml.audit_pptx(_rewrite_zip(valid, tmp_path / 'badxml.pptx', corrupt_xml))
    )

    def dup_rel_and_broken_target(e: dict[str, bytes]) -> None:
        e['ppt/slides/_rels/slide1.xml.rels'] = (
            b'<?xml version="1.0" encoding="UTF-8"?>'
            b'<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
            b'<Relationship Id="rId1" Type="x" Target="../missing.xml"/>'
            b'<Relationship Id="rId1" Type="y" Target="../media/slide1.png"/>'
            b'</Relationships>'
        )

    findings = pptx_ooxml.audit_pptx(
        _rewrite_zip(valid, tmp_path / 'badrel.pptx', dup_rel_and_broken_target)
    )
    assert any('duplicate relationship Id' in f for f in findings)
    assert any('broken target' in f for f in findings)

    def orphan_and_ct(e: dict[str, bytes]) -> None:
        e['ppt/orphan.xml'] = b'<x/>'
        e['[Content_Types].xml'] = e['[Content_Types].xml'].replace(
            b'/ppt/presProps.xml', b'/ppt/dangling.xml'
        )

    findings = pptx_ooxml.audit_pptx(_rewrite_zip(valid, tmp_path / 'orphan.pptx', orphan_and_ct))
    assert any('orphaned package part' in f for f in findings)
    assert any('missing override' in f for f in findings)
    assert any('dangling override' in f for f in findings)

    def drop_ct(e: dict[str, bytes]) -> None:
        e['[Content_Types].xml'] = b'<bad'

    assert any(
        'Missing [Content_Types].xml' in f
        for f in pptx_ooxml.audit_pptx(_rewrite_zip(valid, tmp_path / 'noct.pptx', drop_ct))
    )


def test_audit_pptx_detects_presentation_theme_master_and_slide_errors(tmp_path: Path) -> None:
    """`audit_pptx` validates presentation order, theme lists, masters, PNGs, and notes."""
    valid = tmp_path / 'valid.pptx'
    pptx_ooxml.package_pptx(
        _make_pngs(tmp_path, 1),
        ['Note text'],
        valid,
        pptx_ooxml.PRISM_DARK_THEME,
        title='Valid',
    )

    def bad_pres(e: dict[str, bytes]) -> None:
        text = e['ppt/presentation.xml'].decode('utf-8')
        text = text.replace('id="2147483648"', 'id="10"')
        text = text.replace('id="256"', 'id="1"')
        text = text.replace('r:id="rId5"', 'r:id="rId99"')
        text = text.replace('cy="6858000"/>', 'cy="6858000" type="screen16x9"/>')
        e['ppt/presentation.xml'] = text.encode('utf-8')

    findings = pptx_ooxml.audit_pptx(_rewrite_zip(valid, tmp_path / 'badpres.pptx', bad_pres))
    assert any('invalid sldSz' in f for f in findings)
    assert any('sldMasterId' in f for f in findings)
    assert any('invalid or duplicate sldId' in f for f in findings)
    assert any('invalid rId' in f for f in findings)

    def bad_pres_order(e: dict[str, bytes]) -> None:
        text = e['ppt/presentation.xml'].decode('utf-8')
        text = text.replace(
            '<p:sldSz cx="12192000" cy="6858000"/><p:notesSz cx="6858000" cy="9144000"/>',
            '<p:notesSz cx="6858000" cy="9144000"/><p:sldSz cx="12192000" cy="6858000"/>',
        )
        e['ppt/presentation.xml'] = text.encode('utf-8')

    assert any(
        'invalid child order' in f
        for f in pptx_ooxml.audit_pptx(_rewrite_zip(valid, tmp_path / 'order.pptx', bad_pres_order))
    )

    def bad_theme_and_shared(e: dict[str, bytes]) -> None:
        e['ppt/notesMasters/_rels/notesMaster1.xml.rels'] = e[
            'ppt/notesMasters/_rels/notesMaster1.xml.rels'
        ].replace(b'theme2.xml', b'theme1.xml')
        text = e['ppt/theme/theme1.xml'].decode('utf-8')
        text = text.replace('<a:effectStyle><a:effectLst/></a:effectStyle>', '', 1)
        text = text.replace('<a:latin typeface="Arial"/>', '', 1)
        text = text.replace('<a:folHlink><a:srgbClr val="B388FF"/></a:folHlink>', '')
        e['ppt/theme/theme1.xml'] = text.encode('utf-8')

    findings = pptx_ooxml.audit_pptx(
        _rewrite_zip(valid, tmp_path / 'badtheme.pptx', bad_theme_and_shared)
    )
    assert any('distinct themes' in f for f in findings)
    assert any('clrScheme tags mismatch' in f for f in findings)
    assert any('majorFont missing' in f for f in findings)
    assert any('effectStyleLst requires >= 3' in f for f in findings)

    def empty_theme_elements(e: dict[str, bytes]) -> None:
        e['ppt/theme/theme1.xml'] = (
            f'<?xml version="1.0" encoding="UTF-8"?><a:theme xmlns:a="{pptx_ooxml.NS_A}" name="x"/>'
        ).encode()

    assert any(
        'missing a:themeElements' in f
        for f in pptx_ooxml.audit_pptx(
            _rewrite_zip(valid, tmp_path / 'nothemeel.pptx', empty_theme_elements)
        )
    )


def test_audit_pptx_detects_master_errors(tmp_path: Path) -> None:
    """`audit_pptx` catches missing backgrounds, placeholders, and styles on masters."""
    valid = tmp_path / 'valid.pptx'
    pptx_ooxml.package_pptx(
        _make_pngs(tmp_path, 1),
        ['Note text'],
        valid,
        pptx_ooxml.PRISM_DARK_THEME,
        title='Valid',
    )

    def bad_masters(e: dict[str, bytes]) -> None:
        sm = e['ppt/slideMasters/slideMaster1.xml'].decode('utf-8')
        sm = sm.replace('<p:bg><p:bgRef idx="1001"><a:schemeClr val="bg1"/></p:bgRef></p:bg>', '')
        sm = sm.replace('<p:otherStyle>', '<p:otherStyle/>')
        sm = sm.replace('</p:otherStyle>', '')
        sm = sm.replace('<a:lvl1pPr algn="l">', '<a:x>', 1).replace('</a:lvl1pPr>', '</a:x>', 1)
        e['ppt/slideMasters/slideMaster1.xml'] = sm.encode('utf-8')
        nm = e['ppt/notesMasters/notesMaster1.xml'].decode('utf-8')
        nm = nm.replace('<p:bg><p:bgRef idx="1001"><a:schemeClr val="bg1"/></p:bgRef></p:bg>', '')
        nm = nm.replace('<p:ph type="sldImg"/>', '')
        nm = nm.replace('<p:notesStyle>', '<p:notesStyle/><!--').replace('</p:notesStyle>', '-->')
        e['ppt/notesMasters/notesMaster1.xml'] = nm.encode('utf-8')

    findings = pptx_ooxml.audit_pptx(_rewrite_zip(valid, tmp_path / 'badmasters.pptx', bad_masters))
    assert any('slideMaster1.xml: missing p:bg' in f for f in findings)
    assert any('notesMaster1.xml: missing p:bg' in f for f in findings)
    assert any('missing required placeholders' in f for f in findings)
    assert any('notesStyle missing' in f for f in findings)


def test_audit_pptx_detects_slide_media_app_and_missing_parts(tmp_path: Path) -> None:
    """`audit_pptx` catches invalid PNGs, bad app counts, empty notes, and missing parts."""
    valid = tmp_path / 'valid.pptx'
    pptx_ooxml.package_pptx(
        _make_pngs(tmp_path, 1),
        ['Note text'],
        valid,
        pptx_ooxml.PRISM_DARK_THEME,
        title='Valid',
    )

    def bad_slide_app_media_note(e: dict[str, bytes]) -> None:
        e['ppt/media/slide1.png'] = b'not-a-png'
        e['docProps/app.xml'] = (
            e['docProps/app.xml']
            .replace(b'<Slides>1</Slides>', b'<Slides>9</Slides>')
            .replace(b'<Notes>1</Notes>', b'<Notes>8</Notes>')
        )
        e['ppt/notesSlides/notesSlide1.xml'] = e['ppt/notesSlides/notesSlide1.xml'].replace(
            b'Note text', b'   '
        )
        e['ppt/slides/slide1.xml'] = e['ppt/slides/slide1.xml'].replace(b'id="2"', b'id="1"')
        e['ppt/slides/_rels/slide1.xml.rels'] = e['ppt/slides/_rels/slide1.xml.rels'].replace(
            b'notesSlide', b'other'
        )

    findings = pptx_ooxml.audit_pptx(
        _rewrite_zip(valid, tmp_path / 'badslide.pptx', bad_slide_app_media_note)
    )
    assert any('duplicate cNvPr id' in f for f in findings)
    assert any('invalid PNG signature' in f for f in findings)
    assert any('Slides count mismatch' in f for f in findings)
    assert any('Notes count mismatch' in f for f in findings)
    assert any('empty speaker notes' in f for f in findings)

    def missing_pres_and_masters(e: dict[str, bytes]) -> None:
        e.pop('ppt/presentation.xml')
        e.pop('ppt/slideMasters/slideMaster1.xml')
        e.pop('ppt/notesMasters/notesMaster1.xml')
        e.pop('docProps/app.xml')
        e.pop('ppt/slides/slide1.xml')
        e.pop('ppt/notesSlides/notesSlide1.xml')
        e.pop('ppt/media/slide1.png')

    findings = pptx_ooxml.audit_pptx(
        _rewrite_zip(valid, tmp_path / 'missingparts.pptx', missing_pres_and_masters)
    )
    assert any('Missing ppt/presentation.xml' in f for f in findings)
    assert any('Missing ppt/slideMasters/slideMaster1.xml' in f for f in findings)
    assert any('Missing ppt/notesMasters/notesMaster1.xml' in f for f in findings)
    assert any('Missing docProps/app.xml' in f for f in findings)
    assert any('Count mismatch' in f for f in findings)


def test_discover_select_verticals_and_resolve_lectures(tmp_path: Path) -> None:
    """Discovery, `--only`, selectors (`<v>/<n|stem>`, `<n>`, `<stem>`, path), and variants."""
    empty_root = tmp_path / 'empty'
    empty_root.mkdir()
    assert lectures.discover_lecture_verticals(empty_root) == ()
    with pytest.raises(SystemExit, match='No lecture'):
        lectures.select_verticals((), empty_root)

    root, lec1, a2_lec1 = _seed_multi_vertical(tmp_path)
    assert lectures.discover_lecture_verticals(root) == ('analysis2', 'analysis3')
    assert lectures.select_verticals((), root) == ['analysis2', 'analysis3']
    assert lectures.select_verticals(('analysis3', 'analysis2'), root) == [
        'analysis2',
        'analysis3',
    ]
    with pytest.raises(SystemExit, match='Unknown lecture vertical'):
        lectures.select_verticals(('bogus',), root)
    with pytest.raises(SystemExit, match='has no lecture'):
        lectures.select_verticals(('quantum',), root)

    all_pairs = lectures.resolve_lectures([], root, ['analysis2', 'analysis3'])
    assert [(v, p.stem) for v, p in all_pairs] == [
        ('analysis2', 'lecture-01-hodge'),
        ('analysis3', 'lecture-01-intro'),
        ('analysis3', 'lecture-14-lookout'),
    ]
    assert [(v, p.stem) for v, p in lectures.resolve_lectures(['all'], root, ['analysis3'])] == [
        ('analysis3', 'lecture-01-intro'),
        ('analysis3', 'lecture-14-lookout'),
    ]
    assert [
        (v, p.stem)
        for v, p in lectures.resolve_lectures(
            ['analysis3/1', 'analysis3/01', 'analysis3/lecture-01-intro', str(lec1)],
            root,
            ['analysis2', 'analysis3'],
        )
    ] == [('analysis3', 'lecture-01-intro')]
    assert [
        (v, p.stem) for v, p in lectures.resolve_lectures(['1'], root, ['analysis2', 'analysis3'])
    ] == [('analysis2', 'lecture-01-hodge'), ('analysis3', 'lecture-01-intro')]
    assert [
        (v, p.stem) for v, p in lectures.resolve_lectures(['lecture-01-hodge'], root, ['analysis2'])
    ] == [('analysis2', 'lecture-01-hodge')]
    assert [(v, p.stem) for v, p in lectures.resolve_lectures(['14'], root, ['analysis3'])] == [
        ('analysis3', 'lecture-14-lookout')
    ]
    assert [
        (v, p.stem)
        for v, p in lectures.resolve_lectures([str(a2_lec1)], root, ['analysis2', 'analysis3'])
    ] == [('analysis2', 'lecture-01-hodge')]

    unrelated = tmp_path / 'other.tex'
    unrelated.write_text('x', encoding='utf-8')
    for bad in ('99', 'analysis3/99', 'analysis3/missing', 'quantum/1', str(unrelated)):
        with pytest.raises(SystemExit):
            lectures.resolve_lectures([bad], root, ['analysis2', 'analysis3'])

    assert [v.name for v in lectures.resolve_variants([])] == ['dark']
    assert [v.name for v in lectures.resolve_variants(['christmas', 'dark', 'dark'])] == [
        'dark',
        'christmas',
    ]
    assert [v.name for v in lectures.resolve_variants(['all'])] == [
        'dark',
        'light',
        'christmas',
    ]
    with pytest.raises(SystemExit):
        lectures.resolve_variants(['sepia'])


def test_resolve_output_paths_in_place_and_out_dir(tmp_path: Path) -> None:
    """Default writes beside `.tex` with variant suffixes; `--out-dir` groups by vertical."""
    _, _, lec1 = _seed_workspace(tmp_path)
    out_dir = tmp_path / 'out'
    for name, suffix in (('dark', ''), ('light', '-light'), ('christmas', '-christmas')):
        spec = lectures.VARIANTS[name]
        pptx, pdf, label = lectures.resolve_output_paths('analysis3', lec1, spec)
        assert pptx == lec1.parent / f'lecture-01-intro{suffix}.pptx'
        assert pdf == lec1.parent / f'lecture-01-intro{suffix}.pdf'
        assert label == f'analysis3/lectures/lecture-01-intro{suffix}.pptx'

        o_pptx, o_pdf, o_label = lectures.resolve_output_paths(
            'analysis3', lec1, spec, out_dir=out_dir
        )
        assert o_pptx == out_dir / 'analysis3' / f'lecture-01-intro{suffix}.pptx'
        assert o_pdf == out_dir / 'analysis3' / f'lecture-01-intro{suffix}.pdf'
        assert o_label == f'analysis3/lecture-01-intro{suffix}.pptx'


def test_extract_frame_notes_and_pdftitle(tmp_path: Path) -> None:
    """Extract normalized notes with escaped braces and reject malformed frame/brace syntax."""
    _, _, lec1 = _seed_workspace(tmp_path)
    notes = lectures.extract_frame_notes(lec1)
    assert notes == ['First note & escape _ ok \u2014 fine \u2013 yeah end.']
    assert lectures.extract_pdftitle(lec1) == 'Intro Deck'

    multi = tmp_path / 'multi.tex'
    multi.write_text(
        '\\begin{frame}{A}\n'
        '\\botgenote{One \\{nested\\}.}\n'
        '\\botgenote{   }\n'
        '\\botgenote{Two.}\n'
        '\\end{frame}\n',
        encoding='utf-8',
    )
    assert lectures.extract_frame_notes(multi) == ['One \\{nested\\}.\n\nTwo.']
    assert lectures.extract_pdftitle(multi) == 'multi'

    unmatched = tmp_path / 'unmatched.tex'
    unmatched.write_text('\\begin{frame}{Oops}\n', encoding='utf-8')
    with pytest.raises(ValueError, match='unmatched'):
        lectures.extract_frame_notes(unmatched)

    unbalanced = tmp_path / 'unbalanced.tex'
    unbalanced.write_text(
        '\\begin{frame}{Oops}\n\\botgenote{broken\n\\end{frame}\n', encoding='utf-8'
    )
    with pytest.raises(ValueError, match='Unbalanced braces'):
        lectures.extract_frame_notes(unbalanced)


def test_audit_tex_source_and_log(tmp_path: Path) -> None:
    """Static source hygiene and log audits accept clean inputs and reject violations."""
    clean = tmp_path / 'clean.tex'
    clean.write_text('% comment \\write18\nHello\n', encoding='utf-8')
    lectures.audit_tex_source(clean)

    dirty = tmp_path / 'dirty.tex'
    dirty.write_bytes(b'line \r\n\tindented\n\\write18{ls}\n')
    with pytest.raises(SystemExit):
        lectures.audit_tex_source(dirty)

    good_log = tmp_path / 'good.log'
    good_log.write_text('No complaints by nag.\nPackage nag Info: ok\n', encoding='utf-8')
    lectures.audit_log(good_log)

    no_nag = tmp_path / 'nonag.log'
    no_nag.write_text('All quiet\n', encoding='utf-8')
    with pytest.raises(SystemExit):
        lectures.audit_log(no_nag)

    warn_log = tmp_path / 'warn.log'
    warn_log.write_text('No complaints by nag.\nOverfull \\hbox (2pt too wide)\n', encoding='utf-8')
    with pytest.raises(SystemExit):
        lectures.audit_log(warn_log)


def test_resolve_tools() -> None:
    """Tool resolution locates required executables and fails when missing."""

    def fake_which(name: str) -> str:
        return f'/bin/{name}'

    with patch.object(lectures.shutil, 'which', side_effect=fake_which):
        tools = lectures.resolve_tools()
        assert tools.latexmk == '/bin/latexmk'
    with patch.object(lectures.shutil, 'which', return_value=None), pytest.raises(SystemExit):
        lectures.resolve_tools()


def test_audit_pdf_and_lint_tex(tmp_path: Path) -> None:
    """PDF and TeX linter helpers cover success and error branches."""
    pdf = tmp_path / 'deck.pdf'
    pdf.write_bytes(b'%PDF-1.7\n')
    fonts_ok = (
        'name type emb sub uni object ID\n'
        '---- ---- --- --- --- ---------\n'
        'ABCD Type 1 yes yes yes 1 0\n'
    )
    info_ok = 'Title: Demo\nAuthor: Botge\nPages: 3\n'
    tools = _fake_tools()

    def run_ok(cmd: tuple[str, ...], **_kwargs: object) -> subprocess.CompletedProcess[str]:
        if 'pdfinfo' in cmd[0]:
            return subprocess.CompletedProcess(cmd, 0, stdout=info_ok, stderr='')
        return subprocess.CompletedProcess(cmd, 0, stdout=fonts_ok, stderr='')

    with patch.object(lectures.subprocess, 'run', side_effect=run_ok):
        assert lectures.audit_pdf(pdf, tools) == 3

    bad_pdf = tmp_path / 'bad.pdf'
    bad_pdf.write_bytes(b'NOTPDF')
    with pytest.raises(SystemExit):
        lectures.audit_pdf(bad_pdf, tools)

    for bad_info in (
        'Title: Demo\nAuthor: Botge\nCreationDate: today\nPages: 1\n',
        'Author: Botge\nPages: 1\n',
        'Title: Demo\nAuthor: Botge\nPages: 0\n',
    ):
        with (
            patch.object(
                lectures.subprocess,
                'run',
                return_value=subprocess.CompletedProcess(
                    ('pdfinfo',), 0, stdout=bad_info, stderr=''
                ),
            ),
            pytest.raises(SystemExit),
        ):
            lectures.audit_pdf(pdf, _fake_tools(pdffonts=None))

    with (
        patch.object(
            lectures.subprocess,
            'run',
            return_value=subprocess.CompletedProcess(('pdfinfo',), 1, stdout='', stderr='boom'),
        ),
        pytest.raises(SystemExit),
    ):
        lectures.audit_pdf(pdf, _fake_tools(pdffonts=None))

    for bad_fonts in (
        'no divider here\n',
        'name type emb sub uni object ID\n---- ---- --- --- --- ---------\n',
        'name type emb sub uni object ID\n---- ---- --- --- --- ---------\nX Type 3 no no no 1 0\n',
    ):
        with (
            patch.object(
                lectures.subprocess,
                'run',
                return_value=subprocess.CompletedProcess(
                    ('pdffonts',), 0, stdout=bad_fonts, stderr=''
                ),
            ),
            pytest.raises(SystemExit),
        ):
            lectures.audit_pdf(pdf, _fake_tools(pdfinfo=None))

    with (
        patch.object(
            lectures.subprocess,
            'run',
            return_value=subprocess.CompletedProcess(('pdffonts',), 1, stdout='', stderr='err'),
        ),
        pytest.raises(SystemExit),
    ):
        lectures.audit_pdf(pdf, _fake_tools(pdfinfo=None))

    tex = tmp_path / 'a.tex'
    tex.write_text('Clean\n', encoding='utf-8')
    with patch.object(
        lectures.subprocess,
        'run',
        return_value=subprocess.CompletedProcess(('ok',), 0, stdout='', stderr=''),
    ):
        lectures.lint_tex(tex, tmp_path, tools)
    with (
        patch.object(
            lectures.subprocess,
            'run',
            return_value=subprocess.CompletedProcess(('chktex',), 3, stdout='', stderr=''),
        ),
        pytest.raises(SystemExit),
    ):
        lectures.lint_tex(tex, tmp_path, tools)
    with (
        patch.object(
            lectures.subprocess,
            'run',
            side_effect=[
                subprocess.CompletedProcess(('chktex',), 0, stdout='', stderr=''),
                subprocess.CompletedProcess(('lacheck',), 0, stdout='warning', stderr=''),
            ],
        ),
        pytest.raises(SystemExit),
    ):
        lectures.lint_tex(tex, tmp_path, tools)


def test_build_one_in_place_cache_force_keep_pdf_and_audit(tmp_path: Path) -> None:
    """In-place builds, optional `--out-dir`, cache hits, `--force`, `--keep-pdf`, and audit."""
    root, _, lec1 = _seed_workspace(tmp_path)
    tools = _fake_tools(pdfinfo=None, pdffonts=None)
    notes = tuple(lectures.extract_frame_notes(lec1))
    task = lectures.BuildTask(
        vertical='analysis3',
        tex_file=lec1,
        variant=lectures.VARIANTS['christmas'],
        notes=notes,
        title='Intro',
    )
    config = lectures.BuildConfig(
        root=root,
        dpi=150,
        force=False,
        keep_pdf=True,
        tools=tools,
    )

    def fake_run(cmd: tuple[str, ...], **_kwargs: object) -> subprocess.CompletedProcess[str]:
        if 'latexmk' in cmd[0]:
            aux = next(part.removeprefix('-auxdir=') for part in cmd if part.startswith('-auxdir='))
            out = next(part.removeprefix('-outdir=') for part in cmd if part.startswith('-outdir='))
            job = next(
                part.removeprefix('-jobname=') for part in cmd if part.startswith('-jobname=')
            )
            Path(aux, f'{job}.log').write_text('No complaints by nag.\n', encoding='utf-8')
            Path(out, f'{job}.pdf').write_bytes(b'%PDF-1.7\n')
            return subprocess.CompletedProcess(cmd, 0, stdout='', stderr='')
        if 'pdftoppm' in cmd[0]:
            prefix = Path(cmd[-1])
            Path(f'{prefix}-1.png').write_bytes(MINIMAL_PNG)
            return subprocess.CompletedProcess(cmd, 0, stdout='', stderr='')
        return subprocess.CompletedProcess(cmd, 0, stdout='', stderr='')

    with (
        patch.object(lectures.subprocess, 'run', side_effect=fake_run),
        patch.object(lectures, 'audit_pdf', return_value=1),
    ):
        first = lectures.build_one(task, config)
        assert first == (
            'Built analysis3/lectures/lecture-01-intro-christmas.pptx (1 slides + presenter notes)'
        )
        pptx = lec1.parent / 'lecture-01-intro-christmas.pptx'
        assert pptx.is_file()
        assert (lec1.parent / 'lecture-01-intro-christmas.pdf').is_file()
        stamp = lec1.parent / '.build-cache' / 'stamps' / 'christmas' / 'lecture-01-intro.json'
        assert json.loads(stamp.read_text(encoding='utf-8'))['pages'] == 1

        second = lectures.build_one(task, config)
        assert second == 'Cached analysis3/lectures/lecture-01-intro-christmas.pptx'

        force_cfg = lectures.BuildConfig(
            root=root,
            dpi=150,
            force=True,
            keep_pdf=False,
            tools=tools,
            out_dir=tmp_path / 'out',
            cache_dir=tmp_path / 'cache',
        )
        third = lectures.build_one(task, force_cfg)
        assert third.startswith('Built analysis3/lecture-01-intro-christmas.pptx')
        assert (tmp_path / 'out' / 'analysis3' / 'lecture-01-intro-christmas.pptx').is_file()

    assert lectures.audit_lectures([('analysis3', lec1)], [lectures.VARIANTS['christmas']]) == 0
    assert lectures.audit_lectures([], [lectures.VARIANTS['dark']]) == 1

    pptx.write_bytes(b'corrupt')
    assert lectures.audit_lectures([('analysis3', lec1)], [lectures.VARIANTS['christmas']]) == 1

    with (
        patch.object(
            lectures.subprocess,
            'run',
            return_value=subprocess.CompletedProcess(('latexmk',), 2, stdout='', stderr=''),
        ),
        pytest.raises(SystemExit),
    ):
        lectures.compile_pdf(task, config, tmp_path / 'pdfs')
    with (
        patch.object(
            lectures.subprocess,
            'run',
            return_value=subprocess.CompletedProcess(('pdftoppm',), 1, stdout='', stderr='fail'),
        ),
        pytest.raises(SystemExit),
    ):
        lectures.build_one(task, force_cfg)


def test_build_one_audit_failure_and_empty_pdftoppm(tmp_path: Path) -> None:
    """`build_one` fails if `pdftoppm` yields no PNGs or `audit_pptx` reports findings."""
    root, _, lec1 = _seed_workspace(tmp_path)
    tools = _fake_tools(pdfinfo=None, pdffonts=None)
    task = lectures.BuildTask(
        vertical='analysis3',
        tex_file=lec1,
        variant=lectures.VARIANTS['dark'],
        notes=('Note',),
        title='Intro',
    )
    config = lectures.BuildConfig(
        root=root,
        dpi=150,
        force=False,
        keep_pdf=False,
        tools=tools,
        out_dir=tmp_path / 'out',
        cache_dir=tmp_path / 'cache',
    )

    with (
        patch.object(lectures, 'compile_pdf', return_value=(tmp_path / 'a.pdf', 1)),
        patch.object(
            lectures.subprocess,
            'run',
            return_value=subprocess.CompletedProcess(('pdftoppm',), 0, stdout='', stderr=''),
        ),
        pytest.raises(SystemExit),
    ):
        lectures.build_one(task, config)

    with (
        patch.object(lectures, 'compile_pdf', return_value=(tmp_path / 'a.pdf', 1)),
        patch.object(lectures, '_rasterize_pdf', return_value=_make_pngs(tmp_path, 1)),
        patch.object(lectures, 'package_pptx'),
        patch.object(lectures, 'audit_pptx', return_value=['bad']),
        pytest.raises(SystemExit),
    ):
        lectures.build_one(task, config)


def test_run_lectures_and_command(tmp_path: Path) -> None:
    """`run_lectures` audits `botge-slides.sty` and dispatches audit, single, and parallel runs."""
    out_dir = tmp_path / 'out'
    root, _, lec1 = _seed_workspace(tmp_path)

    with patch.object(lectures, 'audit_lectures', return_value=0):
        assert lectures.run_lectures(root, only=('analysis3',), out_dir=out_dir, audit=True) == 0

    (root / 'docs' / 'latex' / 'botge-slides.sty').write_bytes(b'bad \r\n')
    with pytest.raises(SystemExit):
        lectures.run_lectures(root, only=('analysis3',), out_dir=out_dir)

    (root / 'docs' / 'latex' / 'botge-slides.sty').write_text(
        '\\ProvidesPackage{botge-slides}\n', encoding='utf-8'
    )
    with (
        patch.object(lectures, 'resolve_tools', return_value=_fake_tools()),
        patch.object(lectures, 'resolve_lectures', return_value=[('analysis3', lec1)]),
        patch.object(lectures, 'lint_tex'),
        patch.object(lectures, 'build_one', return_value='Built analysis3/lectures/x.pptx'),
    ):
        assert (
            lectures.run_lectures(
                root,
                only=('analysis3',),
                lecture=('1',),
                variant=('dark',),
                out_dir=out_dir,
                jobs=1,
            )
            == 0
        )
        assert (
            lectures.run_lectures(
                root,
                only=('analysis3',),
                lecture=('1',),
                variant=('all',),
                out_dir=out_dir,
                jobs=2,
            )
            == 0
        )

    with patch.object(lectures, 'run_lectures', return_value=0):
        lectures.lectures_command(only=('analysis3',), out_dir=out_dir, audit=True)
    with patch.object(lectures, 'run_lectures', return_value=1), pytest.raises(SystemExit):
        lectures.lectures_command(only=('analysis3',), out_dir=out_dir, audit=True)
