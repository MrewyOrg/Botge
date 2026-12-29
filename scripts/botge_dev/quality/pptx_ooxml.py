"""Deterministic ECMA-376 OOXML `.pptx` packager and strict structural auditor."""

import posixpath
import re
import zipfile
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape as xml_escape

SLIDE_WIDTH_EMU = 12_192_000
SLIDE_HEIGHT_EMU = 6_858_000
NOTES_WIDTH_EMU = 6_858_000
NOTES_HEIGHT_EMU = 9_144_000
ZIP_DATE = (2026, 1, 1, 0, 0, 0)
PNG_SIGNATURE = b'\x89PNG\r\n\x1a\n'

NS_A = 'http://schemas.openxmlformats.org/drawingml/2006/main'
NS_P = 'http://schemas.openxmlformats.org/presentationml/2006/main'
NS_R = 'http://schemas.openxmlformats.org/officeDocument/2006/relationships'
NS_EP = 'http://schemas.openxmlformats.org/officeDocument/2006/extended-properties'
NS_PKG_REL = 'http://schemas.openxmlformats.org/package/2006/relationships'
NS_CT = 'http://schemas.openxmlformats.org/package/2006/content-types'

A_TAG = f'{{{NS_A}}}'
P_TAG = f'{{{NS_P}}}'
R_TAG = f'{{{NS_R}}}'
EP_TAG = f'{{{NS_EP}}}'

SLIDE_PART_RE = re.compile(r'ppt/slides/slide(\d+)\.xml')
NOTES_PART_RE = re.compile(r'ppt/notesSlides/notesSlide(\d+)\.xml')
MEDIA_PART_RE = re.compile(r'ppt/media/slide(\d+)\.png')

EXPECTED_CLR_TAGS = (
    'dk1',
    'lt1',
    'dk2',
    'lt2',
    'accent1',
    'accent2',
    'accent3',
    'accent4',
    'accent5',
    'accent6',
    'hlink',
    'folHlink',
)
EXPECTED_FMT_LISTS = ('fillStyleLst', 'lnStyleLst', 'effectStyleLst', 'bgFillStyleLst')
EXPECTED_PRES_ORDER = ('sldMasterIdLst', 'notesMasterIdLst', 'sldIdLst', 'sldSz', 'notesSz')
MIN_FMT_ENTRIES = 3
MIN_SLIDE_MASTER_ID = 2_147_483_648
MIN_SLIDE_ID = 256


@dataclass(frozen=True, slots=True)
class ThemePalette:
    """Hex RGB colors (no leading `#`) embedded into the slide deck OOXML theme."""

    bg: str
    fg: str
    mark: str
    accent: str
    warn: str
    muted: str


PRISM_DARK_THEME = ThemePalette(
    bg='09090D',
    fg='F0F2F7',
    mark='B388FF',
    accent='5CE1E6',
    warn='FF7EB6',
    muted='A5A9B8',
)
PRISM_LIGHT_THEME = ThemePalette(
    bg='FCFCFD',
    fg='11131A',
    mark='6D28D9',
    accent='0E7490',
    warn='BE185D',
    muted='5A6070',
)
XMAS_DARK_THEME = ThemePalette(
    bg='091510',
    fg='F4F1EA',
    mark='E6B85C',
    accent='2D8A5B',
    warn='D94854',
    muted='A5A89E',
)
NOTES_THEME = ThemePalette(
    bg='FFFFFF',
    fg='000000',
    mark='4472C4',
    accent='2F5597',
    warn='C00000',
    muted='595959',
)


def _xml_header() -> str:
    return '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'


def _override_entries(slide_count: int) -> list[tuple[str, str]]:
    """Return all `[Content_Types].xml` override `(PartName, ContentType)` pairs."""
    pm = 'application/vnd.openxmlformats-officedocument.presentationml'
    entries = [
        ('/ppt/presentation.xml', f'{pm}.presentation.main+xml'),
        ('/ppt/presProps.xml', f'{pm}.presProps+xml'),
        ('/ppt/tableStyles.xml', f'{pm}.tableStyles+xml'),
        ('/ppt/theme/theme1.xml', 'application/vnd.openxmlformats-officedocument.theme+xml'),
        ('/ppt/theme/theme2.xml', 'application/vnd.openxmlformats-officedocument.theme+xml'),
        ('/ppt/slideMasters/slideMaster1.xml', f'{pm}.slideMaster+xml'),
        ('/ppt/slideLayouts/slideLayout1.xml', f'{pm}.slideLayout+xml'),
        ('/ppt/notesMasters/notesMaster1.xml', f'{pm}.notesMaster+xml'),
        ('/docProps/core.xml', 'application/vnd.openxmlformats-package.core-properties+xml'),
        (
            '/docProps/app.xml',
            'application/vnd.openxmlformats-officedocument.extended-properties+xml',
        ),
    ]
    for idx in range(1, slide_count + 1):
        entries.append((f'/ppt/slides/slide{idx}.xml', f'{pm}.slide+xml'))
        entries.append((f'/ppt/notesSlides/notesSlide{idx}.xml', f'{pm}.notesSlide+xml'))
    return entries


def _content_types_xml(slide_count: int) -> str:
    overrides = ''.join(
        f'<Override PartName="{part}" ContentType="{ctype}"/>'
        for part, ctype in _override_entries(slide_count)
    )
    return (
        f'{_xml_header()}'
        f'<Types xmlns="{NS_CT}">'
        '<Default Extension="png" ContentType="image/png"/>'
        '<Default Extension="rels" '
        'ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
        '<Default Extension="xml" ContentType="application/xml"/>'
        f'{overrides}'
        '</Types>'
    )


def _root_rels_xml() -> str:
    return (
        f'{_xml_header()}'
        f'<Relationships xmlns="{NS_PKG_REL}">'
        f'<Relationship Id="rId1" Type="{NS_R}/officeDocument" Target="ppt/presentation.xml"/>'
        '<Relationship Id="rId2" '
        'Type="http://schemas.openxmlformats.org/package/2006/relationships/metadata/'
        'core-properties" Target="docProps/core.xml"/>'
        f'<Relationship Id="rId3" Type="{NS_R}/extended-properties" Target="docProps/app.xml"/>'
        '</Relationships>'
    )


def _core_props_xml(title: str) -> str:
    return (
        f'{_xml_header()}'
        '<cp:coreProperties '
        'xmlns:cp="http://schemas.openxmlformats.org/package/2006/metadata/core-properties" '
        'xmlns:dc="http://purl.org/dc/elements/1.1/" '
        'xmlns:dcterms="http://purl.org/dc/terms/" '
        'xmlns:dcmitype="http://purl.org/dc/dcmitype/" '
        'xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance">'
        f'<dc:title>{xml_escape(title)}</dc:title>'
        '<dc:creator>The Botge Project</dc:creator>'
        '<cp:lastModifiedBy>The Botge Project</cp:lastModifiedBy>'
        '<dcterms:created xsi:type="dcterms:W3CDTF">2026-01-01T00:00:00Z</dcterms:created>'
        '<dcterms:modified xsi:type="dcterms:W3CDTF">2026-01-01T00:00:00Z</dcterms:modified>'
        '</cp:coreProperties>'
    )


def _app_props_xml(slide_count: int) -> str:
    return (
        f'{_xml_header()}'
        f'<Properties xmlns="{NS_EP}" '
        'xmlns:vt="http://schemas.openxmlformats.org/officeDocument/2006/docPropsVTypes">'
        '<TotalTime>0</TotalTime>'
        '<Application>Botge Slide Builder</Application>'
        '<PresentationFormat>Widescreen</PresentationFormat>'
        f'<Slides>{slide_count}</Slides>'
        f'<Notes>{slide_count}</Notes>'
        '<HiddenSlides>0</HiddenSlides>'
        '<ScaleCrop>false</ScaleCrop>'
        '<LinksUpToDate>false</LinksUpToDate>'
        '<SharedDoc>false</SharedDoc>'
        '<HyperlinksChanged>false</HyperlinksChanged>'
        '<AppVersion>16.0000</AppVersion>'
        '</Properties>'
    )


def _pres_props_xml() -> str:
    return f'{_xml_header()}<p:presentationPr xmlns:a="{NS_A}" xmlns:r="{NS_R}" xmlns:p="{NS_P}"/>'


def _table_styles_xml() -> str:
    return (
        f'{_xml_header()}'
        f'<a:tblStyleLst xmlns:a="{NS_A}" def="{{5C22544A-7EE6-4342-B048-85BDC9FD1C3A}}"/>'
    )


def _presentation_xml(slide_count: int) -> str:
    sld_ids = ''.join(
        f'<p:sldId id="{MIN_SLIDE_ID + idx - 1}" r:id="rId{idx + 4}"/>'
        for idx in range(1, slide_count + 1)
    )
    return (
        f'{_xml_header()}'
        f'<p:presentation xmlns:a="{NS_A}" xmlns:r="{NS_R}" xmlns:p="{NS_P}">'
        f'<p:sldMasterIdLst><p:sldMasterId id="{MIN_SLIDE_MASTER_ID}" r:id="rId1"/>'
        '</p:sldMasterIdLst>'
        '<p:notesMasterIdLst><p:notesMasterId r:id="rId2"/></p:notesMasterIdLst>'
        f'<p:sldIdLst>{sld_ids}</p:sldIdLst>'
        f'<p:sldSz cx="{SLIDE_WIDTH_EMU}" cy="{SLIDE_HEIGHT_EMU}"/>'
        f'<p:notesSz cx="{NOTES_WIDTH_EMU}" cy="{NOTES_HEIGHT_EMU}"/>'
        '<p:defaultTextStyle>'
        '<a:defPPr><a:defRPr lang="en-US"/></a:defPPr>'
        '</p:defaultTextStyle>'
        '</p:presentation>'
    )


def _presentation_rels_xml(slide_count: int) -> str:
    items = [
        (
            f'<Relationship Id="rId1" Type="{NS_R}/slideMaster" '
            'Target="slideMasters/slideMaster1.xml"/>'
        ),
        (
            f'<Relationship Id="rId2" Type="{NS_R}/notesMaster" '
            'Target="notesMasters/notesMaster1.xml"/>'
        ),
        f'<Relationship Id="rId3" Type="{NS_R}/presProps" Target="presProps.xml"/>',
        f'<Relationship Id="rId4" Type="{NS_R}/tableStyles" Target="tableStyles.xml"/>',
    ]
    items.extend(
        f'<Relationship Id="rId{idx + 4}" Type="{NS_R}/slide" Target="slides/slide{idx}.xml"/>'
        for idx in range(1, slide_count + 1)
    )
    return f'{_xml_header()}<Relationships xmlns="{NS_PKG_REL}">{"".join(items)}</Relationships>'


def _theme_xml(palette: ThemePalette, *, name: str) -> str:
    """Build a valid DrawingML theme using standard Office `dk1`=text / `lt1`=background."""
    return (
        f'{_xml_header()}'
        f'<a:theme xmlns:a="{NS_A}" name="{name}">'
        '<a:themeElements>'
        f'<a:clrScheme name="{name}">'
        f'<a:dk1><a:srgbClr val="{palette.fg}"/></a:dk1>'
        f'<a:lt1><a:srgbClr val="{palette.bg}"/></a:lt1>'
        f'<a:dk2><a:srgbClr val="{palette.muted}"/></a:dk2>'
        f'<a:lt2><a:srgbClr val="{palette.bg}"/></a:lt2>'
        f'<a:accent1><a:srgbClr val="{palette.mark}"/></a:accent1>'
        f'<a:accent2><a:srgbClr val="{palette.accent}"/></a:accent2>'
        f'<a:accent3><a:srgbClr val="{palette.warn}"/></a:accent3>'
        f'<a:accent4><a:srgbClr val="{palette.mark}"/></a:accent4>'
        f'<a:accent5><a:srgbClr val="{palette.accent}"/></a:accent5>'
        f'<a:accent6><a:srgbClr val="{palette.warn}"/></a:accent6>'
        f'<a:hlink><a:srgbClr val="{palette.accent}"/></a:hlink>'
        f'<a:folHlink><a:srgbClr val="{palette.mark}"/></a:folHlink>'
        '</a:clrScheme>'
        '<a:fontScheme name="Botge">'
        '<a:majorFont><a:latin typeface="Arial"/><a:ea typeface=""/><a:cs typeface=""/>'
        '</a:majorFont>'
        '<a:minorFont><a:latin typeface="Arial"/><a:ea typeface=""/><a:cs typeface=""/>'
        '</a:minorFont>'
        '</a:fontScheme>'
        '<a:fmtScheme name="Botge">'
        '<a:fillStyleLst>'
        '<a:solidFill><a:schemeClr val="phClr"/></a:solidFill>'
        '<a:solidFill><a:schemeClr val="phClr"/></a:solidFill>'
        '<a:solidFill><a:schemeClr val="phClr"/></a:solidFill>'
        '</a:fillStyleLst>'
        '<a:lnStyleLst>'
        '<a:ln w="9525" cap="flat" cmpd="sng" algn="ctr">'
        '<a:solidFill><a:schemeClr val="phClr"/></a:solidFill><a:prstDash val="solid"/></a:ln>'
        '<a:ln w="25400" cap="flat" cmpd="sng" algn="ctr">'
        '<a:solidFill><a:schemeClr val="phClr"/></a:solidFill><a:prstDash val="solid"/></a:ln>'
        '<a:ln w="38100" cap="flat" cmpd="sng" algn="ctr">'
        '<a:solidFill><a:schemeClr val="phClr"/></a:solidFill><a:prstDash val="solid"/></a:ln>'
        '</a:lnStyleLst>'
        '<a:effectStyleLst>'
        '<a:effectStyle><a:effectLst/></a:effectStyle>'
        '<a:effectStyle><a:effectLst/></a:effectStyle>'
        '<a:effectStyle><a:effectLst/></a:effectStyle>'
        '</a:effectStyleLst>'
        '<a:bgFillStyleLst>'
        '<a:solidFill><a:schemeClr val="phClr"/></a:solidFill>'
        '<a:solidFill><a:schemeClr val="phClr"/></a:solidFill>'
        '<a:solidFill><a:schemeClr val="phClr"/></a:solidFill>'
        '</a:bgFillStyleLst>'
        '</a:fmtScheme>'
        '</a:themeElements>'
        '<a:objectDefaults/>'
        '<a:extraClrSchemeLst/>'
        '</a:theme>'
    )


def _lvl1_style(size: int) -> str:
    return (
        f'<a:lvl1pPr algn="l">'
        f'<a:defRPr sz="{size}" kern="1200">'
        '<a:solidFill><a:schemeClr val="tx1"/></a:solidFill>'
        '<a:latin typeface="+mn-lt"/>'
        '<a:ea typeface="+mn-ea"/>'
        '<a:cs typeface="+mn-cs"/>'
        '</a:defRPr>'
        '</a:lvl1pPr>'
    )


def _slide_master_xml() -> str:
    return (
        f'{_xml_header()}'
        f'<p:sldMaster xmlns:a="{NS_A}" xmlns:r="{NS_R}" xmlns:p="{NS_P}">'
        '<p:cSld>'
        '<p:bg><p:bgRef idx="1001"><a:schemeClr val="bg1"/></p:bgRef></p:bg>'
        '<p:spTree>'
        '<p:nvGrpSpPr><p:cNvPr id="1" name=""/><p:cNvGrpSpPr/><p:nvPr/></p:nvGrpSpPr>'
        '<p:grpSpPr><a:xfrm><a:off x="0" y="0"/><a:ext cx="0" cy="0"/>'
        '<a:chOff x="0" y="0"/><a:chExt cx="0" cy="0"/></a:xfrm></p:grpSpPr>'
        '</p:spTree></p:cSld>'
        '<p:clrMap bg1="lt1" tx1="dk1" bg2="lt2" tx2="dk2" '
        'accent1="accent1" accent2="accent2" accent3="accent3" '
        'accent4="accent4" accent5="accent5" accent6="accent6" '
        'hlink="hlink" folHlink="folHlink"/>'
        '<p:sldLayoutIdLst><p:sldLayoutId id="2147483649" r:id="rId1"/></p:sldLayoutIdLst>'
        '<p:txStyles>'
        f'<p:titleStyle>{_lvl1_style(4400)}</p:titleStyle>'
        f'<p:bodyStyle>{_lvl1_style(3200)}</p:bodyStyle>'
        f'<p:otherStyle>{_lvl1_style(1800)}</p:otherStyle>'
        '</p:txStyles>'
        '</p:sldMaster>'
    )


def _slide_master_rels_xml() -> str:
    return (
        f'{_xml_header()}'
        f'<Relationships xmlns="{NS_PKG_REL}">'
        f'<Relationship Id="rId1" Type="{NS_R}/slideLayout" '
        'Target="../slideLayouts/slideLayout1.xml"/>'
        f'<Relationship Id="rId2" Type="{NS_R}/theme" Target="../theme/theme1.xml"/>'
        '</Relationships>'
    )


def _slide_layout_xml() -> str:
    return (
        f'{_xml_header()}'
        f'<p:sldLayout xmlns:a="{NS_A}" xmlns:r="{NS_R}" xmlns:p="{NS_P}" '
        'type="blank" preserve="1">'
        '<p:cSld name="Blank"><p:spTree>'
        '<p:nvGrpSpPr><p:cNvPr id="1" name=""/><p:cNvGrpSpPr/><p:nvPr/></p:nvGrpSpPr>'
        '<p:grpSpPr><a:xfrm><a:off x="0" y="0"/><a:ext cx="0" cy="0"/>'
        '<a:chOff x="0" y="0"/><a:chExt cx="0" cy="0"/></a:xfrm></p:grpSpPr>'
        '</p:spTree></p:cSld>'
        '<p:clrMapOvr><a:masterClrMapping/></p:clrMapOvr>'
        '</p:sldLayout>'
    )


def _slide_layout_rels_xml() -> str:
    return (
        f'{_xml_header()}'
        f'<Relationships xmlns="{NS_PKG_REL}">'
        f'<Relationship Id="rId1" Type="{NS_R}/slideMaster" '
        'Target="../slideMasters/slideMaster1.xml"/>'
        '</Relationships>'
    )


def _notes_master_xml() -> str:
    return (
        f'{_xml_header()}'
        f'<p:notesMaster xmlns:a="{NS_A}" xmlns:r="{NS_R}" xmlns:p="{NS_P}">'
        '<p:cSld>'
        '<p:bg><p:bgRef idx="1001"><a:schemeClr val="bg1"/></p:bgRef></p:bg>'
        '<p:spTree>'
        '<p:nvGrpSpPr><p:cNvPr id="1" name=""/><p:cNvGrpSpPr/><p:nvPr/></p:nvGrpSpPr>'
        '<p:grpSpPr><a:xfrm><a:off x="0" y="0"/><a:ext cx="0" cy="0"/>'
        '<a:chOff x="0" y="0"/><a:chExt cx="0" cy="0"/></a:xfrm></p:grpSpPr>'
        '<p:sp>'
        '<p:nvSpPr><p:cNvPr id="2" name="Slide Image Placeholder"/>'
        '<p:cNvSpPr><a:spLocks noGrp="1" noRot="1" noChangeAspect="1"/></p:cNvSpPr>'
        '<p:nvPr><p:ph type="sldImg"/></p:nvPr></p:nvSpPr>'
        '<p:spPr><a:xfrm><a:off x="381000" y="685800"/>'
        '<a:ext cx="6096000" cy="3429000"/></a:xfrm>'
        '<a:prstGeom prst="rect"><a:avLst/></a:prstGeom></p:spPr>'
        '</p:sp>'
        '<p:sp>'
        '<p:nvSpPr><p:cNvPr id="3" name="Notes Placeholder"/>'
        '<p:cNvSpPr><a:spLocks noGrp="1"/></p:cNvSpPr>'
        '<p:nvPr><p:ph type="body" idx="1"/></p:nvPr></p:nvSpPr>'
        '<p:spPr><a:xfrm><a:off x="685800" y="4343400"/>'
        '<a:ext cx="5486400" cy="4114800"/></a:xfrm>'
        '<a:prstGeom prst="rect"><a:avLst/></a:prstGeom></p:spPr>'
        '<p:txBody><a:bodyPr/><a:lstStyle/>'
        '<a:p><a:endParaRPr lang="en-US" dirty="0"/></a:p>'
        '</p:txBody>'
        '</p:sp>'
        '</p:spTree></p:cSld>'
        '<p:clrMap bg1="lt1" tx1="dk1" bg2="lt2" tx2="dk2" '
        'accent1="accent1" accent2="accent2" accent3="accent3" '
        'accent4="accent4" accent5="accent5" accent6="accent6" '
        'hlink="hlink" folHlink="folHlink"/>'
        f'<p:notesStyle>{_lvl1_style(1200)}</p:notesStyle>'
        '</p:notesMaster>'
    )


def _notes_master_rels_xml() -> str:
    return (
        f'{_xml_header()}'
        f'<Relationships xmlns="{NS_PKG_REL}">'
        f'<Relationship Id="rId1" Type="{NS_R}/theme" Target="../theme/theme2.xml"/>'
        '</Relationships>'
    )


def _slide_xml(idx: int) -> str:
    return (
        f'{_xml_header()}'
        f'<p:sld xmlns:a="{NS_A}" xmlns:r="{NS_R}" xmlns:p="{NS_P}">'
        '<p:cSld><p:spTree>'
        '<p:nvGrpSpPr><p:cNvPr id="1" name=""/><p:cNvGrpSpPr/><p:nvPr/></p:nvGrpSpPr>'
        '<p:grpSpPr><a:xfrm><a:off x="0" y="0"/><a:ext cx="0" cy="0"/>'
        '<a:chOff x="0" y="0"/><a:chExt cx="0" cy="0"/></a:xfrm></p:grpSpPr>'
        '<p:pic>'
        f'<p:nvPicPr><p:cNvPr id="2" name="Slide {idx}"/>'
        '<p:cNvPicPr><a:picLocks noChangeAspect="1"/></p:cNvPicPr><p:nvPr/></p:nvPicPr>'
        '<p:blipFill><a:blip r:embed="rId2"/><a:stretch><a:fillRect/></a:stretch></p:blipFill>'
        '<p:spPr><a:xfrm><a:off x="0" y="0"/>'
        f'<a:ext cx="{SLIDE_WIDTH_EMU}" cy="{SLIDE_HEIGHT_EMU}"/></a:xfrm>'
        '<a:prstGeom prst="rect"><a:avLst/></a:prstGeom></p:spPr>'
        '</p:pic>'
        '</p:spTree></p:cSld>'
        '<p:clrMapOvr><a:masterClrMapping/></p:clrMapOvr>'
        '</p:sld>'
    )


def _slide_rels_xml(idx: int) -> str:
    return (
        f'{_xml_header()}'
        f'<Relationships xmlns="{NS_PKG_REL}">'
        f'<Relationship Id="rId1" Type="{NS_R}/slideLayout" '
        'Target="../slideLayouts/slideLayout1.xml"/>'
        f'<Relationship Id="rId2" Type="{NS_R}/image" Target="../media/slide{idx}.png"/>'
        f'<Relationship Id="rId3" Type="{NS_R}/notesSlide" '
        f'Target="../notesSlides/notesSlide{idx}.xml"/>'
        '</Relationships>'
    )


def _notes_slide_xml(note_text: str) -> str:
    paragraphs = note_text.split('\n\n') if note_text else ['']
    para_xml = ''.join(
        f'<a:p><a:r><a:rPr lang="en-US" sz="1200" dirty="0"/>'
        f'<a:t>{xml_escape(para)}</a:t></a:r>'
        '<a:endParaRPr lang="en-US" dirty="0"/></a:p>'
        for para in paragraphs
    )
    return (
        f'{_xml_header()}'
        f'<p:notes xmlns:a="{NS_A}" xmlns:r="{NS_R}" xmlns:p="{NS_P}">'
        '<p:cSld><p:spTree>'
        '<p:nvGrpSpPr><p:cNvPr id="1" name=""/><p:cNvGrpSpPr/><p:nvPr/></p:nvGrpSpPr>'
        '<p:grpSpPr><a:xfrm><a:off x="0" y="0"/><a:ext cx="0" cy="0"/>'
        '<a:chOff x="0" y="0"/><a:chExt cx="0" cy="0"/></a:xfrm></p:grpSpPr>'
        '<p:sp>'
        '<p:nvSpPr><p:cNvPr id="2" name="Slide Image Placeholder"/>'
        '<p:cNvSpPr><a:spLocks noGrp="1" noRot="1" noChangeAspect="1"/></p:cNvSpPr>'
        '<p:nvPr><p:ph type="sldImg"/></p:nvPr></p:nvSpPr>'
        '<p:spPr/>'
        '</p:sp>'
        '<p:sp>'
        '<p:nvSpPr><p:cNvPr id="3" name="Notes Placeholder"/>'
        '<p:cNvSpPr><a:spLocks noGrp="1"/></p:cNvSpPr>'
        '<p:nvPr><p:ph type="body" idx="1"/></p:nvPr></p:nvSpPr>'
        '<p:spPr/>'
        f'<p:txBody><a:bodyPr/><a:lstStyle/>{para_xml}</p:txBody>'
        '</p:sp>'
        '</p:spTree></p:cSld>'
        '<p:clrMapOvr><a:masterClrMapping/></p:clrMapOvr>'
        '</p:notes>'
    )


def _notes_slide_rels_xml(idx: int) -> str:
    return (
        f'{_xml_header()}'
        f'<Relationships xmlns="{NS_PKG_REL}">'
        f'<Relationship Id="rId1" Type="{NS_R}/notesMaster" '
        'Target="../notesMasters/notesMaster1.xml"/>'
        f'<Relationship Id="rId2" Type="{NS_R}/slide" Target="../slides/slide{idx}.xml"/>'
        '</Relationships>'
    )


def _write_zip_entry(zf: zipfile.ZipFile, name: str, data: bytes) -> None:
    """Write a deterministic ZIP member with fixed timestamp and `0644` permissions."""
    info = zipfile.ZipInfo(name, date_time=ZIP_DATE)
    info.compress_type = zipfile.ZIP_DEFLATED
    info.external_attr = 0o644 << 16
    zf.writestr(info, data)


def package_pptx(
    png_paths: Sequence[Path],
    notes: Sequence[str],
    pptx_path: Path,
    palette: ThemePalette,
    *,
    title: str,
) -> None:
    """Assemble a deterministic 16:9 OOXML `.pptx` from slide PNGs and presenter notes."""
    if not png_paths:
        msg = f'No slide PNG images provided for {pptx_path.name}.'
        raise ValueError(msg)
    if len(png_paths) != len(notes):
        msg = (
            f'Slide count mismatch for {pptx_path.name}: '
            f'{len(png_paths)} images vs {len(notes)} notes.'
        )
        raise ValueError(msg)

    slide_count = len(png_paths)
    static_entries: tuple[tuple[str, str], ...] = (
        ('[Content_Types].xml', _content_types_xml(slide_count)),
        ('_rels/.rels', _root_rels_xml()),
        ('docProps/core.xml', _core_props_xml(title)),
        ('docProps/app.xml', _app_props_xml(slide_count)),
        ('ppt/presentation.xml', _presentation_xml(slide_count)),
        ('ppt/_rels/presentation.xml.rels', _presentation_rels_xml(slide_count)),
        ('ppt/presProps.xml', _pres_props_xml()),
        ('ppt/tableStyles.xml', _table_styles_xml()),
        ('ppt/theme/theme1.xml', _theme_xml(palette, name='BotgePrism')),
        ('ppt/theme/theme2.xml', _theme_xml(NOTES_THEME, name='BotgeNotes')),
        ('ppt/slideMasters/slideMaster1.xml', _slide_master_xml()),
        ('ppt/slideMasters/_rels/slideMaster1.xml.rels', _slide_master_rels_xml()),
        ('ppt/slideLayouts/slideLayout1.xml', _slide_layout_xml()),
        ('ppt/slideLayouts/_rels/slideLayout1.xml.rels', _slide_layout_rels_xml()),
        ('ppt/notesMasters/notesMaster1.xml', _notes_master_xml()),
        ('ppt/notesMasters/_rels/notesMaster1.xml.rels', _notes_master_rels_xml()),
    )
    pptx_path.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(pptx_path, 'w') as zf:
        for member, content in static_entries:
            _write_zip_entry(zf, member, content.encode('utf-8'))
        for idx, (png_path, note_text) in enumerate(zip(png_paths, notes, strict=True), start=1):
            _write_zip_entry(zf, f'ppt/media/slide{idx}.png', png_path.read_bytes())
            _write_zip_entry(zf, f'ppt/slides/slide{idx}.xml', _slide_xml(idx).encode('utf-8'))
            _write_zip_entry(
                zf,
                f'ppt/slides/_rels/slide{idx}.xml.rels',
                _slide_rels_xml(idx).encode('utf-8'),
            )
            _write_zip_entry(
                zf,
                f'ppt/notesSlides/notesSlide{idx}.xml',
                _notes_slide_xml(note_text).encode('utf-8'),
            )
            _write_zip_entry(
                zf,
                f'ppt/notesSlides/_rels/notesSlide{idx}.xml.rels',
                _notes_slide_rels_xml(idx).encode('utf-8'),
            )


def _local_name(tag: str) -> str:
    return tag.split('}', 1)[1] if '}' in tag else tag


def _check_xml_and_rels(
    zf: zipfile.ZipFile,
    names: set[str],
) -> tuple[dict[str, ET.Element], dict[str, dict[str, tuple[str, str]]], list[str]]:
    """Parse all `.xml`/`.rels` parts, verify unique rel IDs, resolved targets, and orphans."""
    findings: list[str] = []
    parsed: dict[str, ET.Element] = {}
    rels_map: dict[str, dict[str, tuple[str, str]]] = {}
    referenced: set[str] = {'[Content_Types].xml', '_rels/.rels'}

    for name in sorted(names):
        if not name.endswith(('.xml', '.rels')):
            continue
        try:
            # Auditing locally generated OOXML archives (no network/untrusted input).
            root = ET.fromstring(zf.read(name).decode('utf-8'))  # noqa: S314
        except (UnicodeDecodeError, ET.ParseError) as exc:
            findings.append(f'{name}: invalid XML ({exc})')
            continue
        parsed[name] = root
        if not name.endswith('.rels'):
            continue
        referenced.add(name)
        base = '' if name == '_rels/.rels' else posixpath.dirname(posixpath.dirname(name))
        seen_ids: dict[str, tuple[str, str]] = {}
        for rel in root:
            rid = rel.attrib.get('Id', '')
            rtype = rel.attrib.get('Type', '')
            target = rel.attrib.get('Target', '')
            if rid in seen_ids:
                findings.append(f'{name}: duplicate relationship Id {rid!r}')
                continue
            resolved = posixpath.normpath(posixpath.join(base, target)).lstrip('/')
            if resolved not in names:
                findings.append(f'{name}: broken target {target!r} -> {resolved!r}')
            else:
                referenced.add(resolved)
            seen_ids[rid] = (rtype, resolved)
        rels_map[name] = seen_ids

    findings.extend(f'{orphan}: orphaned package part' for orphan in sorted(names - referenced))
    return parsed, rels_map, findings


def _check_content_types(parsed: dict[str, ET.Element], names: set[str]) -> list[str]:
    ct = parsed.get('[Content_Types].xml')
    if ct is None:
        return ['Missing [Content_Types].xml']
    overrides = {
        el.attrib.get('PartName', '').lstrip('/') for el in ct if el.tag.endswith('Override')
    }
    xml_parts = {name for name in names if name.endswith('.xml') and name != '[Content_Types].xml'}
    findings = [
        f'[Content_Types].xml: missing override for {p}' for p in sorted(xml_parts - overrides)
    ]
    findings.extend(
        f'[Content_Types].xml: dangling override for {p}' for p in sorted(overrides - xml_parts)
    )
    return findings


def _check_presentation(
    parsed: dict[str, ET.Element],
    rels_map: dict[str, dict[str, tuple[str, str]]],
) -> list[str]:
    pres = parsed.get('ppt/presentation.xml')
    if pres is None:
        return ['Missing ppt/presentation.xml']
    findings: list[str] = []
    tags = [_local_name(child.tag) for child in pres]
    if tuple(tag for tag in tags if tag in EXPECTED_PRES_ORDER) != EXPECTED_PRES_ORDER:
        findings.append(f'ppt/presentation.xml: invalid child order {tags}')

    sld_sz = pres.find(f'{P_TAG}sldSz')
    if (
        sld_sz is None
        or sld_sz.attrib.get('cx') != str(SLIDE_WIDTH_EMU)
        or sld_sz.attrib.get('cy') != str(SLIDE_HEIGHT_EMU)
        or 'type' in sld_sz.attrib
    ):
        attrs = None if sld_sz is None else sld_sz.attrib
        findings.append(f'ppt/presentation.xml: invalid sldSz {attrs}')

    pres_rels = rels_map.get('ppt/_rels/presentation.xml.rels', {})
    for master in pres.findall(f'{P_TAG}sldMasterIdLst/{P_TAG}sldMasterId'):
        mid = int(master.attrib.get('id', '0'))
        if mid < MIN_SLIDE_MASTER_ID:
            findings.append(f'ppt/presentation.xml: sldMasterId {mid} < {MIN_SLIDE_MASTER_ID}')

    seen_ids: set[int] = set()
    for sld in pres.findall(f'{P_TAG}sldIdLst/{P_TAG}sldId'):
        sid = int(sld.attrib.get('id', '0'))
        rid = sld.attrib.get(f'{R_TAG}id', '')
        if sid < MIN_SLIDE_ID or sid in seen_ids:
            findings.append(f'ppt/presentation.xml: invalid or duplicate sldId {sid}')
        seen_ids.add(sid)
        if pres_rels.get(rid, ('', ''))[0] != f'{NS_R}/slide':
            findings.append(f'ppt/presentation.xml: sldId {sid} references invalid rId {rid!r}')
    return findings


def _check_theme(part: str, theme: ET.Element | None) -> list[str]:
    if theme is None:
        return [f'Missing {part}']
    findings: list[str] = []
    elements = theme.find(f'{A_TAG}themeElements')
    if elements is None:
        return [f'{part}: missing a:themeElements']
    clr = elements.find(f'{A_TAG}clrScheme')
    clr_tags = [] if clr is None else [_local_name(child.tag) for child in clr]
    if tuple(clr_tags) != EXPECTED_CLR_TAGS:
        findings.append(f'{part}: clrScheme tags mismatch ({clr_tags})')
    fonts = elements.find(f'{A_TAG}fontScheme')
    for group in ('majorFont', 'minorFont'):
        node = None if fonts is None else fonts.find(f'{A_TAG}{group}')
        present: set[str] = set() if node is None else {_local_name(child.tag) for child in node}
        if not {'latin', 'ea', 'cs'}.issubset(present):
            findings.append(f'{part}: {group} missing latin/ea/cs')
    fmt = elements.find(f'{A_TAG}fmtScheme')
    for tag in EXPECTED_FMT_LISTS:
        lst = None if fmt is None else fmt.find(f'{A_TAG}{tag}')
        if lst is None or len(list(lst)) < MIN_FMT_ENTRIES:
            findings.append(f'{part}: {tag} requires >= {MIN_FMT_ENTRIES} entries')
    return findings


def _check_masters(
    parsed: dict[str, ET.Element],
    rels_map: dict[str, dict[str, tuple[str, str]]],
) -> list[str]:
    findings: list[str] = []
    sm_theme = next(
        (
            target
            for rtype, target in rels_map.get(
                'ppt/slideMasters/_rels/slideMaster1.xml.rels', {}
            ).values()
            if rtype == f'{NS_R}/theme'
        ),
        None,
    )
    nm_theme = next(
        (
            target
            for rtype, target in rels_map.get(
                'ppt/notesMasters/_rels/notesMaster1.xml.rels', {}
            ).values()
            if rtype == f'{NS_R}/theme'
        ),
        None,
    )
    if not sm_theme or not nm_theme or sm_theme == nm_theme:
        findings.append(
            f'slideMaster1 and notesMaster1 must use distinct themes ({sm_theme} vs {nm_theme})'
        )
    findings.extend(_check_theme(sm_theme or 'ppt/theme/theme1.xml', parsed.get(sm_theme or '')))
    findings.extend(_check_theme(nm_theme or 'ppt/theme/theme2.xml', parsed.get(nm_theme or '')))

    sm = parsed.get('ppt/slideMasters/slideMaster1.xml')
    if sm is None:
        findings.append('Missing ppt/slideMasters/slideMaster1.xml')
    else:
        if sm.find(f'{P_TAG}cSld/{P_TAG}bg') is None:
            findings.append('slideMaster1.xml: missing p:bg')
        findings.extend(
            f'slideMaster1.xml: {style} missing a:lvl1pPr'
            for style in ('titleStyle', 'bodyStyle', 'otherStyle')
            if sm.find(f'{P_TAG}txStyles/{P_TAG}{style}/{A_TAG}lvl1pPr') is None
        )

    nm = parsed.get('ppt/notesMasters/notesMaster1.xml')
    if nm is None:
        findings.append('Missing ppt/notesMasters/notesMaster1.xml')
    else:
        if nm.find(f'{P_TAG}cSld/{P_TAG}bg') is None:
            findings.append('notesMaster1.xml: missing p:bg')
        phs = {
            (ph.attrib.get('type', ''), ph.attrib.get('idx', ''))
            for ph in nm.findall(f'.//{P_TAG}ph')
        }
        if not {('sldImg', ''), ('body', '1')}.issubset(phs):
            findings.append(f'notesMaster1.xml: missing required placeholders ({phs})')
        if nm.find(f'{P_TAG}notesStyle/{A_TAG}lvl1pPr') is None:
            findings.append('notesMaster1.xml: notesStyle missing a:lvl1pPr')
    return findings


def _check_slide_entries(
    slides: Sequence[str],
    parsed: dict[str, ET.Element],
    rels_map: dict[str, dict[str, tuple[str, str]]],
) -> list[str]:
    findings: list[str] = []
    required_rels = (f'{NS_R}/slideLayout', f'{NS_R}/image', f'{NS_R}/notesSlide')
    for sname in slides:
        sroot = parsed.get(sname)
        if sroot is None:
            continue
        ids = [el.attrib.get('id', '') for el in sroot.findall(f'.//{P_TAG}cNvPr')]
        if len(ids) != len(set(ids)):
            findings.append(f'{sname}: duplicate cNvPr id')
        rels_name = sname.replace('ppt/slides/', 'ppt/slides/_rels/') + '.rels'
        rel_types = {rtype for rtype, _ in rels_map.get(rels_name, {}).values()}
        findings.extend(
            f'{rels_name}: missing {required}'
            for required in required_rels
            if required not in rel_types
        )
    return findings


def _check_slides_and_notes(
    zf: zipfile.ZipFile,
    parsed: dict[str, ET.Element],
    rels_map: dict[str, dict[str, tuple[str, str]]],
    names: set[str],
) -> list[str]:
    findings: list[str] = []
    slides = sorted(n for n in names if SLIDE_PART_RE.fullmatch(n))
    notes = sorted(n for n in names if NOTES_PART_RE.fullmatch(n))
    media = sorted(n for n in names if MEDIA_PART_RE.fullmatch(n))
    if not slides or not (len(slides) == len(notes) == len(media)):
        findings.append(
            f'Count mismatch: {len(slides)} slides, {len(notes)} notes, {len(media)} media'
        )
    app = parsed.get('docProps/app.xml')
    if app is None:
        findings.append('Missing docProps/app.xml')
    else:
        if app.findtext(f'{EP_TAG}Slides') != str(len(slides)):
            findings.append('docProps/app.xml: Slides count mismatch')
        if app.findtext(f'{EP_TAG}Notes') != str(len(notes)):
            findings.append('docProps/app.xml: Notes count mismatch')

    findings.extend(_check_slide_entries(slides, parsed, rels_map))
    findings.extend(
        f'{mname}: invalid PNG signature'
        for mname in media
        if not zf.read(mname).startswith(PNG_SIGNATURE)
    )
    findings.extend(
        f'{nname}: empty speaker notes'
        for nname in notes
        if (nroot := parsed.get(nname)) is not None
        and not ''.join(el.text or '' for el in nroot.iter(f'{A_TAG}t')).strip()
    )
    return findings


def audit_pptx(pptx_path: Path) -> list[str]:
    """Validate an ECMA-376 `.pptx` archive and return a list of findings (empty if valid)."""
    if not pptx_path.is_file():
        return [f'Missing PPTX file: {pptx_path}']
    try:
        zf_ctx = zipfile.ZipFile(pptx_path)
    except zipfile.BadZipFile as exc:
        return [f'{pptx_path.name}: invalid ZIP archive ({exc})']

    with zf_ctx as zf:
        names = set(zf.namelist())
        for required in ('[Content_Types].xml', '_rels/.rels', 'docProps/core.xml'):
            if required not in names:
                return [f'{pptx_path.name}: missing required root part {required}']
        parsed, rels_map, findings = _check_xml_and_rels(zf, names)
        findings.extend(_check_content_types(parsed, names))
        findings.extend(_check_presentation(parsed, rels_map))
        findings.extend(_check_masters(parsed, rels_map))
        findings.extend(_check_slides_and_notes(zf, parsed, rels_map, names))
        return findings
