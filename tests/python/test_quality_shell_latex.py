"""Tests for `botge_dev.quality.shell` and `botge_dev.quality.latex`."""

import subprocess
from pathlib import Path
from typing import cast
from unittest.mock import patch

import pytest
from botge_dev.quality import latex, shell


def test_find_shell_scripts_and_lint_shell(tmp_path: Path) -> None:
    """Discover shell-shebang files, skip `_` dirs, and invoke ShellCheck."""
    (tmp_path / 'scripts').mkdir()
    (tmp_path / 'scripts' / 'ok.sh').write_text('#!/bin/bash\necho hi\n', encoding='utf-8')
    (tmp_path / 'scripts' / 'ignore.py').write_text('#!/usr/bin/env python3\n', encoding='utf-8')
    (tmp_path / 'scripts' / '__pycache__').mkdir()
    (tmp_path / 'scripts' / '__pycache__' / 'skip.sh').write_text('#!/bin/sh\n', encoding='utf-8')
    (tmp_path / '.husky' / '_').mkdir(parents=True)
    (tmp_path / '.husky' / '_' / 'skip.sh').write_text('#!/bin/sh\n', encoding='utf-8')
    (tmp_path / '.husky' / 'pre-commit').write_text('#!/bin/sh\necho hook\n', encoding='utf-8')
    (tmp_path / 'docker' / 'sandbox-kits' / 'core').mkdir(parents=True)
    (tmp_path / 'docker' / 'sandbox-kits' / 'core' / 'install.sh').write_text(
        '#!/usr/bin/env bash\necho install\n', encoding='utf-8'
    )

    found = shell.find_shell_scripts(tmp_path)
    assert [p.relative_to(tmp_path).as_posix() for p in found] == [
        'scripts/ok.sh',
        '.husky/pre-commit',
        'docker/sandbox-kits/core/install.sh',
    ]

    with patch.object(shell.shutil, 'which', return_value=None):
        assert shell.lint_shell(tmp_path) == 1

    with (
        patch.object(shell.shutil, 'which', return_value='/usr/bin/shellcheck'),
        patch.object(
            shell.subprocess,
            'run',
            return_value=subprocess.CompletedProcess(['shellcheck'], 0),
        ) as run_mock,
    ):
        assert shell.lint_shell(tmp_path) == 0
        assert run_mock.call_args.args[0] == (
            '/usr/bin/shellcheck',
            'scripts/ok.sh',
            '.husky/pre-commit',
            'docker/sandbox-kits/core/install.sh',
        )

    empty_root = tmp_path / 'empty'
    empty_root.mkdir()
    with patch.object(shell.shutil, 'which', return_value='/usr/bin/shellcheck'):
        assert shell.lint_shell(empty_root) == 0


def test_shell_command(tmp_path: Path) -> None:
    """`shell_command` exits with `lint_shell` status."""
    with (
        patch.object(shell, 'repo_root', return_value=tmp_path),
        patch.object(shell, 'lint_shell', return_value=2),
        pytest.raises(SystemExit) as exc,
    ):
        shell.shell_command()
    assert exc.value.code == 2


def _seed_latex_tree(tmp_path: Path) -> None:
    sty_path = tmp_path / latex.STYLE_FILE
    sty_path.parent.mkdir(parents=True, exist_ok=True)
    sty_path.write_text('\\NeedsTeXFormat{LaTeX2e}\n', encoding='utf-8')
    xmas_sty = tmp_path / latex.CHRISTMAS_STYLE_FILE
    xmas_sty.write_text('\\NeedsTeXFormat{LaTeX2e}\n', encoding='utf-8')
    preamble = '\n'.join(latex.REQUIRED_PREAMBLE)
    for rel in latex.TEX_FILES:
        tex_path = tmp_path / rel
        tex_path.parent.mkdir(parents=True, exist_ok=True)
        tex_path.write_text(
            f'{preamble}\n\\hypersetup{{pdftitle={{Spec Title}}}}\n\\documentclass{{article}}\n',
            encoding='utf-8',
        )
        (tex_path.parent / f'{tex_path.stem}.pdf').write_bytes(b'%PDF-1.7\n')
        if rel in latex.CHRISTMAS_TEX_FILES:
            (tex_path.parent / f'{tex_path.stem}-christmas.pdf').write_bytes(b'%PDF-1.7\n')


def _which_tool(name: str) -> str:
    return f'/usr/bin/{name}'


SAMPLE_PDFINFO = 'Title: Spec Title\nAuthor: Botge\nPages: 3\nProducer: pdfTeX\n'
SAMPLE_PDFFONTS = (
    'name                         type              encoding         emb sub uni object ID\n'
    '---------------------------- ----------------- ---------------- --- --- --- ---------\n'
    'NGUOMX+LMRoman10-Regular     Type 1            Custom           yes yes yes     12  0\n'
)


def _fake_latex_stdout(cmd: tuple[str, ...]) -> str:
    if cmd[0].endswith('pdftotext'):
        return 'Spec Title\nAppendix A Formal Proof Inventory\n'
    if cmd[0].endswith('pdfinfo'):
        return SAMPLE_PDFINFO
    if cmd[0].endswith('pdffonts'):
        return SAMPLE_PDFFONTS
    return ''


def test_check_latex_success_and_tool_failures(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Run static audit, ChkTeX, LaCheck, hardened builds, PDF check, and reject failures."""
    _seed_latex_tree(tmp_path)
    monkeypatch.delenv('CI', raising=False)
    monkeypatch.setenv('TEXINPUTS', '/existing/tex:')
    seen_cmds: list[tuple[str, ...]] = []
    seen_envs: list[tuple[object, object, object]] = []

    def fake_run(cmd: tuple[str, ...], **kwargs: object) -> subprocess.CompletedProcess[str]:
        seen_cmds.append(tuple(cmd))
        if cmd[0].endswith('latexmk'):
            env = kwargs.get('env')
            assert isinstance(env, dict)
            typed_env = cast('dict[str, str]', env)
            seen_envs.append(
                (
                    typed_env.get('TEXINPUTS'),
                    typed_env.get('shell_escape'),
                    typed_env.get('openout_any'),
                )
            )
            aux_arg = next(arg for arg in cmd if arg.startswith('-auxdir='))
            out_arg = next(arg for arg in cmd if arg.startswith('-outdir='))
            aux_dir = Path(aux_arg.split('=', 1)[1])
            out_dir = Path(out_arg.split('=', 1)[1])
            job_arg = next((arg for arg in cmd if arg.startswith('-jobname=')), None)
            stem = job_arg.split('=', 1)[1] if job_arg is not None else Path(cmd[-1]).stem
            (aux_dir / f'{stem}.log').write_text('No complaints by nag.\n', encoding='utf-8')
            (out_dir / f'{stem}.pdf').write_bytes(b'%PDF-1.7\n')
        return subprocess.CompletedProcess(cmd, 0, _fake_latex_stdout(cmd), '')

    light_out = tmp_path / 'light-out'
    with (
        patch.object(latex.shutil, 'which', side_effect=_which_tool),
        patch.object(latex.subprocess, 'run', side_effect=fake_run),
    ):
        latex.check_latex(tmp_path, light_out=light_out, check_fresh=True)
    count = len(latex.TEX_FILES)
    xmas_count = len(latex.CHRISTMAS_TEX_FILES)
    total_builds = count + xmas_count
    assert len(seen_cmds) == 12 * count + 10 * xmas_count
    assert sum(1 for c in seen_cmds if c[0].endswith('chktex')) == count
    assert sum(1 for c in seen_cmds if c[0].endswith('lacheck')) == count
    assert sum(1 for c in seen_cmds if c[0].endswith('pdftotext')) == 3 * total_builds
    assert sum(1 for c in seen_cmds if c[0].endswith('pdfinfo')) == 3 * total_builds
    assert sum(1 for c in seen_cmds if c[0].endswith('pdffonts')) == 2 * total_builds
    latexmk_cmds = [c for c in seen_cmds if c[0].endswith('latexmk')]
    assert len(latexmk_cmds) == 2 * total_builds
    assert all('-norc' in c and '-no-shell-escape' in c for c in latexmk_cmds)
    expected_texinputs = f'{tmp_path / "docs" / "latex"}:/existing/tex:'
    assert seen_envs == [(expected_texinputs, 'f', 'p')] * (2 * total_builds)
    assert sum(1 for c in latexmk_cmds if '-usepretex' not in ' '.join(c)) == count
    assert sum(1 for c in latexmk_cmds if r'-usepretex=\def\BotgeDarkMode{0}' in c) == count
    assert (
        sum(1 for c in latexmk_cmds if r'-usepretex=\def\BotgeChristmasMode{1}' in c) == xmas_count
    )
    assert (
        sum(
            1
            for c in latexmk_cmds
            if r'-usepretex=\def\BotgeDarkMode{0}\def\BotgeChristmasMode{1}' in c
        )
        == xmas_count
    )
    for rel in latex.TEX_FILES:
        stem = Path(rel).stem
        assert (light_out / f'{stem}-light.pdf').is_file()
        if rel in latex.CHRISTMAS_TEX_FILES:
            assert not (light_out / f'{stem}-christmas-light.pdf').exists()
            assert any(f'-jobname={stem}-christmas' in c for c in latexmk_cmds)


def test_check_latex_tool_and_log_failures(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Reject missing TeX tools, LaCheck warnings, ChkTeX errors, and invalid logs."""
    _seed_latex_tree(tmp_path)
    monkeypatch.delenv('CI', raising=False)
    with (
        patch.object(latex.shutil, 'which', return_value=None),
        pytest.raises(SystemExit, match='Missing chktex'),
    ):
        latex.check_latex(tmp_path)

    def lacheck_warn(cmd: tuple[str, ...], **_kwargs: object) -> subprocess.CompletedProcess[str]:
        if cmd[0].endswith('lacheck'):
            return subprocess.CompletedProcess(cmd, 0, 'warning line\n', '')
        return subprocess.CompletedProcess(cmd, 0, '', '')

    with (
        patch.object(latex.shutil, 'which', side_effect=_which_tool),
        patch.object(latex.subprocess, 'run', side_effect=lacheck_warn),
        pytest.raises(SystemExit),
    ):
        latex.check_latex(tmp_path)

    bad_log = tmp_path / 'bad.log'
    bad_log.write_text('everything fine\n', encoding='utf-8')
    with pytest.raises(SystemExit, match='Expected nag confirmation'):
        latex.audit_log(bad_log)

    warn_log = tmp_path / 'warn.log'
    warn_log.write_text('No complaints by nag.\nOverfull \\hbox\n', encoding='utf-8')
    with pytest.raises(SystemExit) as exc:
        latex.audit_log(warn_log)
    assert exc.value.code == 1

    ok_log = tmp_path / 'ok.log'
    ok_log.write_text(
        'No complaints by nag.\nPackage epstopdf Warning: Shell escape feature is not enabled.\n',
        encoding='utf-8',
    )
    latex.audit_log(ok_log)

    with (
        patch.object(latex.shutil, 'which', side_effect=_which_tool),
        patch.object(
            latex.subprocess,
            'run',
            return_value=subprocess.CompletedProcess(['chktex'], 3, '', ''),
        ),
        pytest.raises(SystemExit) as chk_exc,
    ):
        latex.check_latex(tmp_path)
    assert chk_exc.value.code == 3


def test_check_latex_without_poppler(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Allow local PDF fallback without Poppler, while CI requires Poppler tools."""
    _seed_latex_tree(tmp_path)
    monkeypatch.delenv('CI', raising=False)
    monkeypatch.delenv('TEXINPUTS', raising=False)
    seen_cmds: list[tuple[str, ...]] = []

    def fake_run(cmd: tuple[str, ...], **_kwargs: object) -> subprocess.CompletedProcess[str]:
        seen_cmds.append(tuple(cmd))
        if cmd[0].endswith('latexmk'):
            aux_arg = next(arg for arg in cmd if arg.startswith('-auxdir='))
            out_arg = next(arg for arg in cmd if arg.startswith('-outdir='))
            aux_dir = Path(aux_arg.split('=', 1)[1])
            out_dir = Path(out_arg.split('=', 1)[1])
            job_arg = next((arg for arg in cmd if arg.startswith('-jobname=')), None)
            stem = job_arg.split('=', 1)[1] if job_arg is not None else Path(cmd[-1]).stem
            (aux_dir / f'{stem}.log').write_text('No complaints by nag.\n', encoding='utf-8')
            (out_dir / f'{stem}.pdf').write_bytes(b'%PDF-1.7\n')
        return subprocess.CompletedProcess(cmd, 0, '', '')

    def which_without_poppler(name: str) -> str | None:
        return None if name in {'pdftotext', 'pdfinfo', 'pdffonts'} else _which_tool(name)

    with (
        patch.object(latex.shutil, 'which', side_effect=which_without_poppler),
        patch.object(latex.subprocess, 'run', side_effect=fake_run),
    ):
        latex.check_latex(tmp_path)
    assert len(seen_cmds) == 4 * len(latex.TEX_FILES) + 2 * len(latex.CHRISTMAS_TEX_FILES)

    with (
        patch.object(latex.shutil, 'which', side_effect=which_without_poppler),
        pytest.raises(SystemExit, match='install poppler-utils'),
    ):
        latex.resolve_poppler(ci=True)


def test_audit_tex_source_and_audit_pdf(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    """Audit `.tex` hygiene, preamble directives, safety, labels, citations, and PDF checks."""
    preamble = '\n'.join(latex.REQUIRED_PREAMBLE)
    valid_tex = tmp_path / 'valid.tex'
    valid_tex.write_text(
        f'{preamble}\n'
        '\\documentclass{article}\n'
        '% \\write18{ignored in comment}\n'
        '\\begin{document}\n'
        'See~\\cite{refA, refB}.\n'
        '\\label{sec:one}\n'
        '\\bibitem{refA} First.\n'
        '\\bibitem[B]{refB} Second.\n'
        '\\end{document}\n',
        encoding='utf-8',
    )
    latex.audit_tex_source(valid_tex)

    bad_tex = tmp_path / 'bad.tex'
    bad_tex.write_bytes(
        b'\\documentclass{article}\r\n'
        b'\t\\write18{echo pwn} \r\n'
        b'\\label{dup}\\label{dup}\n'
        b'\\bibitem{orphan} Uncited.\n'
    )
    with pytest.raises(SystemExit) as tex_exc:
        latex.audit_tex_source(bad_tex)
    assert tex_exc.value.code == 1
    err = capsys.readouterr().err
    assert 'CRLF line endings found' in err
    assert 'tab indentation found' in err
    assert 'trailing whitespace found' in err
    assert 'missing required preamble directive' in err
    assert 'shell-escape primitive forbidden' in err
    assert 'duplicate \\label{dup}' in err
    assert 'uncited \\bibitem{orphan}' in err

    no_poppler = latex.PopplerTools(pdftotext=None, pdfinfo=None, pdffonts=None)
    missing_pdf = tmp_path / 'missing.pdf'
    with pytest.raises(SystemExit) as miss_exc:
        latex.audit_pdf(missing_pdf, no_poppler)
    assert miss_exc.value.code == 1
    assert 'Missing or invalid PDF header' in capsys.readouterr().err

    bad_header = tmp_path / 'bad.pdf'
    bad_header.write_bytes(b'NOTPDF')
    with pytest.raises(SystemExit) as hdr_exc:
        latex.audit_pdf(bad_header, no_poppler)
    assert hdr_exc.value.code == 1

    good_pdf = tmp_path / 'good.pdf'
    good_pdf.write_bytes(b'%PDF-1.7\n')
    latex.audit_pdf(good_pdf, no_poppler)

    only_text = latex.PopplerTools(pdftotext='/usr/bin/pdftotext', pdfinfo=None, pdffonts=None)
    with (
        patch.object(
            latex.subprocess,
            'run',
            return_value=subprocess.CompletedProcess(['pdftotext'], 2, '', 'bad pdf\n'),
        ),
        pytest.raises(SystemExit) as pt_exc,
    ):
        latex.audit_pdf(good_pdf, only_text)
    assert pt_exc.value.code == 2
    assert 'bad pdf' in capsys.readouterr().err

    with (
        patch.object(
            latex.subprocess,
            'run',
            return_value=subprocess.CompletedProcess(['pdftotext'], 0, 'See Section ??\n', ''),
        ),
        pytest.raises(SystemExit) as ref_exc,
    ):
        latex.audit_pdf(good_pdf, only_text)
    assert ref_exc.value.code == 1
    assert 'Unresolved reference marker' in capsys.readouterr().err


def test_audit_pdf_metadata_fonts_and_freshness(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Enforce pdfinfo metadata invariants, embedded fonts, and committed PDF freshness."""
    good_pdf = tmp_path / 'good.pdf'
    good_pdf.write_bytes(b'%PDF-1.7\n')
    only_info = latex.PopplerTools(pdftotext=None, pdfinfo='/usr/bin/pdfinfo', pdffonts=None)
    for bad_info in (
        'Title: X\nAuthor: Y\nPages: 1\nCreationDate: today\n',
        'Title: \nAuthor: Y\nPages: 1\n',
        'Title: X\nAuthor: Y\nPages: 0\n',
    ):
        with (
            patch.object(
                latex.subprocess,
                'run',
                return_value=subprocess.CompletedProcess(['pdfinfo'], 0, bad_info, ''),
            ),
            pytest.raises(SystemExit) as info_exc,
        ):
            latex.audit_pdf(good_pdf, only_info)
        assert info_exc.value.code == 1
    capsys.readouterr()

    with (
        patch.object(
            latex.subprocess,
            'run',
            return_value=subprocess.CompletedProcess(['pdfinfo'], 3, '', 'info fail\n'),
        ),
        pytest.raises(SystemExit) as info_fail,
    ):
        latex.audit_pdf(good_pdf, only_info)
    assert info_fail.value.code == 3
    assert 'info fail' in capsys.readouterr().err

    only_fonts = latex.PopplerTools(pdftotext=None, pdfinfo=None, pdffonts='/usr/bin/pdffonts')
    bad_type3 = (
        'name type encoding emb sub uni object ID\n'
        '---- ------ -------- --- --- --- ---------\n'
        'F1   Type 3 Custom   yes yes yes     5   0\n'
    )
    bad_unemb = (
        'name type encoding emb sub uni object ID\n'
        '---- ------ -------- --- --- --- ---------\n'
        'F1   Type 1 Custom   no  yes yes     5   0\n'
    )
    for font_out in ('bad table\n', '---- --- --- --- ---\n', bad_type3, bad_unemb):
        with (
            patch.object(
                latex.subprocess,
                'run',
                return_value=subprocess.CompletedProcess(['pdffonts'], 0, font_out, ''),
            ),
            pytest.raises(SystemExit) as font_exc,
        ):
            latex.audit_pdf(good_pdf, only_fonts)
        assert font_exc.value.code == 1
    capsys.readouterr()

    with (
        patch.object(
            latex.subprocess,
            'run',
            return_value=subprocess.CompletedProcess(['pdffonts'], 4, '', 'fonts fail\n'),
        ),
        pytest.raises(SystemExit) as fonts_fail,
    ):
        latex.audit_pdf(good_pdf, only_fonts)
    assert fonts_fail.value.code == 4
    assert 'fonts fail' in capsys.readouterr().err

    no_poppler = latex.PopplerTools(pdftotext=None, pdfinfo=None, pdffonts=None)
    only_text = latex.PopplerTools(pdftotext='/usr/bin/pdftotext', pdfinfo=None, pdffonts=None)
    tex_file = tmp_path / 'paper.tex'
    tex_file.write_text('\\hypersetup{pdftitle={My Paper}}\n', encoding='utf-8')
    latex.audit_committed_pdf_freshness(tex_file, good_pdf, no_poppler)

    missing = tmp_path / 'absent.pdf'
    with pytest.raises(SystemExit):
        latex.audit_committed_pdf_freshness(tex_file, missing, only_text)

    with (
        patch.object(
            latex.subprocess,
            'run',
            return_value=subprocess.CompletedProcess(['pdfinfo'], 0, 'Title: Old Paper\n', ''),
        ),
        pytest.raises(SystemExit) as stale_title_exc,
    ):
        latex.audit_committed_pdf_freshness(tex_file, good_pdf, only_info)
    assert stale_title_exc.value.code == 1
    assert 'Stale committed PDF' in capsys.readouterr().err

    with patch.object(latex.shutil, 'which', side_effect=_which_tool):
        assert latex.resolve_poppler(ci=True) == latex.PopplerTools(
            pdftotext='/usr/bin/pdftotext',
            pdfinfo='/usr/bin/pdfinfo',
            pdffonts='/usr/bin/pdffonts',
        )

    tex_no_title = tmp_path / 'no-title.tex'
    tex_no_title.write_text('\\documentclass{article}\n', encoding='utf-8')
    with pytest.raises(SystemExit) as no_title_exc:
        latex.audit_committed_pdf_freshness(tex_no_title, good_pdf, only_info)
    assert no_title_exc.value.code == 1
    assert 'Missing pdftitle' in capsys.readouterr().err

    with patch.object(
        latex.subprocess,
        'run',
        return_value=subprocess.CompletedProcess(
            ['pdfinfo'], 0, 'Title: My Paper\nignored line\n', ''
        ),
    ):
        latex.audit_committed_pdf_freshness(tex_file, good_pdf, only_info)

    with (
        patch.object(
            latex.subprocess,
            'run',
            return_value=subprocess.CompletedProcess(['pdftotext'], 0, 'No appendix here\n', ''),
        ),
        pytest.raises(SystemExit) as stale_exc,
    ):
        latex.audit_committed_pdf_freshness(tex_file, good_pdf, only_text)
    assert stale_exc.value.code == 1
    assert 'Stale committed PDF' in capsys.readouterr().err


def test_check_latex_build_failures_and_artifacts(
    tmp_path: Path, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    """Print log tails on dark/light `latexmk` failures and reject stray doc files."""
    _seed_latex_tree(tmp_path)
    monkeypatch.delenv('CI', raising=False)

    def dark_fail(cmd: tuple[str, ...], **_kwargs: object) -> subprocess.CompletedProcess[str]:
        if cmd[0].endswith('latexmk'):
            aux_arg = next(arg for arg in cmd if arg.startswith('-auxdir='))
            aux_dir = Path(aux_arg.split('=', 1)[1])
            stem = Path(cmd[-1]).stem
            (aux_dir / f'{stem}.log').write_text('! Emergency stop.\n', encoding='utf-8')
            return subprocess.CompletedProcess(cmd, 4, '', '')
        return subprocess.CompletedProcess(cmd, 0, '', '')

    with (
        patch.object(latex.shutil, 'which', side_effect=_which_tool),
        patch.object(latex.subprocess, 'run', side_effect=dark_fail),
        pytest.raises(SystemExit) as dark_exc,
    ):
        latex.check_latex(tmp_path)
    assert dark_exc.value.code == 4
    assert '! Emergency stop.' in capsys.readouterr().err

    def light_fail(cmd: tuple[str, ...], **_kwargs: object) -> subprocess.CompletedProcess[str]:
        if cmd[0].endswith('latexmk'):
            aux_arg = next(arg for arg in cmd if arg.startswith('-auxdir='))
            aux_dir = Path(aux_arg.split('=', 1)[1])
            stem = Path(cmd[-1]).stem
            if any(arg.startswith('-usepretex=') for arg in cmd):
                (aux_dir / f'{stem}.log').write_text('! Light mode error.\n', encoding='utf-8')
                return subprocess.CompletedProcess(cmd, 5, '', '')
            (aux_dir / f'{stem}.log').write_text('No complaints by nag.\n', encoding='utf-8')
        return subprocess.CompletedProcess(cmd, 0, '', '')

    with (
        patch.object(latex.shutil, 'which', side_effect=_which_tool),
        patch.object(latex.subprocess, 'run', side_effect=light_fail),
        pytest.raises(SystemExit) as light_exc,
    ):
        latex.check_latex(tmp_path)
    assert light_exc.value.code == 5
    assert '! Light mode error.' in capsys.readouterr().err

    latex.print_log_tail(tmp_path / 'missing-log.log')
    empty_log = tmp_path / 'empty.log'
    empty_log.write_text('', encoding='utf-8')
    latex.print_log_tail(empty_log)

    extra_file = (tmp_path / latex.TEX_FILES[0]).parent / 'extra.aux'
    extra_file.write_text('junk', encoding='utf-8')
    with (
        patch.object(latex.shutil, 'which', side_effect=_which_tool),
        patch.object(
            latex.subprocess,
            'run',
            return_value=subprocess.CompletedProcess(['x'], 0, '', ''),
        ),
        patch.object(latex, 'audit_log'),
        pytest.raises(SystemExit) as dir_exc,
    ):
        latex.check_latex(tmp_path)
    assert dir_exc.value.code == 1

    with (
        patch.object(latex, 'repo_root', return_value=tmp_path),
        patch.object(latex, 'check_latex') as check_mock,
    ):
        latex.latex_command()
        check_mock.assert_called_once_with(
            tmp_path,
            light_out=None,
            check_fresh=False,
            only=(),
            skip_christmas=False,
        )
        latex.latex_command(only=('theorem',), skip_christmas=True, check_fresh=True)
        check_mock.assert_called_with(
            tmp_path,
            light_out=None,
            check_fresh=True,
            only=('theorem',),
            skip_christmas=True,
        )


def test_select_tex_files_and_filtered_check_latex(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Filter LaTeX checks by vertical, stem, short stem, or relative path."""
    assert latex.select_tex_files(()) == latex.TEX_FILES
    assert latex.select_tex_files(('theorem',)) == ('theorem/docs/botge-theorem.tex',)
    assert latex.select_tex_files(('analysis3-book',)) == (
        'analysis3/docs/botge-analysis3-book.tex',
    )
    assert latex.select_tex_files(
        ('botge-theorem', './theorem/docs/botge-theorem.tex', 'analysis3-book')
    ) == (
        'analysis3/docs/botge-analysis3-book.tex',
        'theorem/docs/botge-theorem.tex',
    )
    with pytest.raises(SystemExit, match='Unknown LaTeX target'):
        latex.select_tex_files(('nonexistent',))

    _seed_latex_tree(tmp_path)
    monkeypatch.delenv('CI', raising=False)
    seen_cmds: list[tuple[str, ...]] = []

    def fake_run(cmd: tuple[str, ...], **_kwargs: object) -> subprocess.CompletedProcess[str]:
        seen_cmds.append(tuple(cmd))
        if cmd[0].endswith('latexmk'):
            aux_arg = next(arg for arg in cmd if arg.startswith('-auxdir='))
            out_arg = next(arg for arg in cmd if arg.startswith('-outdir='))
            aux_dir = Path(aux_arg.split('=', 1)[1])
            out_dir = Path(out_arg.split('=', 1)[1])
            job_arg = next((arg for arg in cmd if arg.startswith('-jobname=')), None)
            stem = job_arg.split('=', 1)[1] if job_arg is not None else Path(cmd[-1]).stem
            (aux_dir / f'{stem}.log').write_text('No complaints by nag.\n', encoding='utf-8')
            (out_dir / f'{stem}.pdf').write_bytes(b'%PDF-1.7\n')
        return subprocess.CompletedProcess(cmd, 0, _fake_latex_stdout(cmd), '')

    with (
        patch.object(latex.shutil, 'which', side_effect=_which_tool),
        patch.object(latex.subprocess, 'run', side_effect=fake_run),
    ):
        latex.check_latex(tmp_path, only=('analysis3-book',), skip_christmas=True)
    latexmk_cmds = [c for c in seen_cmds if c[0].endswith('latexmk')]
    assert len(latexmk_cmds) == 2
    assert all('botge-analysis3-book.tex' in c[-1] for c in latexmk_cmds)
    assert not any('christmas' in ' '.join(c) for c in latexmk_cmds)
