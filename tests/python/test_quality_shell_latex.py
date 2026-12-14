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

    found = shell.find_shell_scripts(tmp_path)
    assert [p.relative_to(tmp_path).as_posix() for p in found] == [
        'scripts/ok.sh',
        '.husky/pre-commit',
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
    preamble = '\n'.join(latex.REQUIRED_PREAMBLE)
    for rel in latex.TEX_FILES:
        tex_path = tmp_path / rel
        tex_path.parent.mkdir(parents=True, exist_ok=True)
        tex_path.write_text(f'{preamble}\n\\documentclass{{article}}\n', encoding='utf-8')
        (tex_path.parent / f'{tex_path.stem}.pdf').write_bytes(b'%PDF-1.7\n')


def _which_tool(name: str) -> str:
    return f'/usr/bin/{name}'


def test_check_latex_success_and_tool_failures(tmp_path: Path) -> None:
    """Run static audit, ChkTeX, LaCheck, hardened builds, PDF check, and reject failures."""
    _seed_latex_tree(tmp_path)
    seen_cmds: list[tuple[str, ...]] = []
    seen_envs: list[tuple[object, object]] = []

    def fake_run(cmd: tuple[str, ...], **kwargs: object) -> subprocess.CompletedProcess[str]:
        seen_cmds.append(tuple(cmd))
        if cmd[0].endswith('latexmk'):
            env = kwargs.get('env')
            assert isinstance(env, dict)
            typed_env = cast('dict[str, str]', env)
            seen_envs.append((typed_env.get('shell_escape'), typed_env.get('openout_any')))
            aux_arg = next(arg for arg in cmd if arg.startswith('-auxdir='))
            aux_dir = Path(aux_arg.split('=', 1)[1])
            stem = Path(cmd[-1]).stem
            (aux_dir / f'{stem}.log').write_text('No complaints by nag.\n', encoding='utf-8')
        stdout = 'clean text\n' if cmd[0].endswith('pdftotext') else ''
        return subprocess.CompletedProcess(cmd, 0, stdout, '')

    with (
        patch.object(latex.shutil, 'which', side_effect=_which_tool),
        patch.object(latex.subprocess, 'run', side_effect=fake_run),
    ):
        latex.check_latex(tmp_path)
    count = len(latex.TEX_FILES)
    assert len(seen_cmds) == 5 * count
    assert sum(1 for c in seen_cmds if c[0].endswith('chktex')) == count
    assert sum(1 for c in seen_cmds if c[0].endswith('lacheck')) == count
    assert sum(1 for c in seen_cmds if c[0].endswith('pdftotext')) == count
    latexmk_cmds = [c for c in seen_cmds if c[0].endswith('latexmk')]
    assert len(latexmk_cmds) == 2 * count
    assert all('-norc' in c and '-no-shell-escape' in c for c in latexmk_cmds)
    assert seen_envs == [('f', 'p')] * (2 * count)
    assert sum(1 for c in latexmk_cmds if '-usepretex' not in ' '.join(c)) == count
    assert sum(1 for c in latexmk_cmds if r'-usepretex=\def\BotgeDarkMode{0}' in c) == count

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


def test_check_latex_without_pdftotext(tmp_path: Path) -> None:
    """Allow PDF checks to fall back to header validation when `pdftotext` is absent."""
    _seed_latex_tree(tmp_path)
    seen_cmds: list[tuple[str, ...]] = []

    def fake_run(cmd: tuple[str, ...], **_kwargs: object) -> subprocess.CompletedProcess[str]:
        seen_cmds.append(tuple(cmd))
        if cmd[0].endswith('latexmk'):
            aux_arg = next(arg for arg in cmd if arg.startswith('-auxdir='))
            aux_dir = Path(aux_arg.split('=', 1)[1])
            stem = Path(cmd[-1]).stem
            (aux_dir / f'{stem}.log').write_text('No complaints by nag.\n', encoding='utf-8')
        return subprocess.CompletedProcess(cmd, 0, '', '')

    def which_without_pdftotext(name: str) -> str | None:
        return None if name == 'pdftotext' else _which_tool(name)

    with (
        patch.object(latex.shutil, 'which', side_effect=which_without_pdftotext),
        patch.object(latex.subprocess, 'run', side_effect=fake_run),
    ):
        latex.check_latex(tmp_path)
    assert len(seen_cmds) == 4 * len(latex.TEX_FILES)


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

    missing_pdf = tmp_path / 'missing.pdf'
    with pytest.raises(SystemExit) as miss_exc:
        latex.audit_pdf(missing_pdf, None)
    assert miss_exc.value.code == 1
    assert 'Missing or invalid PDF header' in capsys.readouterr().err

    bad_header = tmp_path / 'bad.pdf'
    bad_header.write_bytes(b'NOTPDF')
    with pytest.raises(SystemExit) as hdr_exc:
        latex.audit_pdf(bad_header, None)
    assert hdr_exc.value.code == 1

    good_pdf = tmp_path / 'good.pdf'
    good_pdf.write_bytes(b'%PDF-1.7\n')
    latex.audit_pdf(good_pdf, None)

    with (
        patch.object(
            latex.subprocess,
            'run',
            return_value=subprocess.CompletedProcess(['pdftotext'], 2, '', 'bad pdf\n'),
        ),
        pytest.raises(SystemExit) as pt_exc,
    ):
        latex.audit_pdf(good_pdf, '/usr/bin/pdftotext')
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
        latex.audit_pdf(good_pdf, '/usr/bin/pdftotext')
    assert ref_exc.value.code == 1
    assert 'Unresolved reference marker' in capsys.readouterr().err


def test_check_latex_build_failures_and_artifacts(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Print log tails on dark/light `latexmk` failures and reject stray doc files."""
    _seed_latex_tree(tmp_path)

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
        check_mock.assert_called_once_with(tmp_path)
