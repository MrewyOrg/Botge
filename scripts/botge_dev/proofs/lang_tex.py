"""Verify theorem traceability and hygiene for `lang/docs/botge-lang.tex`."""

import re
import shutil
import subprocess
from pathlib import Path

from botge_dev.core.paths import repo_root

ENVIRONMENT_LABEL = re.compile(r'\\label\{((?:thm|prop|lem|cor|rem|def):[A-Za-z0-9-]+)\}')


def verify_lang_tex(root: Path | None = None) -> None:
    """Require 1-to-1 theorem label parity between `botge-lang.tex` and `Paper.lean`."""
    resolved = root if root is not None else repo_root()
    tex_path = resolved / 'lang' / 'docs' / 'botge-lang.tex'
    paper_path = resolved / 'lang' / 'proofs' / 'lean' / 'BotgeLangLean' / 'Paper.lean'

    tex = tex_path.read_text(encoding='utf-8')
    paper = paper_path.read_text(encoding='utf-8')
    labels = sorted(set(ENVIRONMENT_LABEL.findall(tex)))
    if not labels:
        msg = f'No theorem labels found in {tex_path.relative_to(resolved)}'
        raise SystemExit(msg)

    missing = [label for label in labels if f'`{label}`' not in paper]
    if missing:
        msg = f'botge-lang.tex label(s) missing from BotgeLangLean/Paper.lean: {", ".join(missing)}'
        raise SystemExit(msg)

    if shutil.which('chktex') is not None:
        cmd = ['chktex', '-eall', '-n22', '-n30', '-q', str(tex_path)]
        print(f'$ {" ".join(cmd)}', flush=True)
        res = subprocess.run(cmd, cwd=resolved, capture_output=True, text=True, check=False)  # noqa: S603 - Fixed chktex invocation.
        if res.returncode != 0 or res.stdout.strip() or res.stderr.strip():
            details = (res.stdout + res.stderr).strip()
            msg = f'chktex reported issues on {tex_path.relative_to(resolved)}:\n{details}'
            raise SystemExit(msg)

    print(f'lang tex: {len(labels)} specification labels verified against Paper.lean.')
