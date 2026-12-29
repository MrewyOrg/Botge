"""`botge-dev quality` subcommand group."""

import cyclopts

app = cyclopts.App(name='quality', help='Repository-wide lint, type, coverage, and doc checks.')
app.command(
    'botge_dev.quality.python:python_command',
    name='python',
    help='Run lock check, Ruff lint/format, strict Pyright, and pytest coverage.',
)
app.command(
    'botge_dev.quality.pydoc:pydoc_command',
    name='pydoc',
    help='Build pydoc HTML for `botge_dev` and symbolic proof helpers.',
)
app.command(
    'botge_dev.quality.workflows:workflows_command',
    name='workflows',
    help='Check workflows in a temporary copy using actionlint and ShellCheck.',
)
app.command(
    'botge_dev.quality.shell:shell_command',
    name='shell',
    help='Lint repository shell scripts with ShellCheck.',
)
app.command(
    'botge_dev.quality.latex:latex_command',
    name='latex',
    help='Run static, ChkTeX, LaCheck, dark/light LaTeX builds, log, dir, and PDF audits.',
)
app.command(
    'botge_dev.quality.lectures:lectures_command',
    name='lectures',
    help='Lint, build, and audit Beamer lecture PPTX decks across verticals (dark by default).',
)
app.command(
    'botge_dev.quality.sidecar:sidecar_command',
    name='sidecar',
    help='Run Ruff, Pyright, pytest, and 90% branch coverage for one science sidecar.',
)
