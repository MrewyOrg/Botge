"""`botge-dev quantum` subcommand group."""

import cyclopts

app = cyclopts.App(name='quantum', help='Q# static lint, Base QIR, tests, and coverage.')
app.command(
    'botge_dev.quantum.qsharp_runner:qsharp_command',
    name='qsharp',
    help='Run Q# static lint, language-service lint, Base QIR, tests, and 100% coverage.',
)
