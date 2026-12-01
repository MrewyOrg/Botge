"""`botge-dev activity` subcommand group."""

import cyclopts

app = cyclopts.App(name='activity', help='Go Activity origin staging and server checks.')
app.command(
    'botge_dev.activity.server:stage_command',
    name='stage',
    help='Build Activity production bundle with all flags and stage Go origin assets.',
)
app.command(
    'botge_dev.activity.server:check_command',
    name='check',
    help='Run Go Activity server static checks, race tests, coverage gate, and govulncheck.',
)
