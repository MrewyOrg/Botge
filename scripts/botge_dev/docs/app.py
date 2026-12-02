"""`botge-dev docs` subcommand group."""

import cyclopts

app = cyclopts.App(name='docs', help='Starlight documentation site and API reference checks.')
app.command(
    'botge_dev.docs.site:stage_command',
    name='stage',
    help='Build Starlight site, generate Activity TypeDoc and rustdoc, and stage API docs.',
)
app.command(
    'botge_dev.docs.site:check_command',
    name='check',
    help='Run markdownlint, Starlight build with link validation, and optional API docs.',
)
