"""`botge-dev ops` subcommand group."""

import cyclopts

app = cyclopts.App(name='ops', help='Operational backup and maintenance commands.')
app.command(
    'botge_dev.ops.backup_github:backup_github_command',
    name='backup-github',
    help='Back up MrewyOrg/Botge and verify its encrypted snapshot before rotating backups.',
)
app.command(
    'botge_dev.ops.backup_compose:backup_compose_command',
    name='backup-compose',
    help='Create a verified offline backup of the Compose bot database.',
)
