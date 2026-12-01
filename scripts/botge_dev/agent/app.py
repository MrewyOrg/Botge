"""`botge-dev agent` subcommand group."""

import cyclopts

app = cyclopts.App(name='agent', help='Agent reference cache and benchmark helpers.')
app.command(
    'botge_dev.agent.cache_references:cache_references_command',
    name='cache-references',
    help='Verify or populate checksum-pinned reference snapshots.',
)
app.command(
    'botge_dev.agent.compare_benchmarks:app',
    name='compare-benchmarks',
    help='Record and compare Rust benchmarks.',
)
