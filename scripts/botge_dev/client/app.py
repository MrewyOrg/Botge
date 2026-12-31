"""`botge-dev client` subcommand group."""

import cyclopts

app = cyclopts.App(
    name='client',
    help='Cross-client WASM/UniFFI binding generation and parity tests.',
)
app.command(
    'botge_dev.client.bindings:build_wasm_command',
    name='build-wasm',
    help='Build `botge-client-wasm` and emit `crates/botge-client-wasm/pkg` web bindings.',
)
app.command(
    'botge_dev.client.bindings:build_uniffi_command',
    name='build-uniffi',
    help='Build `botge-client-uniffi` and generate Swift, Kotlin, and C# bindings.',
)
app.command(
    'botge_dev.client.parity:parity_command',
    name='parity',
    help='Run cross-client parity suites across available host toolchains.',
)
