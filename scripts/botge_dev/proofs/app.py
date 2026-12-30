"""`botge-dev proofs` subcommand group."""

import cyclopts

app = cyclopts.App(
    name='proofs',
    help='Formal verification checks (Lean, SymPy/Z3, certificates, TeX).',
)
app.command(
    'botge_dev.proofs.core:core_command',
    name='core',
    help='Run core Lean proofs and conformance traces (`lean`, `tickets`, `catalog`, `control`).',
)
app.command(
    'botge_dev.proofs.quantum:quantum_command',
    name='quantum',
    help='Run quantum emote proof checks (`lean`, `symbolic`, `rust`, `tex`).',
)
app.command(
    'botge_dev.proofs.quantum2:quantum2_command',
    name='quantum2',
    help='Run Quantum Book Two proof checks (`lean`, `tex`).',
)
app.command(
    'botge_dev.proofs.quantum3:quantum3_command',
    name='quantum3',
    help='Run Quantum Book Three proof checks (`lean`, `tex`).',
)
app.command(
    'botge_dev.proofs.chemistry:chemistry_command',
    name='chemistry',
    help='Run organic chemistry proof checks (`lean`, `symbolic`, `certificate`, `rust`, `tex`).',
)
app.command(
    'botge_dev.proofs.analysis:analysis_command',
    name='analysis',
    help='Run analysis proof checks (`lean`, `symbolic`, `rust`, `tex`) for Parts I-IV.',
)
app.command(
    'botge_dev.proofs.analysis2:analysis2_command',
    name='analysis2',
    help='Run Analysis Book Two proof checks (`lean`, `tex`).',
)
app.command(
    'botge_dev.proofs.analysis3:analysis3_command',
    name='analysis3',
    help='Run Analysis Book Three proof checks (`lean`, `tex`).',
)
app.command(
    'botge_dev.proofs.theorem:theorem_command',
    name='theorem',
    help='Run Botge Theorem proof checks (`lean`, `tex`).',
)
app.command(
    'botge_dev.proofs.robotics:robotics_command',
    name='robotics',
    help='Run robotics proof checks (`lean`, `symbolic`, `rust`, `tex`).',
)
app.command(
    'botge_dev.proofs.orbital:orbital_command',
    name='orbital',
    help='Run orbital proof checks (`lean`, `symbolic`, `rust`, `tex`).',
)
app.command(
    'botge_dev.proofs.pqc:pqc_command',
    name='pqc',
    help='Run post-quantum cryptography proof checks (`lean`, `symbolic`, `rust`, `tex`).',
)
app.command(
    'botge_dev.proofs.common:scan_lean_command',
    name='scan-lean',
    help='Run the static Lean hygiene scan on the given files without invoking Lake.',
)
