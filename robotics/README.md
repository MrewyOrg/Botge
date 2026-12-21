# Botge robotics sidecar

CPU-only MuJoCo emote-compose sidecar (`layout.py`, `kinematics.py`, `controller.py`,
`spec_builder.py`, `simulator.py`, `depict.py`, `server.py`) and formal proofs (`proofs/`) for the
5-DOF compose arm used by `/robot-emote classical` and `/robot-emote quantum` (supporting bounded
Fejér column nudges, park velocity impulses, and legal base-before-overlay pick orders).

## Quick commands

From the repository root:

```sh
uv sync --locked --group dev --group proofs --extra robotics
(cd robotics/proofs/lean && lake exe cache get)
.venv/bin/botge-dev proofs robotics
# Optional 5-kernel --paranoid replay:
.venv/bin/botge-dev proofs robotics --paranoid
```

## Documentation

- [Science Emotes User Guide](https://mrewyorg.github.io/Botge/user-guide/science-emotes/)
- [Robotics Science & Proofs](https://mrewyorg.github.io/Botge/science/robotics/)
- [Formal Specification (LaTeX)](docs/botge-robotics.tex)
