# maths-prove — Collatz kernel object

Author: Vaibhav (https://github.com/thisisforlearn)

Status: round 2. No kernel-accepted `collatz_proved` or `collatz_disproved` object. See `BLOCKER.md`, `STATUS.json`.

Toolchain: Lean v4.36.0 (pinned in `lean-toolchain`), Std only, Lake 5. No Mathlib dependency.

Reproduce:
```
lake build
powershell -NoProfile -ExecutionPolicy Bypass -File ci.ps1
```

Artifacts: `Collatz/*.lean` (exact spec in `Collatz/Definitions.lean`), `Collatz/Conditional.lean` (conditional theorem), `BLOCKER.md`, `ROUND_REPORT.md`, `STATUS.json`.

Progress: `neko-i-am-a-cat/chess-nnue`, folder `collatz-kernel/<round>-<IST timestamp>-vaibhav/`.
