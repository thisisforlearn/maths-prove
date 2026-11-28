# 03 — Independent Kernel Replay (3 of 4, independent of round team)

Author: Vaibhav

## Verdict: **ACCEPT**

Clean-room copy built from scratch and kernel-replayed with exit code 0 on both required commands. No canonical file was modified (all 11 copied files are SHA-256-identical to their canonical originals). The conjecture is still defined, not asserted.

## Environment / provenance

- Working (canonical) directory: `D:\maths-prove`
- Fresh temporary directory (created for this replay, no pre-existing `.lake`):
  `C:\Users\rajee\AppData\Local\Temp\kernel_replay_d671df34297b488ea68ba7f537aa398f`
- Toolchain from `lean-toolchain`: `v4.36.0`
- `lake --version`: `Lake version 5.0.0-src+611c117 (Lean version 4.36.0)`
- Copied **only**: `Collatz.lean`, `Collatz/*.lean` (7 files), `lakefile.lean`, `lean-toolchain`, `lake-manifest.json`.
- Raw byte-exact captures retained in that temp dir: `build_stdout.bin`, `build_stderr.bin`, `build_exit.txt`, `lean_stdout_1.bin`, `lean_stderr_1.bin`, `lean_exit_1.txt`, `lean_stdout_confirm.bin`, `lean_stderr_confirm.bin`, `audit_stdout.txt`, `audit_stdout_retry.txt`.

### Copied-file integrity (canonical SHA-256 == replay SHA-256 for every file)

| file | SHA-256 | match |
|---|---|---|
| `Collatz.lean` | `C512E4EC721B37AF115C333CB7E5B4CE43AA9E5CD83C6FD9C2572E60E86DC148` | yes |
| `Collatz/Conditional.lean` | `7E3EAE353410ED8CBDF960F8A1061E3C32D34758D867063B0810F2805278AE38` | yes |
| `Collatz/Cycles.lean` | `63524D8FDC4CB5741962AC08805F72ACCE190740B22EA8DB5E8DCE0A4DDF604C` | yes |
| `Collatz/Definitions.lean` | `15A9AEBD24F567EFFD77150FF54777B281FC1E2F4E2476DC5EC316A78DE5A0D8` | yes |
| `Collatz/Descent.lean` | `77CF904D82ACFDBA4459B75E903F53C8CE1DFDEE6E4315A9E7CE414102B8343D` | yes |
| `Collatz/Iteration.lean` | `64943BDB1FA475060FA6D277A72C7A2D07C134BCD82A4D0377B67FDBD4C420A6` | yes |
| `Collatz/Main.lean` | `8C636EBED5A583B2ADEA19DEE197086822BDF3871635E57F74406A12F1AA72E8` | yes |
| `Collatz/Parity.lean` | `796D24093E4D95BC20206111AEB235BA9D07B1E656D46CD4D889BB1C08417D78` | yes |
| `lakefile.lean` | `86A9DB99C0D7D5B1821B913EDA0EB6C129CC5E2F5D1F9C48937C80C8BD311749` | yes |
| `lean-toolchain` | `B3C8BD40EBC4A07C50509229DDB1694A8A37ACAC48D169AB2B26DFC479BCF497` | yes |
| `lake-manifest.json` | `360C58ABD7FF3BEDA1334481178676547C6A0381E90CBA7A7A57E74F3E6571F7` | yes |

No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, or `by_contra!` occurs in any `.lean` source.

## Command 1 — `lake build` (from scratch in temp dir)

```
Exit code: 0
stdout: 492 bytes
stderr: 0 bytes
```

Byte-exact stdout (UTF-8; leading marks are U+2714 `✔` and U+2139 `ℹ`; each line ends LF):

```text
✔ [2/18] Built Collatz.Definitions (740ms)
✔ [4/18] Built Collatz.Parity (43s)
✔ [6/18] Built Collatz.Descent (43s)
✔ [8/18] Built Collatz.Iteration (2.6s)
✔ [10/18] Built Collatz.Cycles (2.7s)
✔ [12/18] Built Collatz.Conditional (804ms)
ℹ [14/18] Built Collatz.Main (771ms)
info: Collatz/Main.lean:19:0: Collatz.CollatzConjecture : Prop
info: Collatz/Main.lean:20:0: Collatz.ReachesOne (n : ℕ) : Prop
✔ [16/18] Built Collatz (746ms)
Build completed successfully (18 jobs).
```

Byte-exact stderr: **empty (0 bytes)**.

First 16 bytes of stdout hex: `E2 9C 94 20 5B 32 2F 31 38 5D 20 42 75 69 6C 74` (`"[2/18] Built"` prefixed by `✔`).

Fresh build products generated in the temp dir include `.lake/build/lib/lean/Collatz.olean` (1832 B) and `Collatz/{Definitions,Parity,Iteration,Cycles,Descent,Conditional,Main}.olean` — i.e. every module was recompiled from the copied sources, not loaded from canonical artifacts.

## Command 2 — `lake env lean -t 0 -D maxHeartbeats=200000 Collatz.lean`

Primary attempt:

```
Exit code: 0
stdout: 0 bytes
stderr: 0 bytes
```

Byte-exact stdout: **empty (0 bytes)**.
Byte-exact stderr: **empty (0 bytes)**.

Confirmation re-run (identical command, same temp dir):

```
Exit code: 0
stdout: 0 bytes
stderr: 0 bytes
```

Byte-exact stdout: **empty (0 bytes)**.
Byte-exact stderr: **empty (0 bytes)**.

No transient olean read error occurred in either required command, so no retry was needed for them.

## Supplementary axiom audit (in the same clean temp dir)

A small extra script (`import Collatz` + `#print axioms` / `#check`) was generated **inside the temp dir**, not copied from canonical, and removed afterwards. Its **first attempt** hit a transient toolchain-olean read error; per instruction it was retried once and both attempts are recorded.

Attempt 1 — exit code **1**:

```text
audit_tmp.lean:1:0: error: failed to read file 'd:\math-prove-la\.elan\toolchains\leanprover--lean4---v4.36.0\lib\lean\Std\Data\DTreeMap\Raw\Lemmas.olean.private'
```

Attempt 2 (retry) — exit code **0**, byte-exact stdout:

```text
'Collatz.collatz_conditional' depends on axioms: [propext, Quot.sound]
'Collatz.verified_first_1000' does not depend on any axioms
'Collatz.no_positive_five_cycle' depends on axioms: [propext, Quot.sound]
Collatz.CollatzConjecture : Prop
```

Byte-exact stderr for both attempts: **empty (0 bytes)**.

Only Lean's standard `propext` / `Quot.sound` axioms appear; no `sorryAx`, custom axiom, or unsafe declaration. `CollatzConjecture` remains a `Prop` definition with no theorem asserting it.

## Defects (2; both non-blocking for the clean-room replay)

1. **Stale canonical root `Collatz.olean` shadows the module directory.** `D:\maths-prove\Collatz.olean` is 895,944 bytes with mtime 2026-11-28T16:00:16Z, whereas the freshly rebuilt one is 1,832 bytes. Running `lake env lean ... Collatz.lean` directly from the canonical root therefore fails with `error: unknown module prefix 'Collatz'` (already recorded in `round_01/ci/kernel_replay.log`). This is an artifact/packaging defect in the canonical workspace, not a source or kernel defect: the clean-room copy containing only the permitted sources builds and replays successfully.

2. **Transient toolchain-olean read flake.** The first supplementary audit attempt failed reading `Std/Data/DTreeMap/Raw/Lemmas.olean.private` from the elan toolchain; the immediate retry succeeded with exit code 0. Both required commands were unaffected (exit 0, zero bytes of output on first attempt and on confirmation). Environmental/non-deterministic; no source change indicated.

## Conclusion

Sources as copied are kernel-clean: from-scratch `lake build` succeeds (18 jobs), the umbrella module replays silently with exit 0, no extra axioms beyond `propext`/`Quot.sound`, and no assertion of the conjecture. **Verdict: ACCEPT.**
