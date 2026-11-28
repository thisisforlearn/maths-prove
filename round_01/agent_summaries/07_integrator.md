# 07 — Integrator / Build Engineer (VERIFY ONLY)

Author: Vaibhav. Workspace: `D:\maths-prove`. Task round: `round_01`.

Scope: run the four mandated verification commands, capture **byte-exact** stdout+stderr,
and report mismatches. **No canonical source was edited.** The Collatz Conjecture is an
open problem and is **not proved** by this artifact; `Collatz.CollatzConjecture` is a
`def ... : Prop` and no theorem asserts it.

## Environment

- Date of run: 2026-11-28 (IST, UTC+05:30).
- OS: Windows (win32), PowerShell **5.1.26100.9818**, `cmd.exe` available.
- Lean **4.36.0** (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Lake **5.0.0-src+611c117**.
- Working directory for every command: `D:\maths-prove`.

## Capture method

Each command was invoked as `& cmd /c '<command> > <log> 2>&1'` from a temporary
wrapper script outside the workspace
(`C:\Users\rajee\AppData\Local\Temp\opencode\run_verify2.ps1`). `cmd.exe` redirection
merges stderr into stdout at the OS handle level and writes the child's raw bytes to
disk, so the logs are byte-exact (UTF-8 bytes from Lean preserved, LF endings as emitted).
Exit codes were read from `$LASTEXITCODE` (propagated by `cmd /c`); wall times from
`[Diagnostics.Stopwatch]`. Two full passes were made (21:46:40–21:46:48 and
21:47:24–21:47:31 IST); the numbers below are from the final pass. Log contents and
sizes were identical across both passes.

## Exact commands, exit codes, timings, logs

| # | Exact command | Exit | Wall time | Log file | Bytes | SHA-256 |
|---|---|---:|---:|---|---:|---|
| 1 | `lean -t 0 -D maxHeartbeats=200000 Collatz.lean` | **1** | 0.250 s | `round_01/ci/kernel_replay.log` | 204 | `B00B11F7426E8B5AA19A5BD280B5ACA1598FE51E4A3488988590BEB1A0F5C6D6` |
| 2 | `lake build` | 0 | 0.935 s | `round_01/ci/build.log` | 203 | `A6D27AD5719274E1AC79D60923E8A550AC461856443CE269EB0C25CFD20787C0` |
| 3 | `$env:LEAN_PATH=(Get-Location).Path; lean ci_check.lean` | 0 | 0.773 s | `round_01/ci/axiom_audit.log` | 1868 | `05F2DA0245CED8A49514557391EBFA1285F81A706F6A9D865625B93A903E9CF5` |
| 4 | `powershell -NoProfile -ExecutionPolicy Bypass -File ci.ps1` | **1** | 5.502 s | `round_01/ci/ci_ps1.log` | 689 | `AB278EB6EBFA4835D94F3F69E675EDE9CD56372CA7D978A80D033387EA2BEF6A` |

The task named three log files; commands 1–3 were written to them as mapped above.
Command 4's raw output was additionally preserved as `round_01/ci/ci_ps1.log` so that
all four outputs remain byte-exact and unmixed. `LEAN_PATH` was set to
`D:\maths-prove` immediately before command 3, exactly as specified.

## Findings / mismatches (precise)

### M1 — Command 1 fails: bare `lean` cannot resolve `import Collatz.*`

`kernel_replay.log` (204 bytes, exit 1) contains verbatim:

```
Collatz.lean:6:0: error: unknown module prefix 'Collatz'

No directory 'Collatz' or file 'Collatz.olean' in the search path entries:
d:\math-prove-la\.elan\toolchains\leanprover--lean4---v4.36.0\lib\lean
```

Diagnostics (console only, not written into any log):

- With `LEAN_PATH` set to the workspace root, command 1 still fails, differently:
  `Collatz.lean:6:0: error: object file 'D:\maths-prove\Collatz\Definitions.olean'
  of module Collatz.Definitions does not exist` (exit 1). Lake builds its oleans under
  `.lake/build/lib/lean/`, not next to the sources.
- `lake env lean -t 0 -D maxHeartbeats=200000 Collatz.lean` **succeeds** (exit 0, no output).

So the command documented in `README.md` line 54 (`lean -t 0 -D maxHeartbeats=200000
Collatz.lean`) is not directly runnable from this checkout; the working equivalent is
`lake env lean -t 0 -D maxHeartbeats=200000 Collatz.lean` (which is what the current
`ci.ps1` step 2 uses), or adding `-o Collatz.olean` as the older `ci.ps1` did. **Not fixed —
reported only.**

### M2 — Command 4 (`ci.ps1`) aborts at step 5 and exits 1

`ci_ps1.log` shows steps 1–4 passing, then step 5 terminating with an uncaught
PowerShell native-command error; the script never reaches its `=== summary ===` block,
so neither `CI PASSED` nor `CI FAILED` is printed:

```
=== [1/5] source integrity ===
=== [2/5] lake build + capped kernel check ===
OK: build and kernel check passed in 2.6s
=== [3/5] finite verification statement ===
OK: verified_first_1000 has its full statement and kernel proof
=== [4/5] axiom audit ===
OK: only built-in propext / Quot.sound axioms used
=== [5/5] independent clean-directory replay ===
lake.exe : info: collatz: no previous manifest, creating one from scratch
At D:\maths-prove\ci.ps1:70 char:11
+ $replay = & lake build 2>&1
+           ~~~~~~~~~~~~~~~~~
    + CategoryInfo          : NotSpecified: (info: collatz: ...ne from scratch:String) [], RemoteException
    + FullyQualifiedErrorId : NativeCommandError
```

Cause: `ci.ps1` line 10 sets `$ErrorActionPreference = 'Stop'`, and line 70 calls
`lake build 2>&1` in a fresh temp directory where Lake writes its informational
`no previous manifest` line to **stderr**; PowerShell 5.1 elevates native stderr to a
terminating `RemoteException`. Steps 1–4 (integrity scan, lake build + `-t 0`
`-D warningAsError=true -D maxHeartbeats=200000` kernel check, full-statement check of
`verified_first_1000`, axiom audit) all reported OK. **Not fixed — reported only.**

### M3 — `ci.ps1` changed during this verification run

At first inspection `ci.ps1` was a **4-step** script (mtime 21:29:24, 2936 bytes) whose
step 2 was `lean -t 0 -D maxHeartbeats=200000 -o Collatz.olean Collatz.lean` and step 3
checked `verified_first_1000` in `Collatz.lean`. By the time of the first logged run its
mtime was **21:46:19, 4101 bytes** and it was a **5-step** script using
`lake env lean ...` and an added clean-directory replay. Both logged passes used the
5-step version. This edit was made by another process, not by me; the exact current
script is the one quoted in M2. No other canonical `.lean` file changed during the run
(e.g. `Collatz.lean` 21:43:49, `ci_check.lean` 21:29:14, all `Collatz/*.lean` unchanged).

### M4 — `ci_check.lean`: no stale theorem-name mismatch

Despite the warning that `ci_check.lean` might reference old names, **all 30 names it
audits resolve** in the current formalization: `step`, `orbit`, `step_zero`, `step_one`,
`step_two`, `step_four`, `orbit_zero`, `step_even`, `step_odd`, `step_pos`, `orbit_pos`,
`step_step_of_odd`, `orbit_add`, `orbit_three_one`, `orbit_one_cycle`,
`no_positive_fixed_point`, `step_eq_one`, `step_eq_two`, `step_eq_four`,
`no_positive_two_cycle`, `no_other_three_cycle`, `no_positive_four_cycle`,
`step_pow_two_succ`, `orbit_pow_two`, `reaches_pow_two_double`, `ReachesOne`,
`CollatzConjecture`, `reachesOneWithin`, `verifyRange`, `verified_first_1000`, plus the
four `#check` targets. `axiom_audit.log` contains no "unknown constant"/"unknown
identifier" error and exit code is 0. No edit to `ci_check.lean` was made.

## Verification results actually observed

- `lake build` (command 2): `Build completed successfully (16 jobs).` (includes
  `Replayed Collatz.Main` and the two `#check` info lines for `CollatzConjecture : Prop`
  and `ReachesOne`).
- Axiom audit (command 3): all 30 audited declarations have axiom sets that are
  subsets of `{propext, Quot.sound}`. Thirteen declarations depend on **no axioms**
  (`step`, `orbit`, `step_zero`, `step_one`, `step_two`, `step_four`, `orbit_zero`,
  `orbit_three_one`, `ReachesOne`, `CollatzConjecture`, `reachesOneWithin`,
  `verifyRange`, `verified_first_1000`); the other 17 use only `propext` and/or
  `Quot.sound`. No `sorryAx`, `native_decide`, or `.ax_N` token appears.
- Kernel type-check with `-t 0 -D maxHeartbeats=200000` succeeds **only when invoked
  through Lake** (`lake env lean ...`), as shown in M1; `ci.ps1` step 2 confirmed this
  path with `warningAsError=true` as well.

## Files created (all new; nothing existing overwritten)

- `round_01/ci/kernel_replay.log`, `round_01/ci/build.log`,
  `round_01/ci/axiom_audit.log` (the three mandated logs),
- `round_01/ci/ci_ps1.log` (fourth command, kept separate to preserve byte-exactness),
- `round_01/agent_summaries/07_integrator.md` (this file),
- temporary runner scripts under `C:\Users\rajee\AppData\Local\Temp\opencode\` (outside
  the workspace).

## Honesty statement

Nothing here proves the Collatz Conjecture. `Collatz.CollatzConjecture` remains a stated
open `Prop`, and all results above are partial/structural facts plus a finite check of
`n ∈ [1,1000]` within 250 steps. Two of the four mandated commands exited non-zero
(M1, M2) and are reported rather than repaired.
