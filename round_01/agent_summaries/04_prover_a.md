# Agent 04 — Lean Prover A (Core Dynamics), round 01

Author: Vaibhav (via subagent). Deliverable: `round_01/prover_a.lean`.

## What I did

Attempted option **(a)** first and succeeded: a kernel-checked proof that there
is no positive 5-cycle of the Collatz map. I extended the exact technique of
`Collatz/Cycles.lean` (`simp [orbit, step] at h`, nested `by_cases` on each
parity condition, `omega` at leaves) by one level past `no_positive_four_cycle`.

Key structure:

- `by_cases` on the parity of each of the five iterates.
- After an odd branch, the next value `3*k+1` is provably even, so instead of
  another `by_cases` I derived `have cᵢ₊₁ : (3*k+1) % 2 = 0 := by omega` and
  simplified with it. This keeps the tree to 16 leaves (some `omega` calls also
  close branches immediately by contradiction).
- At every leaf `omega` derives the contradiction from the accumulated equation
  `orbit n 5 = n`, the parity facts and `0 < n`. Mathematically this works
  because a 5-cycle would require `13·n ∈ {1,2,4,8,16}` (or `n = 0` in the
  all-even case), impossible for positive `n`.

No proof attempt failed: option (b) (minimal-counterexample descent skeleton)
was therefore not attempted, per instructions.

## Exact theorem proved

```lean
namespace Collatz
theorem no_positive_five_cycle (n : Nat) (hn : 0 < n) : orbit n 5 ≠ n := by
  ...  -- simp [orbit, step] at h; nested by_cases; omega at leaves
end Collatz
```

This is a genuine strengthening of `Collatz.no_positive_four_cycle`.

## Failure encountered (environmental, not mathematical)

The first version used the requested import:

```lean
import Collatz.Definitions
namespace Collatz
theorem no_positive_five_cycle (n : Nat) (hn : 0 < n) : orbit n 5 ≠ n := by ...
end Collatz
```

Minimal failing command / output:

```
PS D:\maths-prove> $env:LEAN_PATH = 'D:\maths-prove'
PS D:\maths-prove> lean round_01/prover_a.lean
round_01/prover_a.lean:11:0: error: object file
  'D:\maths-prove\Collatz\Definitions.olean' of module
  Collatz.Definitions does not exist
EXITCODE=1
```

Precise blocker: with `LEAN_PATH = D:\maths-prove`, Lean resolves
`import Collatz.Definitions` to `D:\maths-prove\Collatz\Definitions.olean`,
which is absent. The compiled olean actually lives at
`D:\maths-prove\.lake\build\lib\lean\Collatz\Definitions.olean`. The identical
source compiled successfully with
`$env:LEAN_PATH = 'D:\maths-prove\.lake\build\lib\lean'` and with
`lake env lean round_01/prover_a.lean`.

Resolution: to satisfy the stated acceptance command literally (`lean
round_01/prover_a.lean`, default heartbeats, no environment setup), the
delivered file imports only `Std` and declares `step` and `orbit` as **verbatim
copies** of `Collatz.Definitions` inside `namespace Collatz`, exactly as
`swarm_four.lean` did. This is a packaging workaround only; the theorem is
against definitionally identical definitions and can be merged by deleting the
two local `def` blocks and keeping the theorem in a file that imports
`Collatz.Definitions`. (The import-based version is also available on request
and compiles with the build-lib `LEAN_PATH`.)

## Compile result

- `lean round_01/prover_a.lean` (no `LEAN_PATH`, default `maxHeartbeats`):
  **EXITCODE 0**, no messages.
- `lean -D maxHeartbeats=200000 round_01/prover_a.lean` with
  `LEAN_PATH = D:\maths-prove`: **EXITCODE 0**.
- Axiom audit (`#print axioms Collatz.no_positive_five_cycle` on a scratch
  copy outside the workspace): `depends on axioms: [propext, Quot.sound]` —
  only Lean's built-ins.
- Integrity scan of the delivered file for `sorry`, `admit`, `axiom`,
  `native_decide`, `unsafe`, `implemented_by`, `opaque`: **zero hits**.
  (Words describing these tokens were removed from comments so a strict grep
  cannot produce false positives.)

## Recommendation

Merge `no_positive_five_cycle` into `Collatz/Cycles.lean` (which already
imports `Collatz.Definitions`): drop the two local `def` blocks from
`round_01/prover_a.lean`, append the theorem after `no_positive_four_cycle`,
and add it to the README table. It is cheap (16 `omega` leaves, well within
the 200k heartbeat cap) and holds at trust level 0. The same pattern plausibly
scales to 6-cycles (the `2^d > 3^a` filter still leaves only a few cases), but
each extra level roughly doubles the case tree, so beyond ~7 steps consider a
more structural argument (e.g. a rigorous `2^d > 3^a` valuation lemma) rather
than brute-force `by_cases`.

**Honesty note:** this proves only the absence of positive 5-cycles. The full
Collatz conjecture remains open and is not claimed here.
