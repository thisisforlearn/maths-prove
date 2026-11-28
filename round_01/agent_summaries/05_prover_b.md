# Agent 05 — Lean Prover B (Arithmetic / 2-adic), round 01

Author: Vaibhav. Deliverable: `round_01/prover_b.lean` (only file created/changed).

## Did

Rewrote the file to be self-contained: `import Std` only, with `Collatz.step`
repeated verbatim inside `namespace Collatz` (the pattern from
`round_01/prover_c.lean`) so the exact acceptance command works with no
environment setup. Proved three small 2-adic / modular facts using only
`omega`, `simp`, `rw`, and `Nat.dvd_iff_mod_eq_zero`.

## Proved (exact signatures)

```lean
namespace Collatz
def step (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1

theorem odd_three_add_one_even (n : Nat) (h : n % 2 = 1) : (3 * n + 1) % 2 = 0
theorem two_dvd_three_add_one (n : Nat) (h : n % 2 = 1) : 2 ∣ 3 * n + 1
theorem accelerated_identity (n : Nat) (h : n % 2 = 1) : step (step n) = (3 * n + 1) / 2
end Collatz
```

`two_dvd_three_add_one` is obtained via `Nat.dvd_iff_mod_eq_zero.mpr` from the
first lemma; `accelerated_identity` rewrites the odd step, then uses the even
result of `3*n+1` to reduce the second `step` to division by two.

## Failed + blocker

The prior version imported `Collatz.Definitions`; under bare
`lean round_01/prover_b.lean` the olean is not on the search path (same
environmental blocker documented by Prover A), so that version was replaced by
the self-contained one. No mathematical proof attempt failed.

## Verification

- `lean round_01/prover_b.lean` → **EXITCODE 0**, no messages, default heartbeats.
- Integrity scan: no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`,
  `opaque`, or `implemented_by`.

## Recommendation

Drop the local `def step` when merging into a file that imports
`Collatz.Definitions`; the three theorems keep their signatures unchanged.
These lemmas are useful shared plumbing for the valuation lemmas in the former
prover_b content (e.g. `2^k | 3n+1` ⇒ first `k+1` steps after the odd step are
halvings), which could be re-added on top of them if desired.

**Honesty note:** these are elementary modular facts only. The Collatz
conjecture is not proved or claimed here.
