# Agent 6 — Prover C (Analytic / Ergodic / Density), Round 01

Author: Vaibhav

## Scope and honesty up front

I did **not** prove the Collatz Conjecture, any positive-natural-density statement,
Tao's 2019 "almost all" bounded-orbit theorem, or any ergodic/measure-theoretic
result. No such statement is asserted, axiomatized, or smuggled in. The only
artifact I added is the optional `round_01/prover_c.lean` (one small theorem)
plus this markdown file; I made no edits to existing repository files. Probe
files used for environment checks were written outside the workspace, under
`C:\Users\rajee\AppData\Local\Temp\opencode\`.

## What I did

1. **Audited the toolchain and libraries empirically** rather than assuming
   Mathlib was present. Toolchain is Lean `v4.36.0` (`611c117bfaf7b`); the only
   importable library is Std from the toolchain's own `lib/lean` directory.
   `import Mathlib` fails with `unknown module prefix 'Mathlib'`.
2. **Read the existing formalization**: `Collatz/Definitions.lean` (`step`,
   `orbit`, `ReachesOne`, `CollatzConjecture` left as an unproved `def`),
   `Collatz/Parity.lean`, `Collatz/Iteration.lean` (`orbit_add`,
   `orbit_pow_two`, `reaches_pow_two_double`), `Collatz/Cycles.lean`,
   `Collatz/Descent.lean` (kernel-reduced finite check to 1000), plus
   `ci_check.lean` and `ci.ps1`.
3. **Probed which constants actually resolve** under `import Std`, using throwaway
   files: `Set`, `Finset`, `Filter`, `MeasureTheory`, `Real`, `ENNReal`,
   `Nat.Prime` are all absent; `List.range`, `List.filter`, `List.length`,
   `List.countP`, `Nat.mod_two_eq_zero_or_one`, `Nat.lt_pow_self`, `omega` and
   `decide` are available.
4. **Found a genuine, small density-flavoured lemma** and verified it with the
   exact required command `lean round_01/prover_c.lean` (no `-L`, no options),
   then also with `lean -t 0 round_01/prover_c.lean`, and printed its axioms.
5. Deliberately did not attempt to formalize analytic number theory or ergodic
   theory: the prerequisites are absent here, and the underlying mathematics is
   not a routine formalization even with Mathlib.

## Measured environment facts (these drive the assessment)

| Item | Status in this environment |
|---|---|
| `import Mathlib` | **absent** — `unknown module prefix 'Mathlib'` |
| `Set`, `Set.Infinite`, `Finset`, `Finset.card` | **absent** from `Std` |
| `Filter`, `Filter.Tendsto`, asymptotics (`=o`, `∼`) | **absent** |
| `MeasureTheory.Measure`, `Real`, `ENNReal`, 2-adics | **absent** |
| `Nat.Prime`, `Nat.factorization` | **absent** |
| `List.range`, `List.filter`, `List.countP`, `omega`, `decide` | available |
| `Nat.lt_pow_self : 1 < a → n < a ^ n`, `Nat.one_le_two_pow` | available |
| Bare `lean round_01/prover_c.lean` importing `Collatz.*` | **fails**: `unknown module prefix 'Collatz'` — the project root is not on the module search path, so `prover_c.lean` repeats the three definitions verbatim and is self-contained |

## What I proved

File: `round_01/prover_c.lean`. It defines `step`, `orbit`, `ReachesOne`
identically to `Collatz.Definitions.lean` and proves:

```lean
theorem reaches_one_unbounded (N : ℕ) : ∃ n, N < n ∧ ReachesOne n
```

Proof idea, entirely kernel-checked:

- `step (2*m) = m` from `%`/`/` simplification (the existing `step_even`);
- `orbit_add` by induction on the second index;
- `orbit (2^k) k = 1` by induction on `k` (the existing `orbit_pow_two`);
- witness `n = 2^N`, using `Nat.lt_pow_self (by decide : 1 < 2)` to get
  `N < 2^N`, and `⟨N, orbit_pow_two N⟩` for `ReachesOne (2^N)`.

Verification results:

```
> lean round_01/prover_c.lean                     # no output, exit 0
> lean -t 0 round_01/prover_c.lean                # exit 0
> #print axioms Collatz.reaches_one_unbounded
'Collatz.reaches_one_unbounded' depends on axioms: [propext, Quot.sound]
```

So it depends only on Lean's built-in logical axioms (same as the audited
repository theorems), with no holes, no new axioms, no `native_decide`.

**What this means, precisely:** the set `{ n | ReachesOne n }` is unbounded,
hence infinite. It is a strict "infinitely many" statement of exactly the kind
the task permits. It is **not** a density statement, **not** "almost all", and
gives **no** upper or positive lower natural density. In particular it does not
even give a positive lower asymptotic density by itself: powers of two have
density zero, so the theorem is compatible with density 0. The conjecture and
all stronger partial results remain untouched.

## What failed and why

1. **`import Mathlib`** failed (module prefix unknown). Consequence: no measure
   theory, no filters/asymptotics, no `Set.Infinite`, no `Finset`, no `Real`.
   Any statement phrased as natural density `lim_n |A∩[1,n]|/n`, asymptotic
   density, or measure of a set of integers is **not expressible here** with
   library support.
2. **Importing the project modules from the required command failed**
   (`unknown module prefix 'Collatz'`), because `lean round_01/prover_c.lean`
   has only the toolchain library in its search path. Fixed by making the file
   self-contained with verbatim definitions; this is a packaging decision, not
   a change of mathematics. It also means the theorem is about identical
   definitions, not a shadowing set of axioms.
3. **Standard "density of reachers" is mathematically blocked.** Even if
   Mathlib were installed, no known argument gives positive density of the
   reaching set from the structural facts available (`orbit_pow_two`, small
   cycle classification, bounded verification). Tao's almost-all bounded-orbit
   theorem is a deep analytic result, is not in Mathlib, and is far beyond this
   harness. I did not assert or approximate it.
4. **Ergodic/2-adic ideas are blocked** for two independent reasons: no
   topological/measure/2-adic infrastructure in this environment, and the
   invariant-measure approach does not by itself yield the desired density
   statement. Not attempted beyond this assessment.
5. **A bounded parity-density lemma was considered but not written.** Counting
   even residues in `List.range N` via `List.countP` and `omega` looks
   mechanizable, but it is about the parity of integers, not about the density
   of Collatz trajectories; presenting it as progress on Collatz density would
   be misleading, so I left it as a recommendation below.

## Formalizable here vs blocked — honest map

**Actually formalizable with Std only (and demonstrated or already present):**

- Concrete infinite subclasses of starting values reaching 1: powers of two
  (`orbit_pow_two`), closure under doubling (`reaches_pow_two_double`), hence
  unboundedness/infinitude of the reaching set (`reaches_one_unbounded`, new).
- Pointwise/bounded computations: `step`/`orbit` closed forms, positivity, small
  cycle classification, kernel-reduced verification on an initial segment
  (`verified_first_1000`) — all already in the repository.
- Explicit finite counting over lists (`List.range`, `List.countP`) with
  inductive proofs and `omega`: plausible for exact parity counts such as
  "exactly `N` of `0,…,2N-1` are even". This is elementary combinatorics, not
  analytic density.

**Blocked in this environment / by current knowledge:**

- Any use of `Finset`/`Set`/`Filter`/`MeasureTheory`/`Real`/`ENNReal` — the
  libraries are simply not installed.
- Natural/asymptotic density of `{n | ReachesOne n}`, lower bounds on that
  density, or "density 1": not derivable from known formalizable facts and not
  a small automation target.
- Tao's theorem and ergodic/2-adic measure arguments: absent from Mathlib,
  mathematically deep, and explicitly out of scope.

## Recommendation — concrete next lemma

The most useful next step *within* this environment is a quantitative
strengthening of the new theorem that stays purely arithmetic (and would be a
genuine step toward lower-density bounds, without claiming any):

```lean
theorem reaches_one_mul_pow_two {n k j : ℕ} (h : orbit n k = 1) :
    orbit (2 ^ j * n) (j + k) = 1
```

Proof sketch: induction on `j`; use `(2 ^ (j+1)) * n = 2 * (2 ^ j * n)`
(`Nat.pow_succ'`, `omega`/`ring_nf` analogue by `omega` on numeral
coefficients), then `step_even` and `orbit_add`. This generalizes the existing
`reaches_pow_two_double` to arbitrary seeds and says the reaching set is closed
under multiplication by every power of two — a combinatorial lower-bound
ingredient. It needs only Std and the existing `orbit_add`/`step_even`.

Optional, clearly labelled as *not* Collatz density: an exact parity baseline
`evenCount (N) := (List.range N).countP (fun n => n % 2 == 0)` with
`theorem evenCount_two_mul (N) : evenCount (2 * N) = N`. Feasible with
`List.countP`/`omega`, but it concerns parity of integers only and must not be
reported as a density result about trajectories.

Explicit non-recommendation: do not attempt to encode or assert Tao's theorem,
positive natural density, or any ergodic statement; there is neither the
library infrastructure nor a formalizable mathematical route here.

**Final status: the Collatz Conjecture remains open and unproved in this
repository; no full-conjecture claim is made.**
