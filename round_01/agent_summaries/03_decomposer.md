# Decomposer / Sketcher summary — Round 01

Author: Vaibhav · Agent 3 of 7 · Files touched: `round_01/subgoal_dag.json`, this file only.

## What I did

Read the six fixed source modules (`Collatz/Definitions.lean`, `Parity.lean`,
`Iteration.lean`, `Cycles.lean`, `Descent.lean`, `Main.lean`) plus `README.md`,
`ci.ps1` and `ci_check.lean` for the honesty gates. I did **not** modify any
definition: `step`, `orbit`, `ReachesOne` and `CollatzConjecture` remain verbatim
from the mission spec. I then wrote a dependency DAG of 34 Lean subgoals in
`round_01/subgoal_dag.json`, each with an `id`, an exact Lean statement,
`dependencies`, `difficulty` (1–5), `status` (`proved`/`open`) and `notes`.

DAG shape:

- **Foundations (proved, given):** `step`, `orbit`, `ReachesOne` — definitions
  fixed by the spec, no proof obligation.
- **Parity / iteration layer (proved):** `step_even`, `step_odd`, `step_pos`,
  `orbit_pos`, `step_step_of_odd` (accelerated map), `orbit_add`,
  `orbit_three_one`, `orbit_one_cycle`, `step_pow_two_succ`, `orbit_pow_two`,
  `reaches_pow_two_double`, and the concrete `step_zero`/`one`/`two`/`four`.
- **Small-cycle classification (proved):** `no_positive_fixed_point`,
  `step_eq_one`, `step_eq_two`, `step_eq_four`, `no_positive_two_cycle`,
  `no_other_three_cycle`, `no_positive_four_cycle`.
- **Bounded descent (proved):** `reachesOneWithin`, `verifyRange`,
  `verified_first_1000` (kernel-reduced `decide`, no native oracle) — explicitly
  flagged as a finite check over `n ∈ [1,1000]`, not the conjecture.
- **Open supporting nodes:** `two_adic_valuation` (odd-part / v2 bookkeeping),
  `cycle_exclusion_beyond_four` (no cycles of length ≥ 5), `global_descent`
  (uniform decrease below the start), `density_tao` (density-one bounded orbits).
- **Terminal node:** `Collatz.CollatzConjecture`, `status: open`, with an honest
  note that **no known proof exists** and that the listed dependencies are an
  intended research route, not a derivation.

## Proved

No new theorem was proved by me. Every node marked `proved` is an already
kernel-checked declaration in the repository, copied with its exact statement;
definitions are marked `proved` only in the sense of "given / fully reduced".
No axiom, `sorry`, hole, or `native_decide` was introduced, and the four open
nodes plus the terminal node are recorded strictly as unproved subgoals.

## Failed

I could not produce a proof of `Collatz.CollatzConjecture`, nor of any of the
four supporting open nodes. This is expected and honest: the conjecture is an
open mathematical problem; the strong partial results (2-adic cycle bounds,
Tao's density theorem) are deep, require Mathlib-level machinery outside the
Std-only dependency set, and — importantly — none of them alone implies the
conjecture (ruling out cycles still permits divergent orbits; a density-one
result still permits a null exceptional set). I also did not attempt a
"descent proof" from `verified_first_1000`: a finite initial segment cannot be
extrapolated to all `n`.

## Recommend

1. Keep the terminal node `open` and keep `Collatz/Main.lean` free of any
   `theorem collatz_conjecture`. Do not let other agents promote it or add
   axioms.
2. Next concrete, feasible work is formalizing the Std-only 2-adic odd-part
   lemma and deriving useful accelerated-map recurrences from
   `step_step_of_odd`; this strengthens the formal machinery without claiming
   the conjecture.
3. Treat `cycle_exclusion_beyond_four` and `density_tao` as research-level,
   out of scope for kernel automation; if attempted, they must first be
   re-stated within the allowed dependency set and independently verified.
4. Any merged output should be re-checked with `ci.ps1` (integrity grep,
   `-t 0` heartbeat-capped kernel build, `#print axioms` audit). The existing
   audit allows only `propext` and `Quot.sound`.
5. Preserve the distinction between "complete cycle classification up to
   length 4 + finite verification" and "the conjecture": the DAG notes encode
   this distinction and should not be weakened.
