# BLOCKER.md — Round 1

Target: `PROVE`. No kernel-accepted `collatz_proved` or `collatz_disproved` object was produced.

Failing snippet (exact bytes, `blocker_probe.lean`):

```lean
import Collatz

set_option pp.universes false in
set_option pp.all false in
theorem collatz_proved : Collatz.CollatzConjecture := by
  trace_state
  omega
```

Command: `lake env lean -D maxHeartbeats=200000 blocker_probe.lean`
Exit: `1`
Exact output:

```
blocker_probe.lean:7:2: error: omega could not prove the goal:
No usable constraints found. You may need to unfold definitions so `omega` can see linear arithmetic facts about `Nat` and `Int`, which may also involve multiplication, division, and modular remainder by constants.
⊢ Collatz.CollatzConjecture
```

Exact goal state: `⊢ Collatz.CollatzConjecture`

Closed subgoals this round (kernel-checked):
- `Collatz.no_positive_five_cycle`
- `Collatz.reaches_one_unbounded`
- `Collatz.collatz_conditional` (conditional theorem with hypothesis H)
- `Collatz.odd_three_add_one_even`, `Collatz.two_dvd_three_add_one`

Next target: 2-adic valuation bound on `(3n+1)/2`, then re-attempt the descent subgoal.
