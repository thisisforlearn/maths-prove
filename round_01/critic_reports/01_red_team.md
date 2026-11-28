# 01 — Red Team Critic (Round 1)

**Role:** Red Team critic (1 of 4), independent of the round team. **Project author:** Vaibhav.
**Date:** 2026-11-28. **Files modified:** none (this report only).

## Verdict: ACCEPT

## Defects: 0

## Scope
Canonical files only: `Collatz.lean`, `Collatz/{Definitions,Parity,Iteration,Descent,Cycles,Conditional,Main}.lean` (+ `ci_check.lean` as the audit driver). Read-only checks.

## Definitional conformance to the exact spec
`Collatz/Definitions.lean:15-16` — `step` body is verbatim (`if n % 2 = 0 then n / 2 else 3 * n + 1`).
`Collatz/Definitions.lean:19-21` — `orbit` recursion is verbatim (`| 0 => n | k+1 => Collatz.step (Collatz.orbit n k)`).
`Collatz/Definitions.lean:24-25` — `ReachesOne` verbatim (`∃ k, Collatz.orbit n k = 1`).
`Collatz/Definitions.lean:28-29` — `CollatzConjecture` verbatim (`∀ n : ℕ, n > 0 → Collatz.ReachesOne n`).
`Collatz/Definitions.lean:10` — `notation "ℕ" => Nat` is a harmless alias needed because Std does not ship the notation; compiled definitions in namespace `Collatz` print as exactly the spec types. No weakened hypothesis, no redefined operator, no different indexing convention.

## Anti-smuggling checks
- **No theorem asserts the conjecture.** Only `def CollatzConjecture` (`Collatz/Definitions.lean:28`); `Collatz/Main.lean:19` is `#check`, `Collatz/Main.lean:23` is a commented-out intended form. The sole theorem concluding it is `collatz_conditional` (`Collatz/Conditional.lean:14-16`), and #print confirms it retains the non-trivial unproved hypothesis `(H : ∀ n, 0 < n → ∃ k, orbit n k = 1 ∨ orbit n k < n) → CollatzConjecture`. H is not instantiated, defaulted, or weakened; `H n hn` is used at `Collatz/Conditional.lean:20`. No `axiom`/`sorry`/`admit`/`native_decide`/`unsafe` token in canonical sources.
- **No circularity.** Import DAG: `Definitions` → `Parity` → `Iteration` → `Conditional` → `Main` → `Collatz.lean`; `Descent` and `Cycles` import only `Definitions`/`Parity`. No module imports a dependent (`Collatz/Conditional.lean:6-8`, `Collatz/Main.lean:10-15`, `Collatz.lean:6-11`). The conditional proof uses `orbit_pos` and `orbit_add` only (`Collatz/Conditional.lean:22,25`), never itself or the conjecture.
- **No hidden assumptions.** `Collatz/Descent.lean:28` raises only `maxRecDepth`, not heartbeat/trust; `:29` is kernel-reduced `decide`, not a native oracle. `ci_check.lean:14-48` audits all 35 public declarations: output is only `propext`/`Quot.sound` (Lean built-ins).

## Read-only verification performed (all exit 0)
```
lake env lean -D warningAsError=true -D maxHeartbeats=200000 <file>
```
for each of the 8 canonical files — full source re-check, including `verified_first_1000` (`Collatz/Descent.lean:29`) under the 200k heartbeat cap. Same command on `ci_check.lean`: axiom audit clean. `#print` via `--stdin` confirmed the four definitions and the conditional theorem's type as quoted above.

## Conclusion
No weakened hypotheses, no definitional drift, no conjecture assertion, no circular imports, no extra axioms. Nothing to quarantine; ACCEPT.
