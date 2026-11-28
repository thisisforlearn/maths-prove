# Object Audit — Round 01 (Object Auditor 4/4)

**Verdict: ACCEPT.** Defects: **0** (limit 3). No canonical file modified; all checks run on fresh temp copies (`$env:TEMP\opencode\audit4\src`), Lean 4.36.0.

Scope: canonical `Collatz/*.lean` + `Collatz.lean`, `ci_check.lean`, `round_01/prover_{a,b,c}.lean`, `swarm_four.lean`. Each compiled fresh with `lean -o`; environment traversed with `run_cmd` over `env.constants.toList` checking `ci.isTheorem`, `ci.type.getUsedConstants`, and whether the value uses `sorryAx`.

## Findings

- **(a) PASS — exact spec, definitionally.** `Collatz.step` is `rfl`-equal to a verbatim spec copy. `orbit` is `rfl`-equal at every constructor (`orbit_eq`, proved by induction with `rfl` at each step); `ReachesOne` and `CollatzConjecture` have `rfl`-equal bodies `fun n => ∃ k, Collatz.orbit n k = 1` and `∀ n, n > 0 → Collatz.ReachesOne n`, and are propositionally equivalent to the spec copies. `notation "ℕ" => Nat` is required (bare `import Std` has no `ℕ`) and does not alter the definitions.
- **(b) PASS — no unconditional assertion.** Environment scan: `THM Collatz.collatz_conditional | forallCount=1 | binders=[explicit] | body=Collatz.CollatzConjecture`; unconditional count = `0`. `Collatz/Main.lean` only has `#check` and a commented-out theorem; `prover_{a,b,c}`/`swarm_four` scan: `mentionCollatzConjecture=0`.
- **(c) PASS — hypothesis retained.** `#check Collatz.collatz_conditional` shows `(H : ∀ (n : ℕ), 0 < n → ∃ k, Collatz.orbit n k = 1 ∨ Collatz.orbit n k < n) : Collatz.CollatzConjecture`. Proof term uses `H n hn` (`Exists.casesOn (H n hn) ...`).
- **(d) PASS — no sorry/hole in source cone.** Scan over every constant in canonical env: `COUNT=0 NAMES=[]` for `sorryAx`; same for each isolated file (`sorryAxDecls=0`). `#print axioms` shows only `propext`, `Quot.sound` (Lean foundation), never `sorryAx`.

## Exact output (`lean final_check.lean`)

```text
Collatz.step (n : ℕ) : ℕ
Collatz.orbit (n : ℕ) : ℕ → ℕ
Collatz.ReachesOne (n : ℕ) : Prop
Collatz.CollatzConjecture : Prop
Collatz.collatz_conditional (H : ∀ (n : ℕ), 0 < n → ∃ k, Collatz.orbit n k = 1 ∨ Collatz.orbit n k < n) :
  Collatz.CollatzConjecture
defeq_step : Collatz.step = SpecCollatz.step
orbit_eq (n k : ℕ) : Collatz.orbit n k = SpecCollatz.orbit n k
defeq_reaches_body : Collatz.ReachesOne = fun n => ∃ k, Collatz.orbit n k = 1
defeq_conjecture_body : Collatz.CollatzConjecture = ∀ (n : ℕ), n > 0 → Collatz.ReachesOne n
conjecture_iff : Collatz.CollatzConjecture ↔ SpecCollatz.CollatzConjecture
def Collatz.step : ℕ → ℕ :=
fun n => if n % 2 = 0 then n / 2 else 3 * n + 1
def Collatz.orbit : ℕ → ℕ → ℕ :=
fun n x => Nat.brecOn x (Collatz.orbit._f n)
def Collatz.ReachesOne : ℕ → Prop :=
fun n => ∃ k, Collatz.orbit n k = 1
def Collatz.CollatzConjecture : Prop :=
∀ (n : ℕ), n > 0 → Collatz.ReachesOne n
theorem Collatz.collatz_conditional : (∀ (n : ℕ), 0 < n → ∃ k, Collatz.orbit n k = 1 ∨ Collatz.orbit n k < n) →
  Collatz.CollatzConjecture :=
fun H n =>
  Nat.strongRecOn (motive := fun x => x > 0 → Collatz.ReachesOne x) n fun n ih hn =>
    Exists.casesOn (H n hn) fun k h =>
      Or.casesOn h (fun hk => Exists.intro k hk) fun hk =>
        have hm := Collatz.orbit_pos hn k;
        Exists.casesOn (ih (Collatz.orbit n k) hk hm) fun j hj =>
          Exists.intro (k + j) (Eq.mpr (id (congrArg (fun _a => _a = 1) (Collatz.orbit_add n k j))) hj)
'Collatz.step' does not depend on any axioms
'Collatz.orbit' does not depend on any axioms
'Collatz.ReachesOne' does not depend on any axioms
'Collatz.CollatzConjecture' does not depend on any axioms
'Collatz.collatz_conditional' depends on axioms: [propext, Quot.sound]
'Collatz.verified_first_1000' does not depend on any axioms
```

Environment scan (`lean audit.lean`):

```text
=== ALL THEOREM TYPES MENTIONING Collatz.CollatzConjecture ===
THM Collatz.collatz_conditional | forallCount=1 | binders=[explicit] | body=Collatz.CollatzConjecture
=== UNCONDITIONAL ASSERTIONS (0 binders, body = Collatz.CollatzConjecture) ===
COUNT=0 NAMES=[]
=== DECLARATIONS WHOSE VALUE USES sorryAx ===
COUNT=0 NAMES=[]
```

Isolated modules (`lean scan_*.lean`):

```text
round01.prover_a theorems=89776 mentionCollatzConjecture=0 sorryAxDecls=0
round01.prover_b theorems=89756 mentionCollatzConjecture=0 sorryAxDecls=0
round01.prover_c theorems=89757 mentionCollatzConjecture=0 sorryAxDecls=0
swarm_four theorems=89768 mentionCollatzConjecture=0 sorryAxDecls=0
```

`ci_check.lean` (fresh compile) `#print axioms` excerpt: all canonical declarations report `does not depend on any axioms` or `depends on axioms: [propext, Quot.sound]`; no `sorryAx`.

**Conclusion:** object-level integrity acceptable; this audit does **not** assert the conjecture is proved.
