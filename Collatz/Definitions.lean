/-
  Definitions.lean — exact target definitions, verbatim from the mission spec.
  Author: Vaibhav (https://github.com/thisisforlearn)
  The conjecture is DEFINED here and is NOT asserted as a theorem.
-/
import Std

-- Std does not ship the unicode notation; alias it to Nat so the definitions
-- below remain verbatim from the mission specification.
notation "ℕ" => Nat

namespace Collatz

/-- The Collatz step map on natural numbers. -/
def step (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- `orbit n k` is `step` applied to `n`, `k` times. -/
def orbit (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => Collatz.step (Collatz.orbit n k)

/-- `ReachesOne n` holds iff some iterate of `n` equals 1. -/
def ReachesOne (n : ℕ) : Prop :=
  ∃ k, Collatz.orbit n k = 1

/-- The Collatz Conjecture. OPEN PROBLEM — deliberately not asserted. -/
def CollatzConjecture : Prop :=
  ∀ n : ℕ, n > 0 → Collatz.ReachesOne n

end Collatz
