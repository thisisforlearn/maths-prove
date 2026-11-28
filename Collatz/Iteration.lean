/-
  Iteration.lean — composition of iterates, the known cycle, and powers of two.
  Author: Vaibhav (https://github.com/thisisforlearn)
-/
import Collatz.Definitions
import Collatz.Parity

namespace Collatz

theorem orbit_add (n a b : ℕ) : orbit n (a + b) = orbit (orbit n a) b := by
  induction b with
  | zero => simp [orbit]
  | succ b ih =>
      rw [Nat.add_succ]
      simp [orbit, ih]

theorem orbit_three_one : orbit 1 3 = 1 := by decide

theorem orbit_one_cycle (k : ℕ) : orbit 1 (3 * k) = 1 := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
      rw [Nat.mul_succ]
      rw [orbit_add]
      rw [ih]
      exact orbit_three_one

theorem step_pow_two_succ (k : ℕ) : step (2 ^ (k + 1)) = 2 ^ k := by
  rw [← Nat.succ_eq_add_one, Nat.pow_succ']
  exact step_even (2 ^ k)

theorem orbit_pow_two (k : ℕ) : orbit (2 ^ k) k = 1 := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
      rw [show k + 1 = 1 + k by omega]
      rw [orbit_add]
      have hpow : step (2 ^ (1 + k)) = 2 ^ k := by
        rw [show 1 + k = k + 1 by omega]
        exact step_pow_two_succ k
      simp [orbit, hpow, ih]

theorem reaches_pow_two_double {n k : ℕ} (h : orbit n k = 1) :
    orbit (2 * n) (k + 1) = 1 := by
  rw [show k + 1 = 1 + k by omega]
  rw [orbit_add]
  simp [orbit, step_even, h]

/-- The set of numbers reaching 1 is unbounded (hence infinite). This is NOT a
    density statement and says nothing about the conjecture. -/
theorem reaches_one_unbounded (N : ℕ) : ∃ n, N < n ∧ ReachesOne n := by
  refine ⟨2 ^ N, ?_, ?_⟩
  · exact Nat.lt_pow_self (by decide : 1 < 2)
  · exact ⟨N, orbit_pow_two N⟩

end Collatz
