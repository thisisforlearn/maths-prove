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

theorem orbit_two_three : orbit 2 3 = 2 := by decide
theorem orbit_four_three : orbit 4 3 = 4 := by decide

theorem orbit_two_cycle (k : ℕ) : orbit 2 (3 * k) = 2 := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
      rw [Nat.mul_succ]
      rw [orbit_add]
      rw [ih]
      exact orbit_two_three

theorem orbit_four_cycle (k : ℕ) : orbit 4 (3 * k) = 4 := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
      rw [Nat.mul_succ]
      rw [orbit_add]
      rw [ih]
      exact orbit_four_three

theorem cycle_members_period_three {n : ℕ} (h : n = 1 ∨ n = 2 ∨ n = 4) (k : ℕ) :
    orbit n (3 * k) = n := by
  rcases h with rfl | rfl | rfl
  · exact orbit_one_cycle k
  · exact orbit_two_cycle k
  · exact orbit_four_cycle k

theorem orbit_two_of_mod_four_zero (n : ℕ) (h : n % 4 = 0) : orbit n 2 = n / 4 := by
  have h2 : n % 2 = 0 := by omega
  have h3 : (n / 2) % 2 = 0 := by omega
  simp [orbit, step, h2, h3]
  omega

theorem orbit_two_of_mod_four_two (n : ℕ) (h : n % 4 = 2) : orbit n 2 = 3 * (n / 2) + 1 := by
  have h2 : n % 2 = 0 := by omega
  have h3 : (n / 2) % 2 = 1 := by omega
  simp [orbit, step, h2, h3]

theorem orbit_two_of_odd (n : ℕ) (h : n % 2 = 1) : orbit n 2 = (3 * n + 1) / 2 := by
  simpa [orbit] using step_step_of_odd n h

theorem orbit_step (n k : ℕ) : orbit (step n) k = orbit n (k + 1) := by
  induction k with
  | zero => simp [orbit]
  | succ k ih => simp [orbit, ih]

theorem reaches_one_step_iff (n : ℕ) : ReachesOne n ↔ ReachesOne (step n) := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
        simp at hk
        subst n
        exact ⟨2, by decide⟩
    | succ k =>
        refine ⟨k, ?_⟩
        rw [orbit_step]
        exact hk
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [← orbit_step]
    exact hk

theorem reaches_one_even_iff (m : ℕ) : ReachesOne (2 * m) ↔ ReachesOne m := by
  simpa [step_even] using (reaches_one_step_iff (2 * m))

theorem counterexample_even_half {m : ℕ} (h : ¬ ReachesOne (2 * m)) : ¬ ReachesOne m := by
  intro hm
  exact h ((reaches_one_even_iff m).2 hm)

/-- The set of numbers reaching 1 is unbounded (hence infinite). This is NOT a
    density statement and says nothing about the conjecture. -/
theorem reaches_one_unbounded (N : ℕ) : ∃ n, N < n ∧ ReachesOne n := by
  refine ⟨2 ^ N, ?_, ?_⟩
  · exact Nat.lt_pow_self (by decide : 1 < 2)
  · exact ⟨N, orbit_pow_two N⟩

end Collatz
