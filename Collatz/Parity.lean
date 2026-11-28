/-
  Parity.lean — kernel-verified parity / division facts for the Collatz step.
  Author: Vaibhav (https://github.com/thisisforlearn)
-/
import Collatz.Definitions

namespace Collatz

@[simp] theorem step_zero : step 0 = 0 := by decide
@[simp] theorem step_one  : step 1 = 4 := by decide
@[simp] theorem step_two  : step 2 = 1 := by decide
@[simp] theorem step_four : step 4 = 2 := by decide

@[simp] theorem orbit_zero (n : ℕ) : orbit n 0 = n := rfl

theorem step_even (m : ℕ) : step (2 * m) = m := by
  unfold step
  rw [Nat.mul_mod_right]
  simp [Nat.mul_div_right]

theorem step_odd (m : ℕ) : step (2 * m + 1) = 6 * m + 4 := by
  unfold step
  have h : (2 * m + 1) % 2 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod_right]
  rw [h]
  simp
  omega

theorem step_pos {n : ℕ} (hn : 0 < n) : 0 < step n := by
  unfold step
  split <;> omega

theorem orbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < orbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih => exact step_pos ih

/-- The accelerated map: two steps on an odd input give `(3n+1)/2`. -/
theorem step_step_of_odd (n : ℕ) (h : n % 2 = 1) :
    step (step n) = (3 * n + 1) / 2 := by
  unfold step
  simp [h]
  have hn : (3 * n + 1) % 2 = 0 := by omega
  simp [hn]

theorem odd_three_add_one_even (n : ℕ) (h : n % 2 = 1) :
    (3 * n + 1) % 2 = 0 := by omega

theorem two_dvd_three_add_one (n : ℕ) (h : n % 2 = 1) :
    2 ∣ 3 * n + 1 := Nat.dvd_iff_mod_eq_zero.mpr (odd_three_add_one_even n h)

theorem accelerated_odd_of_mod_four_three (n : ℕ) (h : n % 4 = 3) :
    ((3 * n + 1) / 2) % 2 = 1 := by omega

theorem accelerated_even_of_mod_four_one (n : ℕ) (h : n % 4 = 1) :
    ((3 * n + 1) / 2) % 2 = 0 := by omega

end Collatz
