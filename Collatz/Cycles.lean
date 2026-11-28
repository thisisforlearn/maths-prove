/-
  Cycles.lean — complete classification of small cycles of the Collatz map.
  Author: Vaibhav (https://github.com/thisisforlearn)
  These are supporting lemmas only; they do NOT prove the conjecture.
-/
import Collatz.Definitions
import Collatz.Parity

namespace Collatz

theorem no_positive_fixed_point (n : ℕ) (hn : 0 < n) : step n = n → False := by
  intro h
  unfold step at h
  split at h <;> omega

theorem step_eq_one (n : ℕ) : step n = 1 → n = 2 := by
  intro h
  unfold step at h
  split at h <;> omega

theorem step_eq_two (n : ℕ) : step n = 2 → n = 4 := by
  intro h
  unfold step at h
  split at h <;> omega

theorem step_eq_four (n : ℕ) : step n = 4 → n = 1 ∨ n = 8 := by
  intro h
  unfold step at h
  split at h <;> omega

theorem no_positive_two_cycle (n : ℕ) (hn : 0 < n) : orbit n 2 = n → False := by
  intro h
  simp [orbit, step] at h
  by_cases c1 : n % 2 = 0
  · simp [c1] at h
    by_cases c2 : (n / 2) % 2 = 0
    · simp [c2] at h
      omega
    · simp [c2] at h
      omega
  · simp [c1] at h
    have c2 : (3 * n + 1) % 2 = 0 := by omega
    simp [c2] at h
    omega

/-- The only positive `n` with `orbit n 3 = n` are `1`, `2`, `4`. -/
theorem no_other_three_cycle (n : ℕ) (hn : 0 < n) :
    orbit n 3 = n → n = 1 ∨ n = 2 ∨ n = 4 := by
  intro h
  simp [orbit, step] at h
  by_cases c1 : n % 2 = 0
  · simp [c1] at h
    by_cases c2 : (n / 2) % 2 = 0
    · simp [c2] at h
      by_cases c3 : ((n / 2) / 2) % 2 = 0
      · simp [c3] at h
        omega
      · simp [c3] at h
        omega
    · simp [c2] at h
      have c3 : (3 * (n / 2) + 1) % 2 = 0 := by omega
      simp [c3] at h
      omega
  · simp [c1] at h
    have c2 : (3 * n + 1) % 2 = 0 := by omega
    simp [c2] at h
    by_cases c3 : ((3 * n + 1) / 2) % 2 = 0
    · simp [c3] at h
      omega
    · simp [c3] at h
      omega

/-- No positive `n` satisfies `orbit n 4 = n`. -/
theorem no_positive_four_cycle (n : ℕ) (hn : 0 < n) : orbit n 4 ≠ n := by
  intro h
  simp [orbit, step] at h
  by_cases c1 : n % 2 = 0
  · simp [c1] at h
    by_cases c2 : (n / 2) % 2 = 0
    · simp [c2] at h
      by_cases c3 : ((n / 2) / 2) % 2 = 0
      · simp [c3] at h
        by_cases c4 : (((n / 2) / 2) / 2) % 2 = 0
        · simp [c4] at h
          omega
        · simp [c4] at h
          omega
      · simp [c3] at h
        have c4 : (3 * ((n / 2) / 2) + 1) % 2 = 0 := by omega
        simp [c4] at h
        omega
    · simp [c2] at h
      have c3 : (3 * (n / 2) + 1) % 2 = 0 := by omega
      simp [c3] at h
      by_cases c4 : ((3 * (n / 2) + 1) / 2) % 2 = 0
      · simp [c4] at h
        omega
      · simp [c4] at h
        omega
  · simp [c1] at h
    have c2 : (3 * n + 1) % 2 = 0 := by omega
    simp [c2] at h
    by_cases c3 : ((3 * n + 1) / 2) % 2 = 0
    · simp [c3] at h
      by_cases c4 : (((3 * n + 1) / 2) / 2) % 2 = 0
      · simp [c4] at h
        omega
      · simp [c4] at h
        omega
    · simp [c3] at h
      have c4 : (3 * ((3 * n + 1) / 2) + 1) % 2 = 0 := by omega
      simp [c4] at h
      omega

/-- No positive `n` satisfies `orbit n 5 = n`. (Swarm/Round-1 result, re-checked.) -/
theorem no_positive_five_cycle (n : ℕ) (hn : 0 < n) : orbit n 5 ≠ n := by
  intro h
  simp [orbit, step] at h
  by_cases c1 : n % 2 = 0
  · simp [c1] at h
    by_cases c2 : (n / 2) % 2 = 0
    · simp [c2] at h
      by_cases c3 : ((n / 2) / 2) % 2 = 0
      · simp [c3] at h
        by_cases c4 : (((n / 2) / 2) / 2) % 2 = 0
        · simp [c4] at h
          by_cases c5 : ((((n / 2) / 2) / 2) / 2) % 2 = 0
          · simp [c5] at h
            omega
          · simp [c5] at h
            omega
        · simp [c4] at h
          have c5 : (3 * (((n / 2) / 2) / 2) + 1) % 2 = 0 := by omega
          simp [c5] at h
          omega
      · simp [c3] at h
        have c4 : (3 * ((n / 2) / 2) + 1) % 2 = 0 := by omega
        simp [c4] at h
        by_cases c5 : ((3 * ((n / 2) / 2) + 1) / 2) % 2 = 0
        · simp [c5] at h
          omega
        · simp [c5] at h
          omega
    · simp [c2] at h
      have c3 : (3 * (n / 2) + 1) % 2 = 0 := by omega
      simp [c3] at h
      by_cases c4 : ((3 * (n / 2) + 1) / 2) % 2 = 0
      · simp [c4] at h
        by_cases c5 : (((3 * (n / 2) + 1) / 2) / 2) % 2 = 0
        · simp [c5] at h
          omega
        · simp [c5] at h
          omega
      · simp [c4] at h
        have c5 : (3 * ((3 * (n / 2) + 1) / 2) + 1) % 2 = 0 := by omega
        simp [c5] at h
        omega
  · simp [c1] at h
    have c2 : (3 * n + 1) % 2 = 0 := by omega
    simp [c2] at h
    by_cases c3 : ((3 * n + 1) / 2) % 2 = 0
    · simp [c3] at h
      by_cases c4 : (((3 * n + 1) / 2) / 2) % 2 = 0
      · simp [c4] at h
        by_cases c5 : ((((3 * n + 1) / 2) / 2) / 2) % 2 = 0
        · simp [c5] at h
          omega
        · simp [c5] at h
          omega
      · simp [c4] at h
        have c5 : (3 * (((3 * n + 1) / 2) / 2) + 1) % 2 = 0 := by omega
        simp [c5] at h
        omega
    · simp [c3] at h
      have c4 : (3 * ((3 * n + 1) / 2) + 1) % 2 = 0 := by omega
      simp [c4] at h
      by_cases c5 : ((3 * ((3 * n + 1) / 2) + 1) / 2) % 2 = 0
      · simp [c5] at h
        omega
      · simp [c5] at h
        omega

end Collatz
