/-
  prover_six.lean — self-contained kernel-checked proof that the Collatz map
  has no positive 6-cycle. Only `Std` is imported; the proof uses `simp`,
  `by_cases` and `omega` only. The definitions below are copied verbatim
  from Collatz/Definitions.lean (with `Nat` in place of the `ℕ` notation).

  STATUS: FAILED. The statement is false: the 1 -> 4 -> 2 cycle has period 3,
  which divides 6, so orbit 1 6 = 1, orbit 2 6 = 2 and orbit 4 6 = 4 (checked
  by evaluation). The three remaining `omega` leaves correspond exactly to
  these counterexamples; no holes are left.
-/
import Std

namespace prover_six

def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def orbit (n : Nat) : Nat → Nat
  | 0 => n
  | k + 1 => step (orbit n k)

theorem no_positive_six_cycle (n : Nat) (hn : 0 < n) : orbit n 6 ≠ n := by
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
            by_cases c6 : (((((n / 2) / 2) / 2) / 2) / 2) % 2 = 0
            · simp [c6] at h
              omega
            · simp [c6] at h
              omega
          · simp [c5] at h
            have c6 : (3 * ((((n / 2) / 2) / 2) / 2) + 1) % 2 = 0 := by omega
            simp [c6] at h
            omega
        · simp [c4] at h
          have c5 : (3 * (((n / 2) / 2) / 2) + 1) % 2 = 0 := by omega
          simp [c5] at h
          by_cases c6 : ((3 * (((n / 2) / 2) / 2) + 1) / 2) % 2 = 0
          · simp [c6] at h
            omega
          · simp [c6] at h
            omega
      · simp [c3] at h
        have c4 : (3 * ((n / 2) / 2) + 1) % 2 = 0 := by omega
        simp [c4] at h
        by_cases c5 : ((3 * ((n / 2) / 2) + 1) / 2) % 2 = 0
        · simp [c5] at h
          by_cases c6 : (((3 * ((n / 2) / 2) + 1) / 2) / 2) % 2 = 0
          · simp [c6] at h
            omega
          · simp [c6] at h
            omega
        · simp [c5] at h
          have c6 : (3 * ((3 * ((n / 2) / 2) + 1) / 2) + 1) % 2 = 0 := by omega
          simp [c6] at h
          omega
    · simp [c2] at h
      have c3 : (3 * (n / 2) + 1) % 2 = 0 := by omega
      simp [c3] at h
      by_cases c4 : ((3 * (n / 2) + 1) / 2) % 2 = 0
      · simp [c4] at h
        by_cases c5 : (((3 * (n / 2) + 1) / 2) / 2) % 2 = 0
        · simp [c5] at h
          by_cases c6 : ((((3 * (n / 2) + 1) / 2) / 2) / 2) % 2 = 0
          · simp [c6] at h
            omega
          · simp [c6] at h
            omega
        · simp [c5] at h
          have c6 : (3 * (((3 * (n / 2) + 1) / 2) / 2) + 1) % 2 = 0 := by omega
          simp [c6] at h
          omega
      · simp [c4] at h
        have c5 : (3 * ((3 * (n / 2) + 1) / 2) + 1) % 2 = 0 := by omega
        simp [c5] at h
        by_cases c6 : ((3 * ((3 * (n / 2) + 1) / 2) + 1) / 2) % 2 = 0
        · simp [c6] at h
          omega
        · simp [c6] at h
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
          by_cases c6 : (((((3 * n + 1) / 2) / 2) / 2) / 2) % 2 = 0
          · simp [c6] at h
            omega
          · simp [c6] at h
            omega
        · simp [c5] at h
          have c6 : (3 * ((((3 * n + 1) / 2) / 2) / 2) + 1) % 2 = 0 := by omega
          simp [c6] at h
          omega
      · simp [c4] at h
        have c5 : (3 * (((3 * n + 1) / 2) / 2) + 1) % 2 = 0 := by omega
        simp [c5] at h
        by_cases c6 : ((3 * (((3 * n + 1) / 2) / 2) + 1) / 2) % 2 = 0
        · simp [c6] at h
          omega
        · simp [c6] at h
          omega
    · simp [c3] at h
      have c4 : (3 * ((3 * n + 1) / 2) + 1) % 2 = 0 := by omega
      simp [c4] at h
      by_cases c5 : ((3 * ((3 * n + 1) / 2) + 1) / 2) % 2 = 0
      · simp [c5] at h
        by_cases c6 : (((3 * ((3 * n + 1) / 2) + 1) / 2) / 2) % 2 = 0
        · simp [c6] at h
          omega
        · simp [c6] at h
          omega
      · simp [c5] at h
        have c6 : (3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) % 2 = 0 := by omega
        simp [c6] at h
        omega

end prover_six
