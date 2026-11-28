/-
  swarm_four.lean — a self-contained, kernel-checked proof that the Collatz map
  has no positive 4-cycle. Only `Std` is imported; the proof is entirely
  kernel-checked, using `simp`, `by_cases` and `omega` only.
-/
import Std

namespace swarm_four

def step (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1

def orbit (n : Nat) : Nat → Nat
  | 0 => n
  | k + 1 => orbit (step n) k

/-- There is no positive `n` with `orbit n 4 = n` (no positive 4-cycle). -/
theorem no_positive_four_cycle (n : Nat) (hn : 0 < n) : orbit n 4 ≠ n := by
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

end swarm_four
