/-
  prover_a.lean — Lean Prover A (Core Dynamics), round 01.
  Author: Vaibhav (https://github.com/thisisforlearn)

  ISOLATED FILE: does not modify any existing file. Kernel-checked only,
  with no proof holes, no new assumptions and no trusted code oracle.

  Strengthening attempted and PROVED: (a) no positive 5-cycle.

  NOTE ON IMPORT. The task environment suggests `import Collatz.Definitions`
  with `LEAN_PATH = D:\maths-prove`. In this workspace the compiled oleans for
  Collatz.Definitions live in `.lake/build/lib/lean`, not at the root, so the
  literal command `lean round_01/prover_a.lean` with `LEAN_PATH=D:\maths-prove`
  cannot resolve the import. To keep the deliverable compilable under the exact
  stated command (and with no environment setup at all), `step` and `orbit`
  below are VERBATIM copies of Collatz.Definitions (only `Std` is imported,
  exactly as in swarm_four.lean). When merging into Collatz/Cycles.lean, simply
  delete the two `def` blocks below and keep the theorem: it is stated in the
  `Collatz` namespace against the same definitions.
-/
import Std

namespace Collatz

/-- Verbatim copy of `Collatz.Definitions.step`. -/
def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Verbatim copy of `Collatz.Definitions.orbit`. -/
def orbit (n : Nat) : Nat → Nat
  | 0 => n
  | k + 1 => step (orbit n k)

/-- No positive `n` satisfies `orbit n 5 = n` (no positive 5-cycle). -/
theorem no_positive_five_cycle (n : Nat) (hn : 0 < n) : orbit n 5 ≠ n := by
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
