/-
  prover_b.lean — Lean Prover B (Arithmetic / 2-adic), round 01.
  Author: Vaibhav.

  ISOLATED FILE: imports only Std (no Mathlib, no repository module).
  Since bare `lean round_01/prover_b.lean` cannot resolve project modules,
  the mission's `step` is repeated verbatim inside `namespace Collatz`,
  exactly as in `round_01/prover_c.lean`. Kernel-checked, no holes,
  no new assumptions, no trusted oracle. Nothing here claims the conjecture.
-/
import Std

namespace Collatz

/-- Verbatim copy of `Collatz.Definitions.step`. -/
def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- An odd natural gives an even `3*n+1`: its residue modulo 2 is zero. -/
theorem odd_three_add_one_even (n : Nat) (h : n % 2 = 1) : (3 * n + 1) % 2 = 0 := by
  omega

/-- Equivalently, 2 divides `3*n+1` for odd `n`. -/
theorem two_dvd_three_add_one (n : Nat) (h : n % 2 = 1) : 2 ∣ 3 * n + 1 := by
  exact Nat.dvd_iff_mod_eq_zero.mpr (odd_three_add_one_even n h)

/-- The accelerated Collatz step: two steps on an odd input equal `(3*n+1)/2`. -/
theorem accelerated_identity (n : Nat) (h : n % 2 = 1) : step (step n) = (3 * n + 1) / 2 := by
  have hs : step n = 3 * n + 1 := by
    unfold step
    rw [h]
    simp
  rw [hs]
  unfold step
  rw [odd_three_add_one_even n h]
  simp

end Collatz
