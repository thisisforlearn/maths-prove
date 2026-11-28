/-
  prover_c.lean — one small, kernel-verified density-flavoured lemma.
  Author: Vaibhav.

  Self-contained on purpose: the acceptance command `lean round_01/prover_c.lean`
  does not put the repository root on the module search path, so this file
  repeats the mission's `step`/`orbit`/`ReachesOne` definitions verbatim instead
  of importing `Collatz.*`. Std only; no Mathlib, no holes, no new
  assumptions, no untrusted oracle.

  The theorem proves only that { n | ReachesOne n } is UNBOUNDED (hence infinite):
  every N is exceeded by some power of two, and every power of two reaches 1.
  This is much weaker than the Collatz Conjecture and says nothing about
  natural/analytic density, ergodicity, or Tao's almost-all theorem.
-/
import Std

notation "ℕ" => Nat

namespace Collatz

def step (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def orbit (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => Collatz.step (Collatz.orbit n k)

def ReachesOne (n : ℕ) : Prop :=
  ∃ k, Collatz.orbit n k = 1

/-- For every `N` there is `n > N` with `ReachesOne n`: the reaching set is
    unbounded ("infinitely many"), witnessed by `n = 2 ^ N`. -/
theorem reaches_one_unbounded (N : ℕ) : ∃ n, N < n ∧ ReachesOne n := by
  have hstep_even : ∀ m : ℕ, step (2 * m) = m := by
    intro m
    unfold step
    rw [Nat.mul_mod_right]
    simp [Nat.mul_div_right]
  have horbit_add : ∀ (n a b : ℕ), orbit n (a + b) = orbit (orbit n a) b := by
    intro n a b
    induction b with
    | zero => simp [orbit]
    | succ b ih =>
        rw [Nat.add_succ]
        simp [orbit, ih]
  have horbit_pow_two : ∀ k : ℕ, orbit (2 ^ k) k = 1 := by
    intro k
    induction k with
    | zero => simp [orbit]
    | succ k ih =>
        rw [show k + 1 = 1 + k by omega]
        rw [horbit_add]
        have hpow : step (2 ^ (1 + k)) = 2 ^ k := by
          rw [show 1 + k = k + 1 by omega]
          rw [← Nat.succ_eq_add_one, Nat.pow_succ']
          exact hstep_even (2 ^ k)
        simp [orbit, hpow, ih]
  refine ⟨2 ^ N, ?_, ?_⟩
  · exact Nat.lt_pow_self (by decide : 1 < 2)
  · exact ⟨N, horbit_pow_two N⟩

end Collatz
