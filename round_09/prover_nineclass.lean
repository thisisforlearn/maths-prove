/-
  prover_nineclass.lean — round 9: classification of positive 9-step returns.
  Self-contained (import Std); step/orbit verbatim from Collatz/Definitions.lean.
  Author: Vaibhav. Supporting lemma only; the conjecture is NOT asserted.
-/
import Std

set_option linter.unusedVariables false

notation "ℕ" => Nat

namespace Collatz

def step (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def orbit (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => Collatz.step (Collatz.orbit n k)

theorem even_to_lin (a b : Nat) (hp : a % 2 = 0) (h : b = a / 2) : a = 2 * b := by
  omega

theorem odd_to_even (a b : Nat) (hp : ¬ a % 2 = 0) (h : b = 3 * a + 1) : b % 2 = 0 := by
  omega

theorem leaf_0 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_1 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_2 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a8 = 3 * a7 + 1)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_3 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_4 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_5 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a6 = 3 * a5 + 1)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_6 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a6 = 3 * a5 + 1)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_7 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a6 = 3 * a5 + 1)
      (l7 : a6 = 2 * a7)
      (l8 : a8 = 3 * a7 + 1)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_8 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_9 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_10 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a8 = 3 * a7 + 1)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_11 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_12 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_13 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a4 = 3 * a3 + 1)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_14 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a4 = 3 * a3 + 1)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_15 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a4 = 3 * a3 + 1)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a8 = 3 * a7 + 1)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_16 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a4 = 3 * a3 + 1)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_17 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a4 = 3 * a3 + 1)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_18 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a4 = 3 * a3 + 1)
      (l5 : a4 = 2 * a5)
      (l6 : a6 = 3 * a5 + 1)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_19 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a4 = 3 * a3 + 1)
      (l5 : a4 = 2 * a5)
      (l6 : a6 = 3 * a5 + 1)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_20 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a4 = 3 * a3 + 1)
      (l5 : a4 = 2 * a5)
      (l6 : a6 = 3 * a5 + 1)
      (l7 : a6 = 2 * a7)
      (l8 : a8 = 3 * a7 + 1)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_21 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_22 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_23 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a8 = 3 * a7 + 1)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_24 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_25 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_26 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a6 = 3 * a5 + 1)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_27 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a6 = 3 * a5 + 1)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_28 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a6 = 3 * a5 + 1)
      (l7 : a6 = 2 * a7)
      (l8 : a8 = 3 * a7 + 1)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_29 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_30 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_31 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a8 = 3 * a7 + 1)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_32 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_33 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_34 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a2 = 3 * a1 + 1)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_35 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a2 = 3 * a1 + 1)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_36 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a2 = 3 * a1 + 1)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a8 = 3 * a7 + 1)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_37 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a2 = 3 * a1 + 1)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_38 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a2 = 3 * a1 + 1)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_39 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a2 = 3 * a1 + 1)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a6 = 3 * a5 + 1)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_40 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a2 = 3 * a1 + 1)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a6 = 3 * a5 + 1)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_41 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a2 = 3 * a1 + 1)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a6 = 3 * a5 + 1)
      (l7 : a6 = 2 * a7)
      (l8 : a8 = 3 * a7 + 1)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_42 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a2 = 3 * a1 + 1)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_43 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a2 = 3 * a1 + 1)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_44 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a2 = 3 * a1 + 1)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a8 = 3 * a7 + 1)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_45 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a2 = 3 * a1 + 1)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_46 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a2 = 3 * a1 + 1)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_47 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a2 = 3 * a1 + 1)
      (l3 : a2 = 2 * a3)
      (l4 : a4 = 3 * a3 + 1)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_48 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a2 = 3 * a1 + 1)
      (l3 : a2 = 2 * a3)
      (l4 : a4 = 3 * a3 + 1)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_49 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a2 = 3 * a1 + 1)
      (l3 : a2 = 2 * a3)
      (l4 : a4 = 3 * a3 + 1)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a8 = 3 * a7 + 1)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_50 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a2 = 3 * a1 + 1)
      (l3 : a2 = 2 * a3)
      (l4 : a4 = 3 * a3 + 1)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_51 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a2 = 3 * a1 + 1)
      (l3 : a2 = 2 * a3)
      (l4 : a4 = 3 * a3 + 1)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_52 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a2 = 3 * a1 + 1)
      (l3 : a2 = 2 * a3)
      (l4 : a4 = 3 * a3 + 1)
      (l5 : a4 = 2 * a5)
      (l6 : a6 = 3 * a5 + 1)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_53 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a2 = 3 * a1 + 1)
      (l3 : a2 = 2 * a3)
      (l4 : a4 = 3 * a3 + 1)
      (l5 : a4 = 2 * a5)
      (l6 : a6 = 3 * a5 + 1)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_54 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a0 = 2 * a1)
      (l2 : a2 = 3 * a1 + 1)
      (l3 : a2 = 2 * a3)
      (l4 : a4 = 3 * a3 + 1)
      (l5 : a4 = 2 * a5)
      (l6 : a6 = 3 * a5 + 1)
      (l7 : a6 = 2 * a7)
      (l8 : a8 = 3 * a7 + 1)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_55 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_56 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_57 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a8 = 3 * a7 + 1)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_58 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_59 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_60 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a6 = 3 * a5 + 1)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_61 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a6 = 3 * a5 + 1)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_62 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a6 = 3 * a5 + 1)
      (l7 : a6 = 2 * a7)
      (l8 : a8 = 3 * a7 + 1)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_63 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_64 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_65 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a8 = 3 * a7 + 1)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_66 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_67 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_68 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a4 = 3 * a3 + 1)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_69 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a4 = 3 * a3 + 1)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_70 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a4 = 3 * a3 + 1)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a8 = 3 * a7 + 1)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_71 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a4 = 3 * a3 + 1)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_72 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a4 = 3 * a3 + 1)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_73 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a4 = 3 * a3 + 1)
      (l5 : a4 = 2 * a5)
      (l6 : a6 = 3 * a5 + 1)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_74 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a4 = 3 * a3 + 1)
      (l5 : a4 = 2 * a5)
      (l6 : a6 = 3 * a5 + 1)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_75 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a2 = 2 * a3)
      (l4 : a4 = 3 * a3 + 1)
      (l5 : a4 = 2 * a5)
      (l6 : a6 = 3 * a5 + 1)
      (l7 : a6 = 2 * a7)
      (l8 : a8 = 3 * a7 + 1)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_76 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_77 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_78 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a8 = 3 * a7 + 1)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_79 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_80 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_81 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a6 = 3 * a5 + 1)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_82 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a6 = 3 * a5 + 1)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_83 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a4 = 2 * a5)
      (l6 : a6 = 3 * a5 + 1)
      (l7 : a6 = 2 * a7)
      (l8 : a8 = 3 * a7 + 1)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_84 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_85 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_86 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a6 = 2 * a7)
      (l8 : a8 = 3 * a7 + 1)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_87 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a8 = 2 * a9)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem leaf_88 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (hn : 0 < n)
      (ha0 : a0 = n) (hfix : a9 = n)
      (l1 : a1 = 3 * a0 + 1)
      (l2 : a1 = 2 * a2)
      (l3 : a3 = 3 * a2 + 1)
      (l4 : a3 = 2 * a4)
      (l5 : a5 = 3 * a4 + 1)
      (l6 : a5 = 2 * a6)
      (l7 : a7 = 3 * a6 + 1)
      (l8 : a7 = 2 * a8)
      (l9 : a9 = 3 * a8 + 1)
    : n = 1 ∨ n = 2 ∨ n = 4 := by
    omega

theorem no_other_nine_cycle (n : Nat) (hn : 0 < n) : orbit n 9 = n → n = 1 ∨ n = 2 ∨ n = 4 := by
  intro h
  let a0 := n
  let a1 := step a0
  let a2 := step a1
  let a3 := step a2
  let a4 := step a3
  let a5 := step a4
  let a6 := step a5
  let a7 := step a6
  let a8 := step a7
  let a9 := step a8
  have ha0 : a0 = n := rfl
  have hfix : a9 = n := by simpa [orbit, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] using h
  clear h
  by_cases h0 : a0 % 2 = 0
  ·
    have ha1 : a1 = a0 / 2 := by simp [a1, step, h0]
    have l1 : a0 = 2 * a1 := even_to_lin a0 a1 h0 ha1
    by_cases h1 : a1 % 2 = 0
    ·
      have ha2 : a2 = a1 / 2 := by simp [a2, step, h1]
      have l2 : a1 = 2 * a2 := even_to_lin a1 a2 h1 ha2
      by_cases h2 : a2 % 2 = 0
      ·
        have ha3 : a3 = a2 / 2 := by simp [a3, step, h2]
        have l3 : a2 = 2 * a3 := even_to_lin a2 a3 h2 ha3
        by_cases h3 : a3 % 2 = 0
        ·
          have ha4 : a4 = a3 / 2 := by simp [a4, step, h3]
          have l4 : a3 = 2 * a4 := even_to_lin a3 a4 h3 ha4
          by_cases h4 : a4 % 2 = 0
          ·
            have ha5 : a5 = a4 / 2 := by simp [a5, step, h4]
            have l5 : a4 = 2 * a5 := even_to_lin a4 a5 h4 ha5
            by_cases h5 : a5 % 2 = 0
            ·
              have ha6 : a6 = a5 / 2 := by simp [a6, step, h5]
              have l6 : a5 = 2 * a6 := even_to_lin a5 a6 h5 ha6
              by_cases h6 : a6 % 2 = 0
              ·
                have ha7 : a7 = a6 / 2 := by simp [a7, step, h6]
                have l7 : a6 = 2 * a7 := even_to_lin a6 a7 h6 ha7
                by_cases h7 : a7 % 2 = 0
                ·
                  have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
                  have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
                  by_cases h8 : a8 % 2 = 0
                  ·
                    have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                    have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                    exact leaf_0 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
                  ·
                    have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
                    have l9 : a9 = 3 * a8 + 1 := ha9
                    have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
                    exact leaf_1 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
                ·
                  have ha8 : a8 = 3 * a7 + 1 := by simp [a8, step, h7]
                  have l8 : a8 = 3 * a7 + 1 := ha8
                  have h8 : a8 % 2 = 0 := odd_to_even a7 a8 h7 ha8
                  have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                  have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                  exact leaf_2 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
              ·
                have ha7 : a7 = 3 * a6 + 1 := by simp [a7, step, h6]
                have l7 : a7 = 3 * a6 + 1 := ha7
                have h7 : a7 % 2 = 0 := odd_to_even a6 a7 h6 ha7
                have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
                have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
                by_cases h8 : a8 % 2 = 0
                ·
                  have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                  have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                  exact leaf_3 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
                ·
                  have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
                  have l9 : a9 = 3 * a8 + 1 := ha9
                  have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
                  exact leaf_4 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha6 : a6 = 3 * a5 + 1 := by simp [a6, step, h5]
              have l6 : a6 = 3 * a5 + 1 := ha6
              have h6 : a6 % 2 = 0 := odd_to_even a5 a6 h5 ha6
              have ha7 : a7 = a6 / 2 := by simp [a7, step, h6]
              have l7 : a6 = 2 * a7 := even_to_lin a6 a7 h6 ha7
              by_cases h7 : a7 % 2 = 0
              ·
                have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
                have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
                by_cases h8 : a8 % 2 = 0
                ·
                  have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                  have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                  exact leaf_5 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
                ·
                  have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
                  have l9 : a9 = 3 * a8 + 1 := ha9
                  have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
                  exact leaf_6 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
              ·
                have ha8 : a8 = 3 * a7 + 1 := by simp [a8, step, h7]
                have l8 : a8 = 3 * a7 + 1 := ha8
                have h8 : a8 % 2 = 0 := odd_to_even a7 a8 h7 ha8
                have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                exact leaf_7 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
          ·
            have ha5 : a5 = 3 * a4 + 1 := by simp [a5, step, h4]
            have l5 : a5 = 3 * a4 + 1 := ha5
            have h5 : a5 % 2 = 0 := odd_to_even a4 a5 h4 ha5
            have ha6 : a6 = a5 / 2 := by simp [a6, step, h5]
            have l6 : a5 = 2 * a6 := even_to_lin a5 a6 h5 ha6
            by_cases h6 : a6 % 2 = 0
            ·
              have ha7 : a7 = a6 / 2 := by simp [a7, step, h6]
              have l7 : a6 = 2 * a7 := even_to_lin a6 a7 h6 ha7
              by_cases h7 : a7 % 2 = 0
              ·
                have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
                have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
                by_cases h8 : a8 % 2 = 0
                ·
                  have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                  have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                  exact leaf_8 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
                ·
                  have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
                  have l9 : a9 = 3 * a8 + 1 := ha9
                  have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
                  exact leaf_9 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
              ·
                have ha8 : a8 = 3 * a7 + 1 := by simp [a8, step, h7]
                have l8 : a8 = 3 * a7 + 1 := ha8
                have h8 : a8 % 2 = 0 := odd_to_even a7 a8 h7 ha8
                have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                exact leaf_10 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha7 : a7 = 3 * a6 + 1 := by simp [a7, step, h6]
              have l7 : a7 = 3 * a6 + 1 := ha7
              have h7 : a7 % 2 = 0 := odd_to_even a6 a7 h6 ha7
              have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
              have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                exact leaf_11 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
                have l9 : a9 = 3 * a8 + 1 := ha9
                have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
                exact leaf_12 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
        ·
          have ha4 : a4 = 3 * a3 + 1 := by simp [a4, step, h3]
          have l4 : a4 = 3 * a3 + 1 := ha4
          have h4 : a4 % 2 = 0 := odd_to_even a3 a4 h3 ha4
          have ha5 : a5 = a4 / 2 := by simp [a5, step, h4]
          have l5 : a4 = 2 * a5 := even_to_lin a4 a5 h4 ha5
          by_cases h5 : a5 % 2 = 0
          ·
            have ha6 : a6 = a5 / 2 := by simp [a6, step, h5]
            have l6 : a5 = 2 * a6 := even_to_lin a5 a6 h5 ha6
            by_cases h6 : a6 % 2 = 0
            ·
              have ha7 : a7 = a6 / 2 := by simp [a7, step, h6]
              have l7 : a6 = 2 * a7 := even_to_lin a6 a7 h6 ha7
              by_cases h7 : a7 % 2 = 0
              ·
                have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
                have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
                by_cases h8 : a8 % 2 = 0
                ·
                  have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                  have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                  exact leaf_13 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
                ·
                  have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
                  have l9 : a9 = 3 * a8 + 1 := ha9
                  have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
                  exact leaf_14 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
              ·
                have ha8 : a8 = 3 * a7 + 1 := by simp [a8, step, h7]
                have l8 : a8 = 3 * a7 + 1 := ha8
                have h8 : a8 % 2 = 0 := odd_to_even a7 a8 h7 ha8
                have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                exact leaf_15 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha7 : a7 = 3 * a6 + 1 := by simp [a7, step, h6]
              have l7 : a7 = 3 * a6 + 1 := ha7
              have h7 : a7 % 2 = 0 := odd_to_even a6 a7 h6 ha7
              have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
              have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                exact leaf_16 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
                have l9 : a9 = 3 * a8 + 1 := ha9
                have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
                exact leaf_17 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
          ·
            have ha6 : a6 = 3 * a5 + 1 := by simp [a6, step, h5]
            have l6 : a6 = 3 * a5 + 1 := ha6
            have h6 : a6 % 2 = 0 := odd_to_even a5 a6 h5 ha6
            have ha7 : a7 = a6 / 2 := by simp [a7, step, h6]
            have l7 : a6 = 2 * a7 := even_to_lin a6 a7 h6 ha7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
              have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                exact leaf_18 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
                have l9 : a9 = 3 * a8 + 1 := ha9
                have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
                exact leaf_19 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simp [a8, step, h7]
              have l8 : a8 = 3 * a7 + 1 := ha8
              have h8 : a8 % 2 = 0 := odd_to_even a7 a8 h7 ha8
              have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
              have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
              exact leaf_20 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
      ·
        have ha3 : a3 = 3 * a2 + 1 := by simp [a3, step, h2]
        have l3 : a3 = 3 * a2 + 1 := ha3
        have h3 : a3 % 2 = 0 := odd_to_even a2 a3 h2 ha3
        have ha4 : a4 = a3 / 2 := by simp [a4, step, h3]
        have l4 : a3 = 2 * a4 := even_to_lin a3 a4 h3 ha4
        by_cases h4 : a4 % 2 = 0
        ·
          have ha5 : a5 = a4 / 2 := by simp [a5, step, h4]
          have l5 : a4 = 2 * a5 := even_to_lin a4 a5 h4 ha5
          by_cases h5 : a5 % 2 = 0
          ·
            have ha6 : a6 = a5 / 2 := by simp [a6, step, h5]
            have l6 : a5 = 2 * a6 := even_to_lin a5 a6 h5 ha6
            by_cases h6 : a6 % 2 = 0
            ·
              have ha7 : a7 = a6 / 2 := by simp [a7, step, h6]
              have l7 : a6 = 2 * a7 := even_to_lin a6 a7 h6 ha7
              by_cases h7 : a7 % 2 = 0
              ·
                have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
                have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
                by_cases h8 : a8 % 2 = 0
                ·
                  have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                  have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                  exact leaf_21 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
                ·
                  have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
                  have l9 : a9 = 3 * a8 + 1 := ha9
                  have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
                  exact leaf_22 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
              ·
                have ha8 : a8 = 3 * a7 + 1 := by simp [a8, step, h7]
                have l8 : a8 = 3 * a7 + 1 := ha8
                have h8 : a8 % 2 = 0 := odd_to_even a7 a8 h7 ha8
                have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                exact leaf_23 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha7 : a7 = 3 * a6 + 1 := by simp [a7, step, h6]
              have l7 : a7 = 3 * a6 + 1 := ha7
              have h7 : a7 % 2 = 0 := odd_to_even a6 a7 h6 ha7
              have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
              have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                exact leaf_24 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
                have l9 : a9 = 3 * a8 + 1 := ha9
                have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
                exact leaf_25 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
          ·
            have ha6 : a6 = 3 * a5 + 1 := by simp [a6, step, h5]
            have l6 : a6 = 3 * a5 + 1 := ha6
            have h6 : a6 % 2 = 0 := odd_to_even a5 a6 h5 ha6
            have ha7 : a7 = a6 / 2 := by simp [a7, step, h6]
            have l7 : a6 = 2 * a7 := even_to_lin a6 a7 h6 ha7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
              have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                exact leaf_26 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
                have l9 : a9 = 3 * a8 + 1 := ha9
                have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
                exact leaf_27 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simp [a8, step, h7]
              have l8 : a8 = 3 * a7 + 1 := ha8
              have h8 : a8 % 2 = 0 := odd_to_even a7 a8 h7 ha8
              have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
              have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
              exact leaf_28 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
        ·
          have ha5 : a5 = 3 * a4 + 1 := by simp [a5, step, h4]
          have l5 : a5 = 3 * a4 + 1 := ha5
          have h5 : a5 % 2 = 0 := odd_to_even a4 a5 h4 ha5
          have ha6 : a6 = a5 / 2 := by simp [a6, step, h5]
          have l6 : a5 = 2 * a6 := even_to_lin a5 a6 h5 ha6
          by_cases h6 : a6 % 2 = 0
          ·
            have ha7 : a7 = a6 / 2 := by simp [a7, step, h6]
            have l7 : a6 = 2 * a7 := even_to_lin a6 a7 h6 ha7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
              have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                exact leaf_29 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
                have l9 : a9 = 3 * a8 + 1 := ha9
                have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
                exact leaf_30 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simp [a8, step, h7]
              have l8 : a8 = 3 * a7 + 1 := ha8
              have h8 : a8 % 2 = 0 := odd_to_even a7 a8 h7 ha8
              have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
              have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
              exact leaf_31 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
          ·
            have ha7 : a7 = 3 * a6 + 1 := by simp [a7, step, h6]
            have l7 : a7 = 3 * a6 + 1 := ha7
            have h7 : a7 % 2 = 0 := odd_to_even a6 a7 h6 ha7
            have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
            have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
            by_cases h8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
              have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
              exact leaf_32 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
              have l9 : a9 = 3 * a8 + 1 := ha9
              have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
              exact leaf_33 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
    ·
      have ha2 : a2 = 3 * a1 + 1 := by simp [a2, step, h1]
      have l2 : a2 = 3 * a1 + 1 := ha2
      have h2 : a2 % 2 = 0 := odd_to_even a1 a2 h1 ha2
      have ha3 : a3 = a2 / 2 := by simp [a3, step, h2]
      have l3 : a2 = 2 * a3 := even_to_lin a2 a3 h2 ha3
      by_cases h3 : a3 % 2 = 0
      ·
        have ha4 : a4 = a3 / 2 := by simp [a4, step, h3]
        have l4 : a3 = 2 * a4 := even_to_lin a3 a4 h3 ha4
        by_cases h4 : a4 % 2 = 0
        ·
          have ha5 : a5 = a4 / 2 := by simp [a5, step, h4]
          have l5 : a4 = 2 * a5 := even_to_lin a4 a5 h4 ha5
          by_cases h5 : a5 % 2 = 0
          ·
            have ha6 : a6 = a5 / 2 := by simp [a6, step, h5]
            have l6 : a5 = 2 * a6 := even_to_lin a5 a6 h5 ha6
            by_cases h6 : a6 % 2 = 0
            ·
              have ha7 : a7 = a6 / 2 := by simp [a7, step, h6]
              have l7 : a6 = 2 * a7 := even_to_lin a6 a7 h6 ha7
              by_cases h7 : a7 % 2 = 0
              ·
                have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
                have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
                by_cases h8 : a8 % 2 = 0
                ·
                  have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                  have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                  exact leaf_34 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
                ·
                  have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
                  have l9 : a9 = 3 * a8 + 1 := ha9
                  have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
                  exact leaf_35 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
              ·
                have ha8 : a8 = 3 * a7 + 1 := by simp [a8, step, h7]
                have l8 : a8 = 3 * a7 + 1 := ha8
                have h8 : a8 % 2 = 0 := odd_to_even a7 a8 h7 ha8
                have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                exact leaf_36 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha7 : a7 = 3 * a6 + 1 := by simp [a7, step, h6]
              have l7 : a7 = 3 * a6 + 1 := ha7
              have h7 : a7 % 2 = 0 := odd_to_even a6 a7 h6 ha7
              have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
              have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                exact leaf_37 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
                have l9 : a9 = 3 * a8 + 1 := ha9
                have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
                exact leaf_38 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
          ·
            have ha6 : a6 = 3 * a5 + 1 := by simp [a6, step, h5]
            have l6 : a6 = 3 * a5 + 1 := ha6
            have h6 : a6 % 2 = 0 := odd_to_even a5 a6 h5 ha6
            have ha7 : a7 = a6 / 2 := by simp [a7, step, h6]
            have l7 : a6 = 2 * a7 := even_to_lin a6 a7 h6 ha7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
              have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                exact leaf_39 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
                have l9 : a9 = 3 * a8 + 1 := ha9
                have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
                exact leaf_40 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simp [a8, step, h7]
              have l8 : a8 = 3 * a7 + 1 := ha8
              have h8 : a8 % 2 = 0 := odd_to_even a7 a8 h7 ha8
              have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
              have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
              exact leaf_41 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
        ·
          have ha5 : a5 = 3 * a4 + 1 := by simp [a5, step, h4]
          have l5 : a5 = 3 * a4 + 1 := ha5
          have h5 : a5 % 2 = 0 := odd_to_even a4 a5 h4 ha5
          have ha6 : a6 = a5 / 2 := by simp [a6, step, h5]
          have l6 : a5 = 2 * a6 := even_to_lin a5 a6 h5 ha6
          by_cases h6 : a6 % 2 = 0
          ·
            have ha7 : a7 = a6 / 2 := by simp [a7, step, h6]
            have l7 : a6 = 2 * a7 := even_to_lin a6 a7 h6 ha7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
              have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                exact leaf_42 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
                have l9 : a9 = 3 * a8 + 1 := ha9
                have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
                exact leaf_43 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simp [a8, step, h7]
              have l8 : a8 = 3 * a7 + 1 := ha8
              have h8 : a8 % 2 = 0 := odd_to_even a7 a8 h7 ha8
              have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
              have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
              exact leaf_44 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
          ·
            have ha7 : a7 = 3 * a6 + 1 := by simp [a7, step, h6]
            have l7 : a7 = 3 * a6 + 1 := ha7
            have h7 : a7 % 2 = 0 := odd_to_even a6 a7 h6 ha7
            have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
            have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
            by_cases h8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
              have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
              exact leaf_45 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
              have l9 : a9 = 3 * a8 + 1 := ha9
              have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
              exact leaf_46 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
      ·
        have ha4 : a4 = 3 * a3 + 1 := by simp [a4, step, h3]
        have l4 : a4 = 3 * a3 + 1 := ha4
        have h4 : a4 % 2 = 0 := odd_to_even a3 a4 h3 ha4
        have ha5 : a5 = a4 / 2 := by simp [a5, step, h4]
        have l5 : a4 = 2 * a5 := even_to_lin a4 a5 h4 ha5
        by_cases h5 : a5 % 2 = 0
        ·
          have ha6 : a6 = a5 / 2 := by simp [a6, step, h5]
          have l6 : a5 = 2 * a6 := even_to_lin a5 a6 h5 ha6
          by_cases h6 : a6 % 2 = 0
          ·
            have ha7 : a7 = a6 / 2 := by simp [a7, step, h6]
            have l7 : a6 = 2 * a7 := even_to_lin a6 a7 h6 ha7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
              have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                exact leaf_47 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
                have l9 : a9 = 3 * a8 + 1 := ha9
                have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
                exact leaf_48 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simp [a8, step, h7]
              have l8 : a8 = 3 * a7 + 1 := ha8
              have h8 : a8 % 2 = 0 := odd_to_even a7 a8 h7 ha8
              have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
              have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
              exact leaf_49 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
          ·
            have ha7 : a7 = 3 * a6 + 1 := by simp [a7, step, h6]
            have l7 : a7 = 3 * a6 + 1 := ha7
            have h7 : a7 % 2 = 0 := odd_to_even a6 a7 h6 ha7
            have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
            have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
            by_cases h8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
              have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
              exact leaf_50 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
              have l9 : a9 = 3 * a8 + 1 := ha9
              have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
              exact leaf_51 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
        ·
          have ha6 : a6 = 3 * a5 + 1 := by simp [a6, step, h5]
          have l6 : a6 = 3 * a5 + 1 := ha6
          have h6 : a6 % 2 = 0 := odd_to_even a5 a6 h5 ha6
          have ha7 : a7 = a6 / 2 := by simp [a7, step, h6]
          have l7 : a6 = 2 * a7 := even_to_lin a6 a7 h6 ha7
          by_cases h7 : a7 % 2 = 0
          ·
            have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
            have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
            by_cases h8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
              have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
              exact leaf_52 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
              have l9 : a9 = 3 * a8 + 1 := ha9
              have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
              exact leaf_53 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
          ·
            have ha8 : a8 = 3 * a7 + 1 := by simp [a8, step, h7]
            have l8 : a8 = 3 * a7 + 1 := ha8
            have h8 : a8 % 2 = 0 := odd_to_even a7 a8 h7 ha8
            have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
            have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
            exact leaf_54 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
  ·
    have ha1 : a1 = 3 * a0 + 1 := by simp [a1, step, h0]
    have l1 : a1 = 3 * a0 + 1 := ha1
    have h1 : a1 % 2 = 0 := odd_to_even a0 a1 h0 ha1
    have ha2 : a2 = a1 / 2 := by simp [a2, step, h1]
    have l2 : a1 = 2 * a2 := even_to_lin a1 a2 h1 ha2
    by_cases h2 : a2 % 2 = 0
    ·
      have ha3 : a3 = a2 / 2 := by simp [a3, step, h2]
      have l3 : a2 = 2 * a3 := even_to_lin a2 a3 h2 ha3
      by_cases h3 : a3 % 2 = 0
      ·
        have ha4 : a4 = a3 / 2 := by simp [a4, step, h3]
        have l4 : a3 = 2 * a4 := even_to_lin a3 a4 h3 ha4
        by_cases h4 : a4 % 2 = 0
        ·
          have ha5 : a5 = a4 / 2 := by simp [a5, step, h4]
          have l5 : a4 = 2 * a5 := even_to_lin a4 a5 h4 ha5
          by_cases h5 : a5 % 2 = 0
          ·
            have ha6 : a6 = a5 / 2 := by simp [a6, step, h5]
            have l6 : a5 = 2 * a6 := even_to_lin a5 a6 h5 ha6
            by_cases h6 : a6 % 2 = 0
            ·
              have ha7 : a7 = a6 / 2 := by simp [a7, step, h6]
              have l7 : a6 = 2 * a7 := even_to_lin a6 a7 h6 ha7
              by_cases h7 : a7 % 2 = 0
              ·
                have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
                have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
                by_cases h8 : a8 % 2 = 0
                ·
                  have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                  have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                  exact leaf_55 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
                ·
                  have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
                  have l9 : a9 = 3 * a8 + 1 := ha9
                  have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
                  exact leaf_56 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
              ·
                have ha8 : a8 = 3 * a7 + 1 := by simp [a8, step, h7]
                have l8 : a8 = 3 * a7 + 1 := ha8
                have h8 : a8 % 2 = 0 := odd_to_even a7 a8 h7 ha8
                have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                exact leaf_57 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha7 : a7 = 3 * a6 + 1 := by simp [a7, step, h6]
              have l7 : a7 = 3 * a6 + 1 := ha7
              have h7 : a7 % 2 = 0 := odd_to_even a6 a7 h6 ha7
              have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
              have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                exact leaf_58 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
                have l9 : a9 = 3 * a8 + 1 := ha9
                have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
                exact leaf_59 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
          ·
            have ha6 : a6 = 3 * a5 + 1 := by simp [a6, step, h5]
            have l6 : a6 = 3 * a5 + 1 := ha6
            have h6 : a6 % 2 = 0 := odd_to_even a5 a6 h5 ha6
            have ha7 : a7 = a6 / 2 := by simp [a7, step, h6]
            have l7 : a6 = 2 * a7 := even_to_lin a6 a7 h6 ha7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
              have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                exact leaf_60 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
                have l9 : a9 = 3 * a8 + 1 := ha9
                have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
                exact leaf_61 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simp [a8, step, h7]
              have l8 : a8 = 3 * a7 + 1 := ha8
              have h8 : a8 % 2 = 0 := odd_to_even a7 a8 h7 ha8
              have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
              have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
              exact leaf_62 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
        ·
          have ha5 : a5 = 3 * a4 + 1 := by simp [a5, step, h4]
          have l5 : a5 = 3 * a4 + 1 := ha5
          have h5 : a5 % 2 = 0 := odd_to_even a4 a5 h4 ha5
          have ha6 : a6 = a5 / 2 := by simp [a6, step, h5]
          have l6 : a5 = 2 * a6 := even_to_lin a5 a6 h5 ha6
          by_cases h6 : a6 % 2 = 0
          ·
            have ha7 : a7 = a6 / 2 := by simp [a7, step, h6]
            have l7 : a6 = 2 * a7 := even_to_lin a6 a7 h6 ha7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
              have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                exact leaf_63 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
                have l9 : a9 = 3 * a8 + 1 := ha9
                have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
                exact leaf_64 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simp [a8, step, h7]
              have l8 : a8 = 3 * a7 + 1 := ha8
              have h8 : a8 % 2 = 0 := odd_to_even a7 a8 h7 ha8
              have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
              have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
              exact leaf_65 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
          ·
            have ha7 : a7 = 3 * a6 + 1 := by simp [a7, step, h6]
            have l7 : a7 = 3 * a6 + 1 := ha7
            have h7 : a7 % 2 = 0 := odd_to_even a6 a7 h6 ha7
            have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
            have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
            by_cases h8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
              have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
              exact leaf_66 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
              have l9 : a9 = 3 * a8 + 1 := ha9
              have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
              exact leaf_67 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
      ·
        have ha4 : a4 = 3 * a3 + 1 := by simp [a4, step, h3]
        have l4 : a4 = 3 * a3 + 1 := ha4
        have h4 : a4 % 2 = 0 := odd_to_even a3 a4 h3 ha4
        have ha5 : a5 = a4 / 2 := by simp [a5, step, h4]
        have l5 : a4 = 2 * a5 := even_to_lin a4 a5 h4 ha5
        by_cases h5 : a5 % 2 = 0
        ·
          have ha6 : a6 = a5 / 2 := by simp [a6, step, h5]
          have l6 : a5 = 2 * a6 := even_to_lin a5 a6 h5 ha6
          by_cases h6 : a6 % 2 = 0
          ·
            have ha7 : a7 = a6 / 2 := by simp [a7, step, h6]
            have l7 : a6 = 2 * a7 := even_to_lin a6 a7 h6 ha7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
              have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                exact leaf_68 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
                have l9 : a9 = 3 * a8 + 1 := ha9
                have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
                exact leaf_69 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simp [a8, step, h7]
              have l8 : a8 = 3 * a7 + 1 := ha8
              have h8 : a8 % 2 = 0 := odd_to_even a7 a8 h7 ha8
              have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
              have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
              exact leaf_70 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
          ·
            have ha7 : a7 = 3 * a6 + 1 := by simp [a7, step, h6]
            have l7 : a7 = 3 * a6 + 1 := ha7
            have h7 : a7 % 2 = 0 := odd_to_even a6 a7 h6 ha7
            have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
            have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
            by_cases h8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
              have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
              exact leaf_71 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
              have l9 : a9 = 3 * a8 + 1 := ha9
              have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
              exact leaf_72 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
        ·
          have ha6 : a6 = 3 * a5 + 1 := by simp [a6, step, h5]
          have l6 : a6 = 3 * a5 + 1 := ha6
          have h6 : a6 % 2 = 0 := odd_to_even a5 a6 h5 ha6
          have ha7 : a7 = a6 / 2 := by simp [a7, step, h6]
          have l7 : a6 = 2 * a7 := even_to_lin a6 a7 h6 ha7
          by_cases h7 : a7 % 2 = 0
          ·
            have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
            have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
            by_cases h8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
              have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
              exact leaf_73 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
              have l9 : a9 = 3 * a8 + 1 := ha9
              have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
              exact leaf_74 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
          ·
            have ha8 : a8 = 3 * a7 + 1 := by simp [a8, step, h7]
            have l8 : a8 = 3 * a7 + 1 := ha8
            have h8 : a8 % 2 = 0 := odd_to_even a7 a8 h7 ha8
            have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
            have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
            exact leaf_75 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
    ·
      have ha3 : a3 = 3 * a2 + 1 := by simp [a3, step, h2]
      have l3 : a3 = 3 * a2 + 1 := ha3
      have h3 : a3 % 2 = 0 := odd_to_even a2 a3 h2 ha3
      have ha4 : a4 = a3 / 2 := by simp [a4, step, h3]
      have l4 : a3 = 2 * a4 := even_to_lin a3 a4 h3 ha4
      by_cases h4 : a4 % 2 = 0
      ·
        have ha5 : a5 = a4 / 2 := by simp [a5, step, h4]
        have l5 : a4 = 2 * a5 := even_to_lin a4 a5 h4 ha5
        by_cases h5 : a5 % 2 = 0
        ·
          have ha6 : a6 = a5 / 2 := by simp [a6, step, h5]
          have l6 : a5 = 2 * a6 := even_to_lin a5 a6 h5 ha6
          by_cases h6 : a6 % 2 = 0
          ·
            have ha7 : a7 = a6 / 2 := by simp [a7, step, h6]
            have l7 : a6 = 2 * a7 := even_to_lin a6 a7 h6 ha7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
              have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
                have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
                exact leaf_76 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
                have l9 : a9 = 3 * a8 + 1 := ha9
                have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
                exact leaf_77 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simp [a8, step, h7]
              have l8 : a8 = 3 * a7 + 1 := ha8
              have h8 : a8 % 2 = 0 := odd_to_even a7 a8 h7 ha8
              have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
              have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
              exact leaf_78 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
          ·
            have ha7 : a7 = 3 * a6 + 1 := by simp [a7, step, h6]
            have l7 : a7 = 3 * a6 + 1 := ha7
            have h7 : a7 % 2 = 0 := odd_to_even a6 a7 h6 ha7
            have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
            have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
            by_cases h8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
              have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
              exact leaf_79 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
              have l9 : a9 = 3 * a8 + 1 := ha9
              have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
              exact leaf_80 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
        ·
          have ha6 : a6 = 3 * a5 + 1 := by simp [a6, step, h5]
          have l6 : a6 = 3 * a5 + 1 := ha6
          have h6 : a6 % 2 = 0 := odd_to_even a5 a6 h5 ha6
          have ha7 : a7 = a6 / 2 := by simp [a7, step, h6]
          have l7 : a6 = 2 * a7 := even_to_lin a6 a7 h6 ha7
          by_cases h7 : a7 % 2 = 0
          ·
            have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
            have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
            by_cases h8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
              have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
              exact leaf_81 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
              have l9 : a9 = 3 * a8 + 1 := ha9
              have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
              exact leaf_82 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
          ·
            have ha8 : a8 = 3 * a7 + 1 := by simp [a8, step, h7]
            have l8 : a8 = 3 * a7 + 1 := ha8
            have h8 : a8 % 2 = 0 := odd_to_even a7 a8 h7 ha8
            have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
            have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
            exact leaf_83 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
      ·
        have ha5 : a5 = 3 * a4 + 1 := by simp [a5, step, h4]
        have l5 : a5 = 3 * a4 + 1 := ha5
        have h5 : a5 % 2 = 0 := odd_to_even a4 a5 h4 ha5
        have ha6 : a6 = a5 / 2 := by simp [a6, step, h5]
        have l6 : a5 = 2 * a6 := even_to_lin a5 a6 h5 ha6
        by_cases h6 : a6 % 2 = 0
        ·
          have ha7 : a7 = a6 / 2 := by simp [a7, step, h6]
          have l7 : a6 = 2 * a7 := even_to_lin a6 a7 h6 ha7
          by_cases h7 : a7 % 2 = 0
          ·
            have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
            have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
            by_cases h8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
              have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
              exact leaf_84 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
              have l9 : a9 = 3 * a8 + 1 := ha9
              have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
              exact leaf_85 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
          ·
            have ha8 : a8 = 3 * a7 + 1 := by simp [a8, step, h7]
            have l8 : a8 = 3 * a7 + 1 := ha8
            have h8 : a8 % 2 = 0 := odd_to_even a7 a8 h7 ha8
            have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
            have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
            exact leaf_86 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
        ·
          have ha7 : a7 = 3 * a6 + 1 := by simp [a7, step, h6]
          have l7 : a7 = 3 * a6 + 1 := ha7
          have h7 : a7 % 2 = 0 := odd_to_even a6 a7 h6 ha7
          have ha8 : a8 = a7 / 2 := by simp [a8, step, h7]
          have l8 : a7 = 2 * a8 := even_to_lin a7 a8 h7 ha8
          by_cases h8 : a8 % 2 = 0
          ·
            have ha9 : a9 = a8 / 2 := by simp [a9, step, h8]
            have l9 : a8 = 2 * a9 := even_to_lin a8 a9 h8 ha9
            exact leaf_87 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9
          ·
            have ha9 : a9 = 3 * a8 + 1 := by simp [a9, step, h8]
            have l9 : a9 = 3 * a8 + 1 := ha9
            have h9 : a9 % 2 = 0 := odd_to_even a8 a9 h8 ha9
            exact leaf_88 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hn ha0 hfix l1 l2 l3 l4 l5 l6 l7 l8 l9

end Collatz
