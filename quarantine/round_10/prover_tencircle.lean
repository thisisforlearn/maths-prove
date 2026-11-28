/-
  prover_tencircle.lean — round 10: no positive 10-step Collatz returns.
  Self-contained (import Std); step/orbit verbatim from Collatz/Definitions.lean.
  Author: Vaibhav. Supporting lemma only; the conjecture is NOT asserted.
  Brute force: no n in 1..1000000 satisfies orbit n 10 = n; in particular
  1, 2 and 4 do not return after 10 steps (10 is not a multiple of 3).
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

theorem even_unstep (x y : Nat) (h : y = x / 2) (hx : x % 2 = 0) : x = 2 * y := by
  omega

theorem odd_step_even (m : Nat) (hm : ¬ m % 2 = 0) : (3 * m + 1) % 2 = 0 := by
  omega

theorem leaf_0 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_1 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_2 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_3 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_4 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_5 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_6 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_7 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_8 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_9 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_10 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_11 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_12 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_13 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_14 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_15 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_16 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_17 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_18 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_19 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_20 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_21 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_22 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_23 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_24 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_25 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_26 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_27 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_28 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_29 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_30 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_31 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_32 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_33 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_34 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_35 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_36 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_37 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_38 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_39 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_40 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_41 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_42 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_43 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_44 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_45 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_46 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_47 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_48 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_49 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_50 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_51 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_52 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_53 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_54 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_55 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_56 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_57 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_58 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_59 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_60 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_61 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_62 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_63 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_64 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_65 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_66 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_67 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_68 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_69 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_70 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_71 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_72 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_73 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_74 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_75 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_76 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_77 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_78 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_79 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_80 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_81 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_82 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_83 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_84 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_85 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_86 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_87 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_88 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a0 = 2 * a1) (l1 : a2 = 3 * a1 + 1) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_89 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_90 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_91 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_92 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_93 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_94 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_95 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_96 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_97 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_98 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_99 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_100 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_101 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_102 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_103 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_104 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_105 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_106 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_107 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_108 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_109 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_110 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_111 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_112 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_113 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_114 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_115 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_116 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_117 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_118 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_119 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_120 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_121 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_122 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a2 = 2 * a3) (l3 : a4 = 3 * a3 + 1) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_123 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_124 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_125 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_126 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_127 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_128 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_129 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_130 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_131 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_132 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_133 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_134 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_135 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a4 = 2 * a5) (l5 : a6 = 3 * a5 + 1) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_136 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_137 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_138 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_139 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_140 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a6 = 2 * a7) (l7 : a8 = 3 * a7 + 1) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_141 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a9 = 2 * a10) : False := by
  omega

theorem leaf_142 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a8 = 2 * a9) (l9 : a10 = 3 * a9 + 1) : False := by
  omega

theorem leaf_143 (n : Nat) (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat) (a9 : Nat) (a10 : Nat) (hn : 0 < n) (ha0 : a0 = n) (hfix : a10 = n) (l0 : a1 = 3 * a0 + 1) (l1 : a1 = 2 * a2) (l2 : a3 = 3 * a2 + 1) (l3 : a3 = 2 * a4) (l4 : a5 = 3 * a4 + 1) (l5 : a5 = 2 * a6) (l6 : a7 = 3 * a6 + 1) (l7 : a7 = 2 * a8) (l8 : a9 = 3 * a8 + 1) (l9 : a9 = 2 * a10) : False := by
  omega

theorem no_other_ten_cycle (n : Nat) (hn : 0 < n) : orbit n 10 = n → False := by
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
  let a10 := step a9
  have ha0 : a0 = n := rfl
  have hs1 : a1 = step a0 := rfl
  have hs2 : a2 = step a1 := rfl
  have hs3 : a3 = step a2 := rfl
  have hs4 : a4 = step a3 := rfl
  have hs5 : a5 = step a4 := rfl
  have hs6 : a6 = step a5 := rfl
  have hs7 : a7 = step a6 := rfl
  have hs8 : a8 = step a7 := rfl
  have hs9 : a9 = step a8 := rfl
  have hs10 : a10 = step a9 := rfl
  have hfix : a10 = n := by simpa [orbit, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] using h
  clear h
  clear_value a0
  clear_value a1
  clear_value a2
  clear_value a3
  clear_value a4
  clear_value a5
  clear_value a6
  clear_value a7
  clear_value a8
  clear_value a9
  clear_value a10
  by_cases p0 : a0 % 2 = 0
  ·
    have ha1 : a1 = a0 / 2 := by simpa [step, p0] using hs1
    have he0 : a0 = 2 * a1 := even_unstep a0 a1 ha1 p0
    clear ha1 hs1
    by_cases p1 : a1 % 2 = 0
    ·
      have ha2 : a2 = a1 / 2 := by simpa [step, p1] using hs2
      have he1 : a1 = 2 * a2 := even_unstep a1 a2 ha2 p1
      clear ha2 hs2
      by_cases p2 : a2 % 2 = 0
      ·
        have ha3 : a3 = a2 / 2 := by simpa [step, p2] using hs3
        have he2 : a2 = 2 * a3 := even_unstep a2 a3 ha3 p2
        clear ha3 hs3
        by_cases p3 : a3 % 2 = 0
        ·
          have ha4 : a4 = a3 / 2 := by simpa [step, p3] using hs4
          have he3 : a3 = 2 * a4 := even_unstep a3 a4 ha4 p3
          clear ha4 hs4
          by_cases p4 : a4 % 2 = 0
          ·
            have ha5 : a5 = a4 / 2 := by simpa [step, p4] using hs5
            have he4 : a4 = 2 * a5 := even_unstep a4 a5 ha5 p4
            clear ha5 hs5
            by_cases p5 : a5 % 2 = 0
            ·
              have ha6 : a6 = a5 / 2 := by simpa [step, p5] using hs6
              have he5 : a5 = 2 * a6 := even_unstep a5 a6 ha6 p5
              clear ha6 hs6
              by_cases p6 : a6 % 2 = 0
              ·
                have ha7 : a7 = a6 / 2 := by simpa [step, p6] using hs7
                have he6 : a6 = 2 * a7 := even_unstep a6 a7 ha7 p6
                clear ha7 hs7
                by_cases p7 : a7 % 2 = 0
                ·
                  have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
                  have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
                  clear ha8 hs8
                  by_cases p8 : a8 % 2 = 0
                  ·
                    have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                    have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                    clear ha9 hs9
                    by_cases p9 : a9 % 2 = 0
                    ·
                      have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                      have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                      clear ha10 hs10
                      exact leaf_0 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 he3 he4 he5 he6 he7 he8 he9
                    ·
                      have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                      clear hs10
                      have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                      exact leaf_1 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 he3 he4 he5 he6 he7 he8 ha10
                  ·
                    have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
                    clear hs9
                    have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
                    have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                    have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                    clear ha10 hs10
                    exact leaf_2 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 he3 he4 he5 he6 he7 ha9 he9
                ·
                  have ha8 : a8 = 3 * a7 + 1 := by simpa [step, p7] using hs8
                  clear hs8
                  have p8 : a8 % 2 = 0 := by rw [ha8]; exact odd_step_even a7 p7
                  have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                  have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                  clear ha9 hs9
                  by_cases p9 : a9 % 2 = 0
                  ·
                    have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                    have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                    clear ha10 hs10
                    exact leaf_3 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 he3 he4 he5 he6 ha8 he8 he9
                  ·
                    have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                    clear hs10
                    have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                    exact leaf_4 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 he3 he4 he5 he6 ha8 he8 ha10
              ·
                have ha7 : a7 = 3 * a6 + 1 := by simpa [step, p6] using hs7
                clear hs7
                have p7 : a7 % 2 = 0 := by rw [ha7]; exact odd_step_even a6 p6
                have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
                have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
                clear ha8 hs8
                by_cases p8 : a8 % 2 = 0
                ·
                  have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                  have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                  clear ha9 hs9
                  by_cases p9 : a9 % 2 = 0
                  ·
                    have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                    have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                    clear ha10 hs10
                    exact leaf_5 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 he3 he4 he5 ha7 he7 he8 he9
                  ·
                    have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                    clear hs10
                    have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                    exact leaf_6 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 he3 he4 he5 ha7 he7 he8 ha10
                ·
                  have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
                  clear hs9
                  have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_7 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 he3 he4 he5 ha7 he7 ha9 he9
            ·
              have ha6 : a6 = 3 * a5 + 1 := by simpa [step, p5] using hs6
              clear hs6
              have p6 : a6 % 2 = 0 := by rw [ha6]; exact odd_step_even a5 p5
              have ha7 : a7 = a6 / 2 := by simpa [step, p6] using hs7
              have he6 : a6 = 2 * a7 := even_unstep a6 a7 ha7 p6
              clear ha7 hs7
              by_cases p7 : a7 % 2 = 0
              ·
                have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
                have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
                clear ha8 hs8
                by_cases p8 : a8 % 2 = 0
                ·
                  have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                  have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                  clear ha9 hs9
                  by_cases p9 : a9 % 2 = 0
                  ·
                    have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                    have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                    clear ha10 hs10
                    exact leaf_8 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 he3 he4 ha6 he6 he7 he8 he9
                  ·
                    have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                    clear hs10
                    have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                    exact leaf_9 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 he3 he4 ha6 he6 he7 he8 ha10
                ·
                  have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
                  clear hs9
                  have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_10 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 he3 he4 ha6 he6 he7 ha9 he9
              ·
                have ha8 : a8 = 3 * a7 + 1 := by simpa [step, p7] using hs8
                clear hs8
                have p8 : a8 % 2 = 0 := by rw [ha8]; exact odd_step_even a7 p7
                have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                clear ha9 hs9
                by_cases p9 : a9 % 2 = 0
                ·
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_11 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 he3 he4 ha6 he6 ha8 he8 he9
                ·
                  have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                  clear hs10
                  have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                  exact leaf_12 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 he3 he4 ha6 he6 ha8 he8 ha10
          ·
            have ha5 : a5 = 3 * a4 + 1 := by simpa [step, p4] using hs5
            clear hs5
            have p5 : a5 % 2 = 0 := by rw [ha5]; exact odd_step_even a4 p4
            have ha6 : a6 = a5 / 2 := by simpa [step, p5] using hs6
            have he5 : a5 = 2 * a6 := even_unstep a5 a6 ha6 p5
            clear ha6 hs6
            by_cases p6 : a6 % 2 = 0
            ·
              have ha7 : a7 = a6 / 2 := by simpa [step, p6] using hs7
              have he6 : a6 = 2 * a7 := even_unstep a6 a7 ha7 p6
              clear ha7 hs7
              by_cases p7 : a7 % 2 = 0
              ·
                have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
                have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
                clear ha8 hs8
                by_cases p8 : a8 % 2 = 0
                ·
                  have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                  have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                  clear ha9 hs9
                  by_cases p9 : a9 % 2 = 0
                  ·
                    have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                    have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                    clear ha10 hs10
                    exact leaf_13 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 he3 ha5 he5 he6 he7 he8 he9
                  ·
                    have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                    clear hs10
                    have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                    exact leaf_14 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 he3 ha5 he5 he6 he7 he8 ha10
                ·
                  have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
                  clear hs9
                  have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_15 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 he3 ha5 he5 he6 he7 ha9 he9
              ·
                have ha8 : a8 = 3 * a7 + 1 := by simpa [step, p7] using hs8
                clear hs8
                have p8 : a8 % 2 = 0 := by rw [ha8]; exact odd_step_even a7 p7
                have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                clear ha9 hs9
                by_cases p9 : a9 % 2 = 0
                ·
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_16 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 he3 ha5 he5 he6 ha8 he8 he9
                ·
                  have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                  clear hs10
                  have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                  exact leaf_17 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 he3 ha5 he5 he6 ha8 he8 ha10
            ·
              have ha7 : a7 = 3 * a6 + 1 := by simpa [step, p6] using hs7
              clear hs7
              have p7 : a7 % 2 = 0 := by rw [ha7]; exact odd_step_even a6 p6
              have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
              have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
              clear ha8 hs8
              by_cases p8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                clear ha9 hs9
                by_cases p9 : a9 % 2 = 0
                ·
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_18 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 he3 ha5 he5 ha7 he7 he8 he9
                ·
                  have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                  clear hs10
                  have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                  exact leaf_19 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 he3 ha5 he5 ha7 he7 he8 ha10
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
                clear hs9
                have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_20 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 he3 ha5 he5 ha7 he7 ha9 he9
        ·
          have ha4 : a4 = 3 * a3 + 1 := by simpa [step, p3] using hs4
          clear hs4
          have p4 : a4 % 2 = 0 := by rw [ha4]; exact odd_step_even a3 p3
          have ha5 : a5 = a4 / 2 := by simpa [step, p4] using hs5
          have he4 : a4 = 2 * a5 := even_unstep a4 a5 ha5 p4
          clear ha5 hs5
          by_cases p5 : a5 % 2 = 0
          ·
            have ha6 : a6 = a5 / 2 := by simpa [step, p5] using hs6
            have he5 : a5 = 2 * a6 := even_unstep a5 a6 ha6 p5
            clear ha6 hs6
            by_cases p6 : a6 % 2 = 0
            ·
              have ha7 : a7 = a6 / 2 := by simpa [step, p6] using hs7
              have he6 : a6 = 2 * a7 := even_unstep a6 a7 ha7 p6
              clear ha7 hs7
              by_cases p7 : a7 % 2 = 0
              ·
                have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
                have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
                clear ha8 hs8
                by_cases p8 : a8 % 2 = 0
                ·
                  have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                  have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                  clear ha9 hs9
                  by_cases p9 : a9 % 2 = 0
                  ·
                    have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                    have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                    clear ha10 hs10
                    exact leaf_21 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 ha4 he4 he5 he6 he7 he8 he9
                  ·
                    have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                    clear hs10
                    have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                    exact leaf_22 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 ha4 he4 he5 he6 he7 he8 ha10
                ·
                  have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
                  clear hs9
                  have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_23 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 ha4 he4 he5 he6 he7 ha9 he9
              ·
                have ha8 : a8 = 3 * a7 + 1 := by simpa [step, p7] using hs8
                clear hs8
                have p8 : a8 % 2 = 0 := by rw [ha8]; exact odd_step_even a7 p7
                have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                clear ha9 hs9
                by_cases p9 : a9 % 2 = 0
                ·
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_24 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 ha4 he4 he5 he6 ha8 he8 he9
                ·
                  have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                  clear hs10
                  have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                  exact leaf_25 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 ha4 he4 he5 he6 ha8 he8 ha10
            ·
              have ha7 : a7 = 3 * a6 + 1 := by simpa [step, p6] using hs7
              clear hs7
              have p7 : a7 % 2 = 0 := by rw [ha7]; exact odd_step_even a6 p6
              have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
              have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
              clear ha8 hs8
              by_cases p8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                clear ha9 hs9
                by_cases p9 : a9 % 2 = 0
                ·
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_26 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 ha4 he4 he5 ha7 he7 he8 he9
                ·
                  have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                  clear hs10
                  have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                  exact leaf_27 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 ha4 he4 he5 ha7 he7 he8 ha10
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
                clear hs9
                have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_28 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 ha4 he4 he5 ha7 he7 ha9 he9
          ·
            have ha6 : a6 = 3 * a5 + 1 := by simpa [step, p5] using hs6
            clear hs6
            have p6 : a6 % 2 = 0 := by rw [ha6]; exact odd_step_even a5 p5
            have ha7 : a7 = a6 / 2 := by simpa [step, p6] using hs7
            have he6 : a6 = 2 * a7 := even_unstep a6 a7 ha7 p6
            clear ha7 hs7
            by_cases p7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
              have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
              clear ha8 hs8
              by_cases p8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                clear ha9 hs9
                by_cases p9 : a9 % 2 = 0
                ·
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_29 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 ha4 he4 ha6 he6 he7 he8 he9
                ·
                  have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                  clear hs10
                  have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                  exact leaf_30 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 ha4 he4 ha6 he6 he7 he8 ha10
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
                clear hs9
                have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_31 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 ha4 he4 ha6 he6 he7 ha9 he9
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, p7] using hs8
              clear hs8
              have p8 : a8 % 2 = 0 := by rw [ha8]; exact odd_step_even a7 p7
              have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
              have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
              clear ha9 hs9
              by_cases p9 : a9 % 2 = 0
              ·
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_32 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 ha4 he4 ha6 he6 ha8 he8 he9
              ·
                have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                clear hs10
                have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                exact leaf_33 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 he2 ha4 he4 ha6 he6 ha8 he8 ha10
      ·
        have ha3 : a3 = 3 * a2 + 1 := by simpa [step, p2] using hs3
        clear hs3
        have p3 : a3 % 2 = 0 := by rw [ha3]; exact odd_step_even a2 p2
        have ha4 : a4 = a3 / 2 := by simpa [step, p3] using hs4
        have he3 : a3 = 2 * a4 := even_unstep a3 a4 ha4 p3
        clear ha4 hs4
        by_cases p4 : a4 % 2 = 0
        ·
          have ha5 : a5 = a4 / 2 := by simpa [step, p4] using hs5
          have he4 : a4 = 2 * a5 := even_unstep a4 a5 ha5 p4
          clear ha5 hs5
          by_cases p5 : a5 % 2 = 0
          ·
            have ha6 : a6 = a5 / 2 := by simpa [step, p5] using hs6
            have he5 : a5 = 2 * a6 := even_unstep a5 a6 ha6 p5
            clear ha6 hs6
            by_cases p6 : a6 % 2 = 0
            ·
              have ha7 : a7 = a6 / 2 := by simpa [step, p6] using hs7
              have he6 : a6 = 2 * a7 := even_unstep a6 a7 ha7 p6
              clear ha7 hs7
              by_cases p7 : a7 % 2 = 0
              ·
                have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
                have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
                clear ha8 hs8
                by_cases p8 : a8 % 2 = 0
                ·
                  have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                  have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                  clear ha9 hs9
                  by_cases p9 : a9 % 2 = 0
                  ·
                    have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                    have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                    clear ha10 hs10
                    exact leaf_34 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 ha3 he3 he4 he5 he6 he7 he8 he9
                  ·
                    have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                    clear hs10
                    have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                    exact leaf_35 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 ha3 he3 he4 he5 he6 he7 he8 ha10
                ·
                  have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
                  clear hs9
                  have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_36 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 ha3 he3 he4 he5 he6 he7 ha9 he9
              ·
                have ha8 : a8 = 3 * a7 + 1 := by simpa [step, p7] using hs8
                clear hs8
                have p8 : a8 % 2 = 0 := by rw [ha8]; exact odd_step_even a7 p7
                have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                clear ha9 hs9
                by_cases p9 : a9 % 2 = 0
                ·
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_37 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 ha3 he3 he4 he5 he6 ha8 he8 he9
                ·
                  have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                  clear hs10
                  have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                  exact leaf_38 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 ha3 he3 he4 he5 he6 ha8 he8 ha10
            ·
              have ha7 : a7 = 3 * a6 + 1 := by simpa [step, p6] using hs7
              clear hs7
              have p7 : a7 % 2 = 0 := by rw [ha7]; exact odd_step_even a6 p6
              have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
              have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
              clear ha8 hs8
              by_cases p8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                clear ha9 hs9
                by_cases p9 : a9 % 2 = 0
                ·
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_39 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 ha3 he3 he4 he5 ha7 he7 he8 he9
                ·
                  have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                  clear hs10
                  have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                  exact leaf_40 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 ha3 he3 he4 he5 ha7 he7 he8 ha10
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
                clear hs9
                have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_41 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 ha3 he3 he4 he5 ha7 he7 ha9 he9
          ·
            have ha6 : a6 = 3 * a5 + 1 := by simpa [step, p5] using hs6
            clear hs6
            have p6 : a6 % 2 = 0 := by rw [ha6]; exact odd_step_even a5 p5
            have ha7 : a7 = a6 / 2 := by simpa [step, p6] using hs7
            have he6 : a6 = 2 * a7 := even_unstep a6 a7 ha7 p6
            clear ha7 hs7
            by_cases p7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
              have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
              clear ha8 hs8
              by_cases p8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                clear ha9 hs9
                by_cases p9 : a9 % 2 = 0
                ·
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_42 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 ha3 he3 he4 ha6 he6 he7 he8 he9
                ·
                  have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                  clear hs10
                  have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                  exact leaf_43 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 ha3 he3 he4 ha6 he6 he7 he8 ha10
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
                clear hs9
                have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_44 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 ha3 he3 he4 ha6 he6 he7 ha9 he9
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, p7] using hs8
              clear hs8
              have p8 : a8 % 2 = 0 := by rw [ha8]; exact odd_step_even a7 p7
              have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
              have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
              clear ha9 hs9
              by_cases p9 : a9 % 2 = 0
              ·
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_45 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 ha3 he3 he4 ha6 he6 ha8 he8 he9
              ·
                have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                clear hs10
                have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                exact leaf_46 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 ha3 he3 he4 ha6 he6 ha8 he8 ha10
        ·
          have ha5 : a5 = 3 * a4 + 1 := by simpa [step, p4] using hs5
          clear hs5
          have p5 : a5 % 2 = 0 := by rw [ha5]; exact odd_step_even a4 p4
          have ha6 : a6 = a5 / 2 := by simpa [step, p5] using hs6
          have he5 : a5 = 2 * a6 := even_unstep a5 a6 ha6 p5
          clear ha6 hs6
          by_cases p6 : a6 % 2 = 0
          ·
            have ha7 : a7 = a6 / 2 := by simpa [step, p6] using hs7
            have he6 : a6 = 2 * a7 := even_unstep a6 a7 ha7 p6
            clear ha7 hs7
            by_cases p7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
              have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
              clear ha8 hs8
              by_cases p8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                clear ha9 hs9
                by_cases p9 : a9 % 2 = 0
                ·
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_47 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 ha3 he3 ha5 he5 he6 he7 he8 he9
                ·
                  have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                  clear hs10
                  have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                  exact leaf_48 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 ha3 he3 ha5 he5 he6 he7 he8 ha10
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
                clear hs9
                have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_49 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 ha3 he3 ha5 he5 he6 he7 ha9 he9
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, p7] using hs8
              clear hs8
              have p8 : a8 % 2 = 0 := by rw [ha8]; exact odd_step_even a7 p7
              have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
              have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
              clear ha9 hs9
              by_cases p9 : a9 % 2 = 0
              ·
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_50 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 ha3 he3 ha5 he5 he6 ha8 he8 he9
              ·
                have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                clear hs10
                have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                exact leaf_51 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 ha3 he3 ha5 he5 he6 ha8 he8 ha10
          ·
            have ha7 : a7 = 3 * a6 + 1 := by simpa [step, p6] using hs7
            clear hs7
            have p7 : a7 % 2 = 0 := by rw [ha7]; exact odd_step_even a6 p6
            have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
            have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
            clear ha8 hs8
            by_cases p8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
              have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
              clear ha9 hs9
              by_cases p9 : a9 % 2 = 0
              ·
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_52 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 ha3 he3 ha5 he5 ha7 he7 he8 he9
              ·
                have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                clear hs10
                have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                exact leaf_53 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 ha3 he3 ha5 he5 ha7 he7 he8 ha10
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
              clear hs9
              have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
              have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
              have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
              clear ha10 hs10
              exact leaf_54 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 he1 ha3 he3 ha5 he5 ha7 he7 ha9 he9
    ·
      have ha2 : a2 = 3 * a1 + 1 := by simpa [step, p1] using hs2
      clear hs2
      have p2 : a2 % 2 = 0 := by rw [ha2]; exact odd_step_even a1 p1
      have ha3 : a3 = a2 / 2 := by simpa [step, p2] using hs3
      have he2 : a2 = 2 * a3 := even_unstep a2 a3 ha3 p2
      clear ha3 hs3
      by_cases p3 : a3 % 2 = 0
      ·
        have ha4 : a4 = a3 / 2 := by simpa [step, p3] using hs4
        have he3 : a3 = 2 * a4 := even_unstep a3 a4 ha4 p3
        clear ha4 hs4
        by_cases p4 : a4 % 2 = 0
        ·
          have ha5 : a5 = a4 / 2 := by simpa [step, p4] using hs5
          have he4 : a4 = 2 * a5 := even_unstep a4 a5 ha5 p4
          clear ha5 hs5
          by_cases p5 : a5 % 2 = 0
          ·
            have ha6 : a6 = a5 / 2 := by simpa [step, p5] using hs6
            have he5 : a5 = 2 * a6 := even_unstep a5 a6 ha6 p5
            clear ha6 hs6
            by_cases p6 : a6 % 2 = 0
            ·
              have ha7 : a7 = a6 / 2 := by simpa [step, p6] using hs7
              have he6 : a6 = 2 * a7 := even_unstep a6 a7 ha7 p6
              clear ha7 hs7
              by_cases p7 : a7 % 2 = 0
              ·
                have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
                have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
                clear ha8 hs8
                by_cases p8 : a8 % 2 = 0
                ·
                  have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                  have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                  clear ha9 hs9
                  by_cases p9 : a9 % 2 = 0
                  ·
                    have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                    have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                    clear ha10 hs10
                    exact leaf_55 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 he3 he4 he5 he6 he7 he8 he9
                  ·
                    have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                    clear hs10
                    have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                    exact leaf_56 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 he3 he4 he5 he6 he7 he8 ha10
                ·
                  have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
                  clear hs9
                  have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_57 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 he3 he4 he5 he6 he7 ha9 he9
              ·
                have ha8 : a8 = 3 * a7 + 1 := by simpa [step, p7] using hs8
                clear hs8
                have p8 : a8 % 2 = 0 := by rw [ha8]; exact odd_step_even a7 p7
                have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                clear ha9 hs9
                by_cases p9 : a9 % 2 = 0
                ·
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_58 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 he3 he4 he5 he6 ha8 he8 he9
                ·
                  have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                  clear hs10
                  have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                  exact leaf_59 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 he3 he4 he5 he6 ha8 he8 ha10
            ·
              have ha7 : a7 = 3 * a6 + 1 := by simpa [step, p6] using hs7
              clear hs7
              have p7 : a7 % 2 = 0 := by rw [ha7]; exact odd_step_even a6 p6
              have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
              have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
              clear ha8 hs8
              by_cases p8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                clear ha9 hs9
                by_cases p9 : a9 % 2 = 0
                ·
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_60 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 he3 he4 he5 ha7 he7 he8 he9
                ·
                  have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                  clear hs10
                  have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                  exact leaf_61 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 he3 he4 he5 ha7 he7 he8 ha10
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
                clear hs9
                have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_62 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 he3 he4 he5 ha7 he7 ha9 he9
          ·
            have ha6 : a6 = 3 * a5 + 1 := by simpa [step, p5] using hs6
            clear hs6
            have p6 : a6 % 2 = 0 := by rw [ha6]; exact odd_step_even a5 p5
            have ha7 : a7 = a6 / 2 := by simpa [step, p6] using hs7
            have he6 : a6 = 2 * a7 := even_unstep a6 a7 ha7 p6
            clear ha7 hs7
            by_cases p7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
              have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
              clear ha8 hs8
              by_cases p8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                clear ha9 hs9
                by_cases p9 : a9 % 2 = 0
                ·
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_63 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 he3 he4 ha6 he6 he7 he8 he9
                ·
                  have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                  clear hs10
                  have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                  exact leaf_64 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 he3 he4 ha6 he6 he7 he8 ha10
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
                clear hs9
                have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_65 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 he3 he4 ha6 he6 he7 ha9 he9
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, p7] using hs8
              clear hs8
              have p8 : a8 % 2 = 0 := by rw [ha8]; exact odd_step_even a7 p7
              have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
              have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
              clear ha9 hs9
              by_cases p9 : a9 % 2 = 0
              ·
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_66 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 he3 he4 ha6 he6 ha8 he8 he9
              ·
                have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                clear hs10
                have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                exact leaf_67 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 he3 he4 ha6 he6 ha8 he8 ha10
        ·
          have ha5 : a5 = 3 * a4 + 1 := by simpa [step, p4] using hs5
          clear hs5
          have p5 : a5 % 2 = 0 := by rw [ha5]; exact odd_step_even a4 p4
          have ha6 : a6 = a5 / 2 := by simpa [step, p5] using hs6
          have he5 : a5 = 2 * a6 := even_unstep a5 a6 ha6 p5
          clear ha6 hs6
          by_cases p6 : a6 % 2 = 0
          ·
            have ha7 : a7 = a6 / 2 := by simpa [step, p6] using hs7
            have he6 : a6 = 2 * a7 := even_unstep a6 a7 ha7 p6
            clear ha7 hs7
            by_cases p7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
              have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
              clear ha8 hs8
              by_cases p8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                clear ha9 hs9
                by_cases p9 : a9 % 2 = 0
                ·
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_68 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 he3 ha5 he5 he6 he7 he8 he9
                ·
                  have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                  clear hs10
                  have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                  exact leaf_69 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 he3 ha5 he5 he6 he7 he8 ha10
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
                clear hs9
                have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_70 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 he3 ha5 he5 he6 he7 ha9 he9
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, p7] using hs8
              clear hs8
              have p8 : a8 % 2 = 0 := by rw [ha8]; exact odd_step_even a7 p7
              have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
              have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
              clear ha9 hs9
              by_cases p9 : a9 % 2 = 0
              ·
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_71 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 he3 ha5 he5 he6 ha8 he8 he9
              ·
                have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                clear hs10
                have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                exact leaf_72 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 he3 ha5 he5 he6 ha8 he8 ha10
          ·
            have ha7 : a7 = 3 * a6 + 1 := by simpa [step, p6] using hs7
            clear hs7
            have p7 : a7 % 2 = 0 := by rw [ha7]; exact odd_step_even a6 p6
            have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
            have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
            clear ha8 hs8
            by_cases p8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
              have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
              clear ha9 hs9
              by_cases p9 : a9 % 2 = 0
              ·
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_73 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 he3 ha5 he5 ha7 he7 he8 he9
              ·
                have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                clear hs10
                have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                exact leaf_74 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 he3 ha5 he5 ha7 he7 he8 ha10
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
              clear hs9
              have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
              have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
              have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
              clear ha10 hs10
              exact leaf_75 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 he3 ha5 he5 ha7 he7 ha9 he9
      ·
        have ha4 : a4 = 3 * a3 + 1 := by simpa [step, p3] using hs4
        clear hs4
        have p4 : a4 % 2 = 0 := by rw [ha4]; exact odd_step_even a3 p3
        have ha5 : a5 = a4 / 2 := by simpa [step, p4] using hs5
        have he4 : a4 = 2 * a5 := even_unstep a4 a5 ha5 p4
        clear ha5 hs5
        by_cases p5 : a5 % 2 = 0
        ·
          have ha6 : a6 = a5 / 2 := by simpa [step, p5] using hs6
          have he5 : a5 = 2 * a6 := even_unstep a5 a6 ha6 p5
          clear ha6 hs6
          by_cases p6 : a6 % 2 = 0
          ·
            have ha7 : a7 = a6 / 2 := by simpa [step, p6] using hs7
            have he6 : a6 = 2 * a7 := even_unstep a6 a7 ha7 p6
            clear ha7 hs7
            by_cases p7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
              have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
              clear ha8 hs8
              by_cases p8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                clear ha9 hs9
                by_cases p9 : a9 % 2 = 0
                ·
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_76 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 ha4 he4 he5 he6 he7 he8 he9
                ·
                  have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                  clear hs10
                  have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                  exact leaf_77 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 ha4 he4 he5 he6 he7 he8 ha10
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
                clear hs9
                have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_78 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 ha4 he4 he5 he6 he7 ha9 he9
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, p7] using hs8
              clear hs8
              have p8 : a8 % 2 = 0 := by rw [ha8]; exact odd_step_even a7 p7
              have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
              have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
              clear ha9 hs9
              by_cases p9 : a9 % 2 = 0
              ·
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_79 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 ha4 he4 he5 he6 ha8 he8 he9
              ·
                have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                clear hs10
                have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                exact leaf_80 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 ha4 he4 he5 he6 ha8 he8 ha10
          ·
            have ha7 : a7 = 3 * a6 + 1 := by simpa [step, p6] using hs7
            clear hs7
            have p7 : a7 % 2 = 0 := by rw [ha7]; exact odd_step_even a6 p6
            have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
            have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
            clear ha8 hs8
            by_cases p8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
              have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
              clear ha9 hs9
              by_cases p9 : a9 % 2 = 0
              ·
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_81 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 ha4 he4 he5 ha7 he7 he8 he9
              ·
                have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                clear hs10
                have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                exact leaf_82 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 ha4 he4 he5 ha7 he7 he8 ha10
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
              clear hs9
              have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
              have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
              have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
              clear ha10 hs10
              exact leaf_83 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 ha4 he4 he5 ha7 he7 ha9 he9
        ·
          have ha6 : a6 = 3 * a5 + 1 := by simpa [step, p5] using hs6
          clear hs6
          have p6 : a6 % 2 = 0 := by rw [ha6]; exact odd_step_even a5 p5
          have ha7 : a7 = a6 / 2 := by simpa [step, p6] using hs7
          have he6 : a6 = 2 * a7 := even_unstep a6 a7 ha7 p6
          clear ha7 hs7
          by_cases p7 : a7 % 2 = 0
          ·
            have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
            have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
            clear ha8 hs8
            by_cases p8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
              have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
              clear ha9 hs9
              by_cases p9 : a9 % 2 = 0
              ·
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_84 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 ha4 he4 ha6 he6 he7 he8 he9
              ·
                have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                clear hs10
                have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                exact leaf_85 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 ha4 he4 ha6 he6 he7 he8 ha10
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
              clear hs9
              have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
              have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
              have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
              clear ha10 hs10
              exact leaf_86 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 ha4 he4 ha6 he6 he7 ha9 he9
          ·
            have ha8 : a8 = 3 * a7 + 1 := by simpa [step, p7] using hs8
            clear hs8
            have p8 : a8 % 2 = 0 := by rw [ha8]; exact odd_step_even a7 p7
            have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
            have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
            clear ha9 hs9
            by_cases p9 : a9 % 2 = 0
            ·
              have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
              have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
              clear ha10 hs10
              exact leaf_87 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 ha4 he4 ha6 he6 ha8 he8 he9
            ·
              have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
              clear hs10
              have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
              exact leaf_88 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix he0 ha2 he2 ha4 he4 ha6 he6 ha8 he8 ha10
  ·
    have ha1 : a1 = 3 * a0 + 1 := by simpa [step, p0] using hs1
    clear hs1
    have p1 : a1 % 2 = 0 := by rw [ha1]; exact odd_step_even a0 p0
    have ha2 : a2 = a1 / 2 := by simpa [step, p1] using hs2
    have he1 : a1 = 2 * a2 := even_unstep a1 a2 ha2 p1
    clear ha2 hs2
    by_cases p2 : a2 % 2 = 0
    ·
      have ha3 : a3 = a2 / 2 := by simpa [step, p2] using hs3
      have he2 : a2 = 2 * a3 := even_unstep a2 a3 ha3 p2
      clear ha3 hs3
      by_cases p3 : a3 % 2 = 0
      ·
        have ha4 : a4 = a3 / 2 := by simpa [step, p3] using hs4
        have he3 : a3 = 2 * a4 := even_unstep a3 a4 ha4 p3
        clear ha4 hs4
        by_cases p4 : a4 % 2 = 0
        ·
          have ha5 : a5 = a4 / 2 := by simpa [step, p4] using hs5
          have he4 : a4 = 2 * a5 := even_unstep a4 a5 ha5 p4
          clear ha5 hs5
          by_cases p5 : a5 % 2 = 0
          ·
            have ha6 : a6 = a5 / 2 := by simpa [step, p5] using hs6
            have he5 : a5 = 2 * a6 := even_unstep a5 a6 ha6 p5
            clear ha6 hs6
            by_cases p6 : a6 % 2 = 0
            ·
              have ha7 : a7 = a6 / 2 := by simpa [step, p6] using hs7
              have he6 : a6 = 2 * a7 := even_unstep a6 a7 ha7 p6
              clear ha7 hs7
              by_cases p7 : a7 % 2 = 0
              ·
                have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
                have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
                clear ha8 hs8
                by_cases p8 : a8 % 2 = 0
                ·
                  have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                  have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                  clear ha9 hs9
                  by_cases p9 : a9 % 2 = 0
                  ·
                    have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                    have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                    clear ha10 hs10
                    exact leaf_89 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 he3 he4 he5 he6 he7 he8 he9
                  ·
                    have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                    clear hs10
                    have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                    exact leaf_90 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 he3 he4 he5 he6 he7 he8 ha10
                ·
                  have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
                  clear hs9
                  have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_91 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 he3 he4 he5 he6 he7 ha9 he9
              ·
                have ha8 : a8 = 3 * a7 + 1 := by simpa [step, p7] using hs8
                clear hs8
                have p8 : a8 % 2 = 0 := by rw [ha8]; exact odd_step_even a7 p7
                have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                clear ha9 hs9
                by_cases p9 : a9 % 2 = 0
                ·
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_92 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 he3 he4 he5 he6 ha8 he8 he9
                ·
                  have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                  clear hs10
                  have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                  exact leaf_93 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 he3 he4 he5 he6 ha8 he8 ha10
            ·
              have ha7 : a7 = 3 * a6 + 1 := by simpa [step, p6] using hs7
              clear hs7
              have p7 : a7 % 2 = 0 := by rw [ha7]; exact odd_step_even a6 p6
              have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
              have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
              clear ha8 hs8
              by_cases p8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                clear ha9 hs9
                by_cases p9 : a9 % 2 = 0
                ·
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_94 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 he3 he4 he5 ha7 he7 he8 he9
                ·
                  have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                  clear hs10
                  have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                  exact leaf_95 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 he3 he4 he5 ha7 he7 he8 ha10
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
                clear hs9
                have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_96 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 he3 he4 he5 ha7 he7 ha9 he9
          ·
            have ha6 : a6 = 3 * a5 + 1 := by simpa [step, p5] using hs6
            clear hs6
            have p6 : a6 % 2 = 0 := by rw [ha6]; exact odd_step_even a5 p5
            have ha7 : a7 = a6 / 2 := by simpa [step, p6] using hs7
            have he6 : a6 = 2 * a7 := even_unstep a6 a7 ha7 p6
            clear ha7 hs7
            by_cases p7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
              have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
              clear ha8 hs8
              by_cases p8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                clear ha9 hs9
                by_cases p9 : a9 % 2 = 0
                ·
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_97 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 he3 he4 ha6 he6 he7 he8 he9
                ·
                  have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                  clear hs10
                  have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                  exact leaf_98 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 he3 he4 ha6 he6 he7 he8 ha10
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
                clear hs9
                have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_99 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 he3 he4 ha6 he6 he7 ha9 he9
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, p7] using hs8
              clear hs8
              have p8 : a8 % 2 = 0 := by rw [ha8]; exact odd_step_even a7 p7
              have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
              have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
              clear ha9 hs9
              by_cases p9 : a9 % 2 = 0
              ·
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_100 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 he3 he4 ha6 he6 ha8 he8 he9
              ·
                have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                clear hs10
                have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                exact leaf_101 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 he3 he4 ha6 he6 ha8 he8 ha10
        ·
          have ha5 : a5 = 3 * a4 + 1 := by simpa [step, p4] using hs5
          clear hs5
          have p5 : a5 % 2 = 0 := by rw [ha5]; exact odd_step_even a4 p4
          have ha6 : a6 = a5 / 2 := by simpa [step, p5] using hs6
          have he5 : a5 = 2 * a6 := even_unstep a5 a6 ha6 p5
          clear ha6 hs6
          by_cases p6 : a6 % 2 = 0
          ·
            have ha7 : a7 = a6 / 2 := by simpa [step, p6] using hs7
            have he6 : a6 = 2 * a7 := even_unstep a6 a7 ha7 p6
            clear ha7 hs7
            by_cases p7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
              have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
              clear ha8 hs8
              by_cases p8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                clear ha9 hs9
                by_cases p9 : a9 % 2 = 0
                ·
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_102 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 he3 ha5 he5 he6 he7 he8 he9
                ·
                  have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                  clear hs10
                  have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                  exact leaf_103 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 he3 ha5 he5 he6 he7 he8 ha10
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
                clear hs9
                have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_104 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 he3 ha5 he5 he6 he7 ha9 he9
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, p7] using hs8
              clear hs8
              have p8 : a8 % 2 = 0 := by rw [ha8]; exact odd_step_even a7 p7
              have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
              have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
              clear ha9 hs9
              by_cases p9 : a9 % 2 = 0
              ·
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_105 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 he3 ha5 he5 he6 ha8 he8 he9
              ·
                have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                clear hs10
                have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                exact leaf_106 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 he3 ha5 he5 he6 ha8 he8 ha10
          ·
            have ha7 : a7 = 3 * a6 + 1 := by simpa [step, p6] using hs7
            clear hs7
            have p7 : a7 % 2 = 0 := by rw [ha7]; exact odd_step_even a6 p6
            have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
            have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
            clear ha8 hs8
            by_cases p8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
              have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
              clear ha9 hs9
              by_cases p9 : a9 % 2 = 0
              ·
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_107 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 he3 ha5 he5 ha7 he7 he8 he9
              ·
                have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                clear hs10
                have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                exact leaf_108 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 he3 ha5 he5 ha7 he7 he8 ha10
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
              clear hs9
              have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
              have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
              have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
              clear ha10 hs10
              exact leaf_109 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 he3 ha5 he5 ha7 he7 ha9 he9
      ·
        have ha4 : a4 = 3 * a3 + 1 := by simpa [step, p3] using hs4
        clear hs4
        have p4 : a4 % 2 = 0 := by rw [ha4]; exact odd_step_even a3 p3
        have ha5 : a5 = a4 / 2 := by simpa [step, p4] using hs5
        have he4 : a4 = 2 * a5 := even_unstep a4 a5 ha5 p4
        clear ha5 hs5
        by_cases p5 : a5 % 2 = 0
        ·
          have ha6 : a6 = a5 / 2 := by simpa [step, p5] using hs6
          have he5 : a5 = 2 * a6 := even_unstep a5 a6 ha6 p5
          clear ha6 hs6
          by_cases p6 : a6 % 2 = 0
          ·
            have ha7 : a7 = a6 / 2 := by simpa [step, p6] using hs7
            have he6 : a6 = 2 * a7 := even_unstep a6 a7 ha7 p6
            clear ha7 hs7
            by_cases p7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
              have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
              clear ha8 hs8
              by_cases p8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                clear ha9 hs9
                by_cases p9 : a9 % 2 = 0
                ·
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_110 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 ha4 he4 he5 he6 he7 he8 he9
                ·
                  have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                  clear hs10
                  have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                  exact leaf_111 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 ha4 he4 he5 he6 he7 he8 ha10
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
                clear hs9
                have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_112 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 ha4 he4 he5 he6 he7 ha9 he9
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, p7] using hs8
              clear hs8
              have p8 : a8 % 2 = 0 := by rw [ha8]; exact odd_step_even a7 p7
              have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
              have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
              clear ha9 hs9
              by_cases p9 : a9 % 2 = 0
              ·
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_113 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 ha4 he4 he5 he6 ha8 he8 he9
              ·
                have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                clear hs10
                have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                exact leaf_114 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 ha4 he4 he5 he6 ha8 he8 ha10
          ·
            have ha7 : a7 = 3 * a6 + 1 := by simpa [step, p6] using hs7
            clear hs7
            have p7 : a7 % 2 = 0 := by rw [ha7]; exact odd_step_even a6 p6
            have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
            have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
            clear ha8 hs8
            by_cases p8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
              have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
              clear ha9 hs9
              by_cases p9 : a9 % 2 = 0
              ·
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_115 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 ha4 he4 he5 ha7 he7 he8 he9
              ·
                have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                clear hs10
                have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                exact leaf_116 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 ha4 he4 he5 ha7 he7 he8 ha10
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
              clear hs9
              have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
              have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
              have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
              clear ha10 hs10
              exact leaf_117 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 ha4 he4 he5 ha7 he7 ha9 he9
        ·
          have ha6 : a6 = 3 * a5 + 1 := by simpa [step, p5] using hs6
          clear hs6
          have p6 : a6 % 2 = 0 := by rw [ha6]; exact odd_step_even a5 p5
          have ha7 : a7 = a6 / 2 := by simpa [step, p6] using hs7
          have he6 : a6 = 2 * a7 := even_unstep a6 a7 ha7 p6
          clear ha7 hs7
          by_cases p7 : a7 % 2 = 0
          ·
            have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
            have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
            clear ha8 hs8
            by_cases p8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
              have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
              clear ha9 hs9
              by_cases p9 : a9 % 2 = 0
              ·
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_118 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 ha4 he4 ha6 he6 he7 he8 he9
              ·
                have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                clear hs10
                have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                exact leaf_119 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 ha4 he4 ha6 he6 he7 he8 ha10
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
              clear hs9
              have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
              have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
              have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
              clear ha10 hs10
              exact leaf_120 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 ha4 he4 ha6 he6 he7 ha9 he9
          ·
            have ha8 : a8 = 3 * a7 + 1 := by simpa [step, p7] using hs8
            clear hs8
            have p8 : a8 % 2 = 0 := by rw [ha8]; exact odd_step_even a7 p7
            have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
            have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
            clear ha9 hs9
            by_cases p9 : a9 % 2 = 0
            ·
              have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
              have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
              clear ha10 hs10
              exact leaf_121 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 ha4 he4 ha6 he6 ha8 he8 he9
            ·
              have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
              clear hs10
              have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
              exact leaf_122 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 he2 ha4 he4 ha6 he6 ha8 he8 ha10
    ·
      have ha3 : a3 = 3 * a2 + 1 := by simpa [step, p2] using hs3
      clear hs3
      have p3 : a3 % 2 = 0 := by rw [ha3]; exact odd_step_even a2 p2
      have ha4 : a4 = a3 / 2 := by simpa [step, p3] using hs4
      have he3 : a3 = 2 * a4 := even_unstep a3 a4 ha4 p3
      clear ha4 hs4
      by_cases p4 : a4 % 2 = 0
      ·
        have ha5 : a5 = a4 / 2 := by simpa [step, p4] using hs5
        have he4 : a4 = 2 * a5 := even_unstep a4 a5 ha5 p4
        clear ha5 hs5
        by_cases p5 : a5 % 2 = 0
        ·
          have ha6 : a6 = a5 / 2 := by simpa [step, p5] using hs6
          have he5 : a5 = 2 * a6 := even_unstep a5 a6 ha6 p5
          clear ha6 hs6
          by_cases p6 : a6 % 2 = 0
          ·
            have ha7 : a7 = a6 / 2 := by simpa [step, p6] using hs7
            have he6 : a6 = 2 * a7 := even_unstep a6 a7 ha7 p6
            clear ha7 hs7
            by_cases p7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
              have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
              clear ha8 hs8
              by_cases p8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
                have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
                clear ha9 hs9
                by_cases p9 : a9 % 2 = 0
                ·
                  have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                  have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                  clear ha10 hs10
                  exact leaf_123 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 ha3 he3 he4 he5 he6 he7 he8 he9
                ·
                  have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                  clear hs10
                  have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                  exact leaf_124 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 ha3 he3 he4 he5 he6 he7 he8 ha10
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
                clear hs9
                have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_125 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 ha3 he3 he4 he5 he6 he7 ha9 he9
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, p7] using hs8
              clear hs8
              have p8 : a8 % 2 = 0 := by rw [ha8]; exact odd_step_even a7 p7
              have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
              have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
              clear ha9 hs9
              by_cases p9 : a9 % 2 = 0
              ·
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_126 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 ha3 he3 he4 he5 he6 ha8 he8 he9
              ·
                have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                clear hs10
                have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                exact leaf_127 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 ha3 he3 he4 he5 he6 ha8 he8 ha10
          ·
            have ha7 : a7 = 3 * a6 + 1 := by simpa [step, p6] using hs7
            clear hs7
            have p7 : a7 % 2 = 0 := by rw [ha7]; exact odd_step_even a6 p6
            have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
            have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
            clear ha8 hs8
            by_cases p8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
              have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
              clear ha9 hs9
              by_cases p9 : a9 % 2 = 0
              ·
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_128 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 ha3 he3 he4 he5 ha7 he7 he8 he9
              ·
                have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                clear hs10
                have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                exact leaf_129 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 ha3 he3 he4 he5 ha7 he7 he8 ha10
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
              clear hs9
              have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
              have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
              have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
              clear ha10 hs10
              exact leaf_130 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 ha3 he3 he4 he5 ha7 he7 ha9 he9
        ·
          have ha6 : a6 = 3 * a5 + 1 := by simpa [step, p5] using hs6
          clear hs6
          have p6 : a6 % 2 = 0 := by rw [ha6]; exact odd_step_even a5 p5
          have ha7 : a7 = a6 / 2 := by simpa [step, p6] using hs7
          have he6 : a6 = 2 * a7 := even_unstep a6 a7 ha7 p6
          clear ha7 hs7
          by_cases p7 : a7 % 2 = 0
          ·
            have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
            have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
            clear ha8 hs8
            by_cases p8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
              have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
              clear ha9 hs9
              by_cases p9 : a9 % 2 = 0
              ·
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_131 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 ha3 he3 he4 ha6 he6 he7 he8 he9
              ·
                have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                clear hs10
                have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                exact leaf_132 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 ha3 he3 he4 ha6 he6 he7 he8 ha10
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
              clear hs9
              have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
              have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
              have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
              clear ha10 hs10
              exact leaf_133 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 ha3 he3 he4 ha6 he6 he7 ha9 he9
          ·
            have ha8 : a8 = 3 * a7 + 1 := by simpa [step, p7] using hs8
            clear hs8
            have p8 : a8 % 2 = 0 := by rw [ha8]; exact odd_step_even a7 p7
            have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
            have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
            clear ha9 hs9
            by_cases p9 : a9 % 2 = 0
            ·
              have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
              have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
              clear ha10 hs10
              exact leaf_134 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 ha3 he3 he4 ha6 he6 ha8 he8 he9
            ·
              have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
              clear hs10
              have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
              exact leaf_135 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 ha3 he3 he4 ha6 he6 ha8 he8 ha10
      ·
        have ha5 : a5 = 3 * a4 + 1 := by simpa [step, p4] using hs5
        clear hs5
        have p5 : a5 % 2 = 0 := by rw [ha5]; exact odd_step_even a4 p4
        have ha6 : a6 = a5 / 2 := by simpa [step, p5] using hs6
        have he5 : a5 = 2 * a6 := even_unstep a5 a6 ha6 p5
        clear ha6 hs6
        by_cases p6 : a6 % 2 = 0
        ·
          have ha7 : a7 = a6 / 2 := by simpa [step, p6] using hs7
          have he6 : a6 = 2 * a7 := even_unstep a6 a7 ha7 p6
          clear ha7 hs7
          by_cases p7 : a7 % 2 = 0
          ·
            have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
            have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
            clear ha8 hs8
            by_cases p8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
              have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
              clear ha9 hs9
              by_cases p9 : a9 % 2 = 0
              ·
                have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
                have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
                clear ha10 hs10
                exact leaf_136 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 ha3 he3 ha5 he5 he6 he7 he8 he9
              ·
                have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
                clear hs10
                have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
                exact leaf_137 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 ha3 he3 ha5 he5 he6 he7 he8 ha10
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
              clear hs9
              have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
              have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
              have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
              clear ha10 hs10
              exact leaf_138 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 ha3 he3 ha5 he5 he6 he7 ha9 he9
          ·
            have ha8 : a8 = 3 * a7 + 1 := by simpa [step, p7] using hs8
            clear hs8
            have p8 : a8 % 2 = 0 := by rw [ha8]; exact odd_step_even a7 p7
            have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
            have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
            clear ha9 hs9
            by_cases p9 : a9 % 2 = 0
            ·
              have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
              have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
              clear ha10 hs10
              exact leaf_139 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 ha3 he3 ha5 he5 he6 ha8 he8 he9
            ·
              have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
              clear hs10
              have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
              exact leaf_140 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 ha3 he3 ha5 he5 he6 ha8 he8 ha10
        ·
          have ha7 : a7 = 3 * a6 + 1 := by simpa [step, p6] using hs7
          clear hs7
          have p7 : a7 % 2 = 0 := by rw [ha7]; exact odd_step_even a6 p6
          have ha8 : a8 = a7 / 2 := by simpa [step, p7] using hs8
          have he7 : a7 = 2 * a8 := even_unstep a7 a8 ha8 p7
          clear ha8 hs8
          by_cases p8 : a8 % 2 = 0
          ·
            have ha9 : a9 = a8 / 2 := by simpa [step, p8] using hs9
            have he8 : a8 = 2 * a9 := even_unstep a8 a9 ha9 p8
            clear ha9 hs9
            by_cases p9 : a9 % 2 = 0
            ·
              have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
              have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
              clear ha10 hs10
              exact leaf_141 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 ha3 he3 ha5 he5 ha7 he7 he8 he9
            ·
              have ha10 : a10 = 3 * a9 + 1 := by simpa [step, p9] using hs10
              clear hs10
              have p10 : a10 % 2 = 0 := by rw [ha10]; exact odd_step_even a9 p9
              exact leaf_142 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 ha3 he3 ha5 he5 ha7 he7 he8 ha10
          ·
            have ha9 : a9 = 3 * a8 + 1 := by simpa [step, p8] using hs9
            clear hs9
            have p9 : a9 % 2 = 0 := by rw [ha9]; exact odd_step_even a8 p8
            have ha10 : a10 = a9 / 2 := by simpa [step, p9] using hs10
            have he9 : a9 = 2 * a10 := even_unstep a9 a10 ha10 p9
            clear ha10 hs10
            exact leaf_143 n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hn ha0 hfix ha1 he1 ha3 he3 ha5 he5 ha7 he7 ha9 he9

end Collatz
