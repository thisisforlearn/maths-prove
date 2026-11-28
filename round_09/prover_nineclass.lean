/-
  prover_nineclass.lean — round 9: classification of positive 9-step returns.
  Self-contained (import Std); step/orbit verbatim from Collatz/Definitions.lean.
  Author: Vaibhav. Supporting lemma only; the conjecture is NOT asserted.
-/
import Std

notation "ℕ" => Nat

namespace Collatz

def step (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def orbit (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => Collatz.step (Collatz.orbit n k)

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
  have hs1 : a1 = step a0 := rfl
  have hs2 : a2 = step a1 := rfl
  have hs3 : a3 = step a2 := rfl
  have hs4 : a4 = step a3 := rfl
  have hs5 : a5 = step a4 := rfl
  have hs6 : a6 = step a5 := rfl
  have hs7 : a7 = step a6 := rfl
  have hs8 : a8 = step a7 := rfl
  have hs9 : a9 = step a8 := rfl
  have hfix : a9 = n := by simpa [orbit, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] using h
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
  by_cases h0 : a0 % 2 = 0
  ·
    have ha1 : a1 = a0 / 2 := by simpa [step, h0] using hs1
    by_cases h1 : a1 % 2 = 0
    ·
      have ha2 : a2 = a1 / 2 := by simpa [step, h1] using hs2
      by_cases h2 : a2 % 2 = 0
      ·
        have ha3 : a3 = a2 / 2 := by simpa [step, h2] using hs3
        by_cases h3 : a3 % 2 = 0
        ·
          have ha4 : a4 = a3 / 2 := by simpa [step, h3] using hs4
          by_cases h4 : a4 % 2 = 0
          ·
            have ha5 : a5 = a4 / 2 := by simpa [step, h4] using hs5
            by_cases h5 : a5 % 2 = 0
            ·
              have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
              by_cases h6 : a6 % 2 = 0
              ·
                have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
                by_cases h7 : a7 % 2 = 0
                ·
                  have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
                  by_cases h8 : a8 % 2 = 0
                  ·
                    have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                    omega
                  ·
                    have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
                    have h9 : a9 % 2 = 0 := by omega
                    omega
                ·
                  have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
                  have h8 : a8 % 2 = 0 := by omega
                  have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                  omega
              ·
                have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
                have h7 : a7 % 2 = 0 := by omega
                have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
                by_cases h8 : a8 % 2 = 0
                ·
                  have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                  omega
                ·
                  have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
                  have h9 : a9 % 2 = 0 := by omega
                  omega
            ·
              have ha6 : a6 = 3 * a5 + 1 := by simpa [step, h5] using hs6
              have h6 : a6 % 2 = 0 := by omega
              have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
              by_cases h7 : a7 % 2 = 0
              ·
                have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
                by_cases h8 : a8 % 2 = 0
                ·
                  have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                  omega
                ·
                  have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
                  have h9 : a9 % 2 = 0 := by omega
                  omega
              ·
                have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
                have h8 : a8 % 2 = 0 := by omega
                have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                omega
          ·
            have ha5 : a5 = 3 * a4 + 1 := by simpa [step, h4] using hs5
            have h5 : a5 % 2 = 0 := by omega
            have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
            by_cases h6 : a6 % 2 = 0
            ·
              have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
              by_cases h7 : a7 % 2 = 0
              ·
                have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
                by_cases h8 : a8 % 2 = 0
                ·
                  have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                  omega
                ·
                  have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
                  have h9 : a9 % 2 = 0 := by omega
                  omega
              ·
                have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
                have h8 : a8 % 2 = 0 := by omega
                have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                omega
            ·
              have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
              have h7 : a7 % 2 = 0 := by omega
              have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                omega
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
                have h9 : a9 % 2 = 0 := by omega
                omega
        ·
          have ha4 : a4 = 3 * a3 + 1 := by simpa [step, h3] using hs4
          have h4 : a4 % 2 = 0 := by omega
          have ha5 : a5 = a4 / 2 := by simpa [step, h4] using hs5
          by_cases h5 : a5 % 2 = 0
          ·
            have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
            by_cases h6 : a6 % 2 = 0
            ·
              have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
              by_cases h7 : a7 % 2 = 0
              ·
                have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
                by_cases h8 : a8 % 2 = 0
                ·
                  have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                  omega
                ·
                  have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
                  have h9 : a9 % 2 = 0 := by omega
                  omega
              ·
                have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
                have h8 : a8 % 2 = 0 := by omega
                have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                omega
            ·
              have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
              have h7 : a7 % 2 = 0 := by omega
              have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                omega
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
                have h9 : a9 % 2 = 0 := by omega
                omega
          ·
            have ha6 : a6 = 3 * a5 + 1 := by simpa [step, h5] using hs6
            have h6 : a6 % 2 = 0 := by omega
            have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                omega
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
                have h9 : a9 % 2 = 0 := by omega
                omega
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
              have h8 : a8 % 2 = 0 := by omega
              have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
              omega
      ·
        have ha3 : a3 = 3 * a2 + 1 := by simpa [step, h2] using hs3
        have h3 : a3 % 2 = 0 := by omega
        have ha4 : a4 = a3 / 2 := by simpa [step, h3] using hs4
        by_cases h4 : a4 % 2 = 0
        ·
          have ha5 : a5 = a4 / 2 := by simpa [step, h4] using hs5
          by_cases h5 : a5 % 2 = 0
          ·
            have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
            by_cases h6 : a6 % 2 = 0
            ·
              have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
              by_cases h7 : a7 % 2 = 0
              ·
                have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
                by_cases h8 : a8 % 2 = 0
                ·
                  have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                  omega
                ·
                  have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
                  have h9 : a9 % 2 = 0 := by omega
                  omega
              ·
                have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
                have h8 : a8 % 2 = 0 := by omega
                have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                omega
            ·
              have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
              have h7 : a7 % 2 = 0 := by omega
              have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                omega
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
                have h9 : a9 % 2 = 0 := by omega
                omega
          ·
            have ha6 : a6 = 3 * a5 + 1 := by simpa [step, h5] using hs6
            have h6 : a6 % 2 = 0 := by omega
            have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                omega
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
                have h9 : a9 % 2 = 0 := by omega
                omega
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
              have h8 : a8 % 2 = 0 := by omega
              have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
              omega
        ·
          have ha5 : a5 = 3 * a4 + 1 := by simpa [step, h4] using hs5
          have h5 : a5 % 2 = 0 := by omega
          have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
          by_cases h6 : a6 % 2 = 0
          ·
            have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                omega
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
                have h9 : a9 % 2 = 0 := by omega
                omega
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
              have h8 : a8 % 2 = 0 := by omega
              have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
              omega
          ·
            have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
            have h7 : a7 % 2 = 0 := by omega
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            by_cases h8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
              omega
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
              have h9 : a9 % 2 = 0 := by omega
              omega
    ·
      have ha2 : a2 = 3 * a1 + 1 := by simpa [step, h1] using hs2
      have h2 : a2 % 2 = 0 := by omega
      have ha3 : a3 = a2 / 2 := by simpa [step, h2] using hs3
      by_cases h3 : a3 % 2 = 0
      ·
        have ha4 : a4 = a3 / 2 := by simpa [step, h3] using hs4
        by_cases h4 : a4 % 2 = 0
        ·
          have ha5 : a5 = a4 / 2 := by simpa [step, h4] using hs5
          by_cases h5 : a5 % 2 = 0
          ·
            have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
            by_cases h6 : a6 % 2 = 0
            ·
              have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
              by_cases h7 : a7 % 2 = 0
              ·
                have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
                by_cases h8 : a8 % 2 = 0
                ·
                  have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                  omega
                ·
                  have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
                  have h9 : a9 % 2 = 0 := by omega
                  omega
              ·
                have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
                have h8 : a8 % 2 = 0 := by omega
                have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                omega
            ·
              have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
              have h7 : a7 % 2 = 0 := by omega
              have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                omega
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
                have h9 : a9 % 2 = 0 := by omega
                omega
          ·
            have ha6 : a6 = 3 * a5 + 1 := by simpa [step, h5] using hs6
            have h6 : a6 % 2 = 0 := by omega
            have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                omega
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
                have h9 : a9 % 2 = 0 := by omega
                omega
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
              have h8 : a8 % 2 = 0 := by omega
              have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
              omega
        ·
          have ha5 : a5 = 3 * a4 + 1 := by simpa [step, h4] using hs5
          have h5 : a5 % 2 = 0 := by omega
          have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
          by_cases h6 : a6 % 2 = 0
          ·
            have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                omega
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
                have h9 : a9 % 2 = 0 := by omega
                omega
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
              have h8 : a8 % 2 = 0 := by omega
              have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
              omega
          ·
            have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
            have h7 : a7 % 2 = 0 := by omega
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            by_cases h8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
              omega
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
              have h9 : a9 % 2 = 0 := by omega
              omega
      ·
        have ha4 : a4 = 3 * a3 + 1 := by simpa [step, h3] using hs4
        have h4 : a4 % 2 = 0 := by omega
        have ha5 : a5 = a4 / 2 := by simpa [step, h4] using hs5
        by_cases h5 : a5 % 2 = 0
        ·
          have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
          by_cases h6 : a6 % 2 = 0
          ·
            have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                omega
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
                have h9 : a9 % 2 = 0 := by omega
                omega
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
              have h8 : a8 % 2 = 0 := by omega
              have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
              omega
          ·
            have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
            have h7 : a7 % 2 = 0 := by omega
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            by_cases h8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
              omega
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
              have h9 : a9 % 2 = 0 := by omega
              omega
        ·
          have ha6 : a6 = 3 * a5 + 1 := by simpa [step, h5] using hs6
          have h6 : a6 % 2 = 0 := by omega
          have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
          by_cases h7 : a7 % 2 = 0
          ·
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            by_cases h8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
              omega
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
              have h9 : a9 % 2 = 0 := by omega
              omega
          ·
            have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
            have h8 : a8 % 2 = 0 := by omega
            have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
            omega
  ·
    have ha1 : a1 = 3 * a0 + 1 := by simpa [step, h0] using hs1
    have h1 : a1 % 2 = 0 := by omega
    have ha2 : a2 = a1 / 2 := by simpa [step, h1] using hs2
    by_cases h2 : a2 % 2 = 0
    ·
      have ha3 : a3 = a2 / 2 := by simpa [step, h2] using hs3
      by_cases h3 : a3 % 2 = 0
      ·
        have ha4 : a4 = a3 / 2 := by simpa [step, h3] using hs4
        by_cases h4 : a4 % 2 = 0
        ·
          have ha5 : a5 = a4 / 2 := by simpa [step, h4] using hs5
          by_cases h5 : a5 % 2 = 0
          ·
            have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
            by_cases h6 : a6 % 2 = 0
            ·
              have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
              by_cases h7 : a7 % 2 = 0
              ·
                have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
                by_cases h8 : a8 % 2 = 0
                ·
                  have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                  omega
                ·
                  have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
                  have h9 : a9 % 2 = 0 := by omega
                  omega
              ·
                have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
                have h8 : a8 % 2 = 0 := by omega
                have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                omega
            ·
              have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
              have h7 : a7 % 2 = 0 := by omega
              have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                omega
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
                have h9 : a9 % 2 = 0 := by omega
                omega
          ·
            have ha6 : a6 = 3 * a5 + 1 := by simpa [step, h5] using hs6
            have h6 : a6 % 2 = 0 := by omega
            have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                omega
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
                have h9 : a9 % 2 = 0 := by omega
                omega
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
              have h8 : a8 % 2 = 0 := by omega
              have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
              omega
        ·
          have ha5 : a5 = 3 * a4 + 1 := by simpa [step, h4] using hs5
          have h5 : a5 % 2 = 0 := by omega
          have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
          by_cases h6 : a6 % 2 = 0
          ·
            have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                omega
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
                have h9 : a9 % 2 = 0 := by omega
                omega
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
              have h8 : a8 % 2 = 0 := by omega
              have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
              omega
          ·
            have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
            have h7 : a7 % 2 = 0 := by omega
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            by_cases h8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
              omega
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
              have h9 : a9 % 2 = 0 := by omega
              omega
      ·
        have ha4 : a4 = 3 * a3 + 1 := by simpa [step, h3] using hs4
        have h4 : a4 % 2 = 0 := by omega
        have ha5 : a5 = a4 / 2 := by simpa [step, h4] using hs5
        by_cases h5 : a5 % 2 = 0
        ·
          have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
          by_cases h6 : a6 % 2 = 0
          ·
            have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                omega
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
                have h9 : a9 % 2 = 0 := by omega
                omega
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
              have h8 : a8 % 2 = 0 := by omega
              have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
              omega
          ·
            have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
            have h7 : a7 % 2 = 0 := by omega
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            by_cases h8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
              omega
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
              have h9 : a9 % 2 = 0 := by omega
              omega
        ·
          have ha6 : a6 = 3 * a5 + 1 := by simpa [step, h5] using hs6
          have h6 : a6 % 2 = 0 := by omega
          have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
          by_cases h7 : a7 % 2 = 0
          ·
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            by_cases h8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
              omega
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
              have h9 : a9 % 2 = 0 := by omega
              omega
          ·
            have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
            have h8 : a8 % 2 = 0 := by omega
            have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
            omega
    ·
      have ha3 : a3 = 3 * a2 + 1 := by simpa [step, h2] using hs3
      have h3 : a3 % 2 = 0 := by omega
      have ha4 : a4 = a3 / 2 := by simpa [step, h3] using hs4
      by_cases h4 : a4 % 2 = 0
      ·
        have ha5 : a5 = a4 / 2 := by simpa [step, h4] using hs5
        by_cases h5 : a5 % 2 = 0
        ·
          have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
          by_cases h6 : a6 % 2 = 0
          ·
            have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
              by_cases h8 : a8 % 2 = 0
              ·
                have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
                omega
              ·
                have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
                have h9 : a9 % 2 = 0 := by omega
                omega
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
              have h8 : a8 % 2 = 0 := by omega
              have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
              omega
          ·
            have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
            have h7 : a7 % 2 = 0 := by omega
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            by_cases h8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
              omega
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
              have h9 : a9 % 2 = 0 := by omega
              omega
        ·
          have ha6 : a6 = 3 * a5 + 1 := by simpa [step, h5] using hs6
          have h6 : a6 % 2 = 0 := by omega
          have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
          by_cases h7 : a7 % 2 = 0
          ·
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            by_cases h8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
              omega
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
              have h9 : a9 % 2 = 0 := by omega
              omega
          ·
            have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
            have h8 : a8 % 2 = 0 := by omega
            have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
            omega
      ·
        have ha5 : a5 = 3 * a4 + 1 := by simpa [step, h4] using hs5
        have h5 : a5 % 2 = 0 := by omega
        have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
        by_cases h6 : a6 % 2 = 0
        ·
          have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
          by_cases h7 : a7 % 2 = 0
          ·
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            by_cases h8 : a8 % 2 = 0
            ·
              have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
              omega
            ·
              have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
              have h9 : a9 % 2 = 0 := by omega
              omega
          ·
            have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
            have h8 : a8 % 2 = 0 := by omega
            have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
            omega
        ·
          have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
          have h7 : a7 % 2 = 0 := by omega
          have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
          by_cases h8 : a8 % 2 = 0
          ·
            have ha9 : a9 = a8 / 2 := by simpa [step, h8] using hs9
            omega
          ·
            have ha9 : a9 = 3 * a8 + 1 := by simpa [step, h8] using hs9
            have h9 : a9 % 2 = 0 := by omega
            omega

end Collatz
