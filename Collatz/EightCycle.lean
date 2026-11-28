/-
  EightCycle.lean - no positive 8-cycle. Round-8 result, re-checked.
  Author: Vaibhav (https://github.com/thisisforlearn). Supporting lemma only.
-/
import Collatz.Definitions

namespace Collatz

theorem eight_odd_step_even (m : Nat) (hm : ¬ m % 2 = 0) : (3 * m + 1) % 2 = 0 := by
  omega

theorem eight_div2_eq (m k : Nat) (hm : m % 2 = 0) (hk : k = m / 2) : m = 2 * k := by
  have hmul : m / 2 * 2 = m := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)
  rw [← hmul, ← hk]
  exact Nat.mul_comm k 2

theorem no_eight_cycle_even (n : Nat) (hn : 0 < n) (h0 : n % 2 = 0) : orbit n 8 = n → False := by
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
  have ha0 : a0 = n := rfl
  have h0a : a0 % 2 = 0 := by simpa [ha0] using h0
  have hs1 : a1 = step a0 := rfl
  have hs2 : a2 = step a1 := rfl
  have hs3 : a3 = step a2 := rfl
  have hs4 : a4 = step a3 := rfl
  have hs5 : a5 = step a4 := rfl
  have hs6 : a6 = step a5 := rfl
  have hs7 : a7 = step a6 := rfl
  have hs8 : a8 = step a7 := rfl
  have hfix : a8 = n := by simpa [orbit, a0, a1, a2, a3, a4, a5, a6, a7, a8] using h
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
  have ha1 : a1 = a0 / 2 := by simpa [step, h0a] using hs1
  have he0 : a0 = 2 * a1 := eight_div2_eq a0 a1 h0a ha1
  by_cases h1 : a1 % 2 = 0
  ·
    have ha2 : a2 = a1 / 2 := by simpa [step, h1] using hs2
    have he1 : a1 = 2 * a2 := eight_div2_eq a1 a2 h1 ha2
    by_cases h2 : a2 % 2 = 0
    ·
      have ha3 : a3 = a2 / 2 := by simpa [step, h2] using hs3
      have he2 : a2 = 2 * a3 := eight_div2_eq a2 a3 h2 ha3
      by_cases h3 : a3 % 2 = 0
      ·
        have ha4 : a4 = a3 / 2 := by simpa [step, h3] using hs4
        have he3 : a3 = 2 * a4 := eight_div2_eq a3 a4 h3 ha4
        by_cases h4 : a4 % 2 = 0
        ·
          have ha5 : a5 = a4 / 2 := by simpa [step, h4] using hs5
          have he4 : a4 = 2 * a5 := eight_div2_eq a4 a5 h4 ha5
          by_cases h5 : a5 % 2 = 0
          ·
            have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
            have he5 : a5 = 2 * a6 := eight_div2_eq a5 a6 h5 ha6
            by_cases h6 : a6 % 2 = 0
            ·
              have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
              have he6 : a6 = 2 * a7 := eight_div2_eq a6 a7 h6 ha7
              by_cases h7 : a7 % 2 = 0
              ·
                have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
                have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
                clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 h0 h1 h2 h3 h4 h5 h6 h7
                omega
              ·
                have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
                clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha2 ha3 ha4 ha5 ha6 ha7 h0 h1 h2 h3 h4 h5 h6
                omega
            ·
              have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
              have h7 : a7 % 2 = 0 := by rw [ha7]; exact eight_odd_step_even a6 h6
              have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
              have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
              clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha2 ha3 ha4 ha5 ha6 ha8 h0 h1 h2 h3 h4 h5 h7
              omega
          ·
            have ha6 : a6 = 3 * a5 + 1 := by simpa [step, h5] using hs6
            have h6 : a6 % 2 = 0 := by rw [ha6]; exact eight_odd_step_even a5 h5
            have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
            have he6 : a6 = 2 * a7 := eight_div2_eq a6 a7 h6 ha7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
              have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
              clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha2 ha3 ha4 ha5 ha7 ha8 h0 h1 h2 h3 h4 h6 h7
              omega
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
              clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha2 ha3 ha4 ha5 ha7 h0 h1 h2 h3 h4 h6
              omega
        ·
          have ha5 : a5 = 3 * a4 + 1 := by simpa [step, h4] using hs5
          have h5 : a5 % 2 = 0 := by rw [ha5]; exact eight_odd_step_even a4 h4
          have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
          have he5 : a5 = 2 * a6 := eight_div2_eq a5 a6 h5 ha6
          by_cases h6 : a6 % 2 = 0
          ·
            have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
            have he6 : a6 = 2 * a7 := eight_div2_eq a6 a7 h6 ha7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
              have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
              clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha2 ha3 ha4 ha6 ha7 ha8 h0 h1 h2 h3 h5 h6 h7
              omega
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
              clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha2 ha3 ha4 ha6 ha7 h0 h1 h2 h3 h5 h6
              omega
          ·
            have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
            have h7 : a7 % 2 = 0 := by rw [ha7]; exact eight_odd_step_even a6 h6
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha2 ha3 ha4 ha6 ha8 h0 h1 h2 h3 h5 h7
            omega
      ·
        have ha4 : a4 = 3 * a3 + 1 := by simpa [step, h3] using hs4
        have h4 : a4 % 2 = 0 := by rw [ha4]; exact eight_odd_step_even a3 h3
        have ha5 : a5 = a4 / 2 := by simpa [step, h4] using hs5
        have he4 : a4 = 2 * a5 := eight_div2_eq a4 a5 h4 ha5
        by_cases h5 : a5 % 2 = 0
        ·
          have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
          have he5 : a5 = 2 * a6 := eight_div2_eq a5 a6 h5 ha6
          by_cases h6 : a6 % 2 = 0
          ·
            have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
            have he6 : a6 = 2 * a7 := eight_div2_eq a6 a7 h6 ha7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
              have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
              clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha2 ha3 ha5 ha6 ha7 ha8 h0 h1 h2 h4 h5 h6 h7
              omega
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
              clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha2 ha3 ha5 ha6 ha7 h0 h1 h2 h4 h5 h6
              omega
          ·
            have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
            have h7 : a7 % 2 = 0 := by rw [ha7]; exact eight_odd_step_even a6 h6
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha2 ha3 ha5 ha6 ha8 h0 h1 h2 h4 h5 h7
            omega
        ·
          have ha6 : a6 = 3 * a5 + 1 := by simpa [step, h5] using hs6
          have h6 : a6 % 2 = 0 := by rw [ha6]; exact eight_odd_step_even a5 h5
          have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
          have he6 : a6 = 2 * a7 := eight_div2_eq a6 a7 h6 ha7
          by_cases h7 : a7 % 2 = 0
          ·
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha2 ha3 ha5 ha7 ha8 h0 h1 h2 h4 h6 h7
            omega
          ·
            have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha2 ha3 ha5 ha7 h0 h1 h2 h4 h6
            omega
    ·
      have ha3 : a3 = 3 * a2 + 1 := by simpa [step, h2] using hs3
      have h3 : a3 % 2 = 0 := by rw [ha3]; exact eight_odd_step_even a2 h2
      have ha4 : a4 = a3 / 2 := by simpa [step, h3] using hs4
      have he3 : a3 = 2 * a4 := eight_div2_eq a3 a4 h3 ha4
      by_cases h4 : a4 % 2 = 0
      ·
        have ha5 : a5 = a4 / 2 := by simpa [step, h4] using hs5
        have he4 : a4 = 2 * a5 := eight_div2_eq a4 a5 h4 ha5
        by_cases h5 : a5 % 2 = 0
        ·
          have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
          have he5 : a5 = 2 * a6 := eight_div2_eq a5 a6 h5 ha6
          by_cases h6 : a6 % 2 = 0
          ·
            have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
            have he6 : a6 = 2 * a7 := eight_div2_eq a6 a7 h6 ha7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
              have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
              clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha2 ha4 ha5 ha6 ha7 ha8 h0 h1 h3 h4 h5 h6 h7
              omega
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
              clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha2 ha4 ha5 ha6 ha7 h0 h1 h3 h4 h5 h6
              omega
          ·
            have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
            have h7 : a7 % 2 = 0 := by rw [ha7]; exact eight_odd_step_even a6 h6
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha2 ha4 ha5 ha6 ha8 h0 h1 h3 h4 h5 h7
            omega
        ·
          have ha6 : a6 = 3 * a5 + 1 := by simpa [step, h5] using hs6
          have h6 : a6 % 2 = 0 := by rw [ha6]; exact eight_odd_step_even a5 h5
          have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
          have he6 : a6 = 2 * a7 := eight_div2_eq a6 a7 h6 ha7
          by_cases h7 : a7 % 2 = 0
          ·
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha2 ha4 ha5 ha7 ha8 h0 h1 h3 h4 h6 h7
            omega
          ·
            have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha2 ha4 ha5 ha7 h0 h1 h3 h4 h6
            omega
      ·
        have ha5 : a5 = 3 * a4 + 1 := by simpa [step, h4] using hs5
        have h5 : a5 % 2 = 0 := by rw [ha5]; exact eight_odd_step_even a4 h4
        have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
        have he5 : a5 = 2 * a6 := eight_div2_eq a5 a6 h5 ha6
        by_cases h6 : a6 % 2 = 0
        ·
          have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
          have he6 : a6 = 2 * a7 := eight_div2_eq a6 a7 h6 ha7
          by_cases h7 : a7 % 2 = 0
          ·
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha2 ha4 ha6 ha7 ha8 h0 h1 h3 h5 h6 h7
            omega
          ·
            have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha2 ha4 ha6 ha7 h0 h1 h3 h5 h6
            omega
        ·
          have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
          have h7 : a7 % 2 = 0 := by rw [ha7]; exact eight_odd_step_even a6 h6
          have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
          have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
          clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha2 ha4 ha6 ha8 h0 h1 h3 h5 h7
          omega
  ·
    have ha2 : a2 = 3 * a1 + 1 := by simpa [step, h1] using hs2
    have h2 : a2 % 2 = 0 := by rw [ha2]; exact eight_odd_step_even a1 h1
    have ha3 : a3 = a2 / 2 := by simpa [step, h2] using hs3
    have he2 : a2 = 2 * a3 := eight_div2_eq a2 a3 h2 ha3
    by_cases h3 : a3 % 2 = 0
    ·
      have ha4 : a4 = a3 / 2 := by simpa [step, h3] using hs4
      have he3 : a3 = 2 * a4 := eight_div2_eq a3 a4 h3 ha4
      by_cases h4 : a4 % 2 = 0
      ·
        have ha5 : a5 = a4 / 2 := by simpa [step, h4] using hs5
        have he4 : a4 = 2 * a5 := eight_div2_eq a4 a5 h4 ha5
        by_cases h5 : a5 % 2 = 0
        ·
          have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
          have he5 : a5 = 2 * a6 := eight_div2_eq a5 a6 h5 ha6
          by_cases h6 : a6 % 2 = 0
          ·
            have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
            have he6 : a6 = 2 * a7 := eight_div2_eq a6 a7 h6 ha7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
              have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
              clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha3 ha4 ha5 ha6 ha7 ha8 h0 h2 h3 h4 h5 h6 h7
              omega
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
              clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha3 ha4 ha5 ha6 ha7 h0 h2 h3 h4 h5 h6
              omega
          ·
            have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
            have h7 : a7 % 2 = 0 := by rw [ha7]; exact eight_odd_step_even a6 h6
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha3 ha4 ha5 ha6 ha8 h0 h2 h3 h4 h5 h7
            omega
        ·
          have ha6 : a6 = 3 * a5 + 1 := by simpa [step, h5] using hs6
          have h6 : a6 % 2 = 0 := by rw [ha6]; exact eight_odd_step_even a5 h5
          have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
          have he6 : a6 = 2 * a7 := eight_div2_eq a6 a7 h6 ha7
          by_cases h7 : a7 % 2 = 0
          ·
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha3 ha4 ha5 ha7 ha8 h0 h2 h3 h4 h6 h7
            omega
          ·
            have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha3 ha4 ha5 ha7 h0 h2 h3 h4 h6
            omega
      ·
        have ha5 : a5 = 3 * a4 + 1 := by simpa [step, h4] using hs5
        have h5 : a5 % 2 = 0 := by rw [ha5]; exact eight_odd_step_even a4 h4
        have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
        have he5 : a5 = 2 * a6 := eight_div2_eq a5 a6 h5 ha6
        by_cases h6 : a6 % 2 = 0
        ·
          have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
          have he6 : a6 = 2 * a7 := eight_div2_eq a6 a7 h6 ha7
          by_cases h7 : a7 % 2 = 0
          ·
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha3 ha4 ha6 ha7 ha8 h0 h2 h3 h5 h6 h7
            omega
          ·
            have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha3 ha4 ha6 ha7 h0 h2 h3 h5 h6
            omega
        ·
          have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
          have h7 : a7 % 2 = 0 := by rw [ha7]; exact eight_odd_step_even a6 h6
          have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
          have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
          clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha3 ha4 ha6 ha8 h0 h2 h3 h5 h7
          omega
    ·
      have ha4 : a4 = 3 * a3 + 1 := by simpa [step, h3] using hs4
      have h4 : a4 % 2 = 0 := by rw [ha4]; exact eight_odd_step_even a3 h3
      have ha5 : a5 = a4 / 2 := by simpa [step, h4] using hs5
      have he4 : a4 = 2 * a5 := eight_div2_eq a4 a5 h4 ha5
      by_cases h5 : a5 % 2 = 0
      ·
        have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
        have he5 : a5 = 2 * a6 := eight_div2_eq a5 a6 h5 ha6
        by_cases h6 : a6 % 2 = 0
        ·
          have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
          have he6 : a6 = 2 * a7 := eight_div2_eq a6 a7 h6 ha7
          by_cases h7 : a7 % 2 = 0
          ·
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha3 ha5 ha6 ha7 ha8 h0 h2 h4 h5 h6 h7
            omega
          ·
            have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha3 ha5 ha6 ha7 h0 h2 h4 h5 h6
            omega
        ·
          have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
          have h7 : a7 % 2 = 0 := by rw [ha7]; exact eight_odd_step_even a6 h6
          have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
          have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
          clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha3 ha5 ha6 ha8 h0 h2 h4 h5 h7
          omega
      ·
        have ha6 : a6 = 3 * a5 + 1 := by simpa [step, h5] using hs6
        have h6 : a6 % 2 = 0 := by rw [ha6]; exact eight_odd_step_even a5 h5
        have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
        have he6 : a6 = 2 * a7 := eight_div2_eq a6 a7 h6 ha7
        by_cases h7 : a7 % 2 = 0
        ·
          have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
          have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
          clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha3 ha5 ha7 ha8 h0 h2 h4 h6 h7
          omega
        ·
          have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
          clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 h0a ha1 ha3 ha5 ha7 h0 h2 h4 h6
          omega

theorem no_eight_cycle_odd_even (n : Nat) (_hn : 0 < n) (h0 : ¬ n % 2 = 0) (h2 : (3 * n + 1) / 2 % 2 = 0) : orbit n 8 = n → False := by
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
  have ha0 : a0 = n := rfl
  have h0a : ¬ a0 % 2 = 0 := by simpa [ha0] using h0
  have hs1 : a1 = step a0 := rfl
  have hs2 : a2 = step a1 := rfl
  have hs3 : a3 = step a2 := rfl
  have hs4 : a4 = step a3 := rfl
  have hs5 : a5 = step a4 := rfl
  have hs6 : a6 = step a5 := rfl
  have hs7 : a7 = step a6 := rfl
  have hs8 : a8 = step a7 := rfl
  have hfix : a8 = n := by simpa [orbit, a0, a1, a2, a3, a4, a5, a6, a7, a8] using h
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
  have ha1 : a1 = 3 * a0 + 1 := by simpa [step, h0a] using hs1
  have h1 : a1 % 2 = 0 := by rw [ha1]; exact eight_odd_step_even a0 h0a
  have ha2 : a2 = a1 / 2 := by simpa [step, h1] using hs2
  have he1 : a1 = 2 * a2 := eight_div2_eq a1 a2 h1 ha2
  have h2a : a2 % 2 = 0 := by rw [ha2, ha1, ha0]; exact h2
  by_cases h2 : a2 % 2 = 0
  ·
    have ha3 : a3 = a2 / 2 := by simpa [step, h2] using hs3
    have he2 : a2 = 2 * a3 := eight_div2_eq a2 a3 h2 ha3
    by_cases h3 : a3 % 2 = 0
    ·
      have ha4 : a4 = a3 / 2 := by simpa [step, h3] using hs4
      have he3 : a3 = 2 * a4 := eight_div2_eq a3 a4 h3 ha4
      by_cases h4 : a4 % 2 = 0
      ·
        have ha5 : a5 = a4 / 2 := by simpa [step, h4] using hs5
        have he4 : a4 = 2 * a5 := eight_div2_eq a4 a5 h4 ha5
        by_cases h5 : a5 % 2 = 0
        ·
          have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
          have he5 : a5 = 2 * a6 := eight_div2_eq a5 a6 h5 ha6
          by_cases h6 : a6 % 2 = 0
          ·
            have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
            have he6 : a6 = 2 * a7 := eight_div2_eq a6 a7 h6 ha7
            by_cases h7 : a7 % 2 = 0
            ·
              have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
              have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
              clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha3 ha4 ha5 ha6 ha7 ha8 h0 h1 h2 h2a h3 h4 h5 h6 h7
              omega
            ·
              have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
              clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha3 ha4 ha5 ha6 ha7 h0 h1 h2 h2a h3 h4 h5 h6
              omega
          ·
            have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
            have h7 : a7 % 2 = 0 := by rw [ha7]; exact eight_odd_step_even a6 h6
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha3 ha4 ha5 ha6 ha8 h0 h1 h2 h2a h3 h4 h5 h7
            omega
        ·
          have ha6 : a6 = 3 * a5 + 1 := by simpa [step, h5] using hs6
          have h6 : a6 % 2 = 0 := by rw [ha6]; exact eight_odd_step_even a5 h5
          have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
          have he6 : a6 = 2 * a7 := eight_div2_eq a6 a7 h6 ha7
          by_cases h7 : a7 % 2 = 0
          ·
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha3 ha4 ha5 ha7 ha8 h0 h1 h2 h2a h3 h4 h6 h7
            omega
          ·
            have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha3 ha4 ha5 ha7 h0 h1 h2 h2a h3 h4 h6
            omega
      ·
        have ha5 : a5 = 3 * a4 + 1 := by simpa [step, h4] using hs5
        have h5 : a5 % 2 = 0 := by rw [ha5]; exact eight_odd_step_even a4 h4
        have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
        have he5 : a5 = 2 * a6 := eight_div2_eq a5 a6 h5 ha6
        by_cases h6 : a6 % 2 = 0
        ·
          have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
          have he6 : a6 = 2 * a7 := eight_div2_eq a6 a7 h6 ha7
          by_cases h7 : a7 % 2 = 0
          ·
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha3 ha4 ha6 ha7 ha8 h0 h1 h2 h2a h3 h5 h6 h7
            omega
          ·
            have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha3 ha4 ha6 ha7 h0 h1 h2 h2a h3 h5 h6
            omega
        ·
          have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
          have h7 : a7 % 2 = 0 := by rw [ha7]; exact eight_odd_step_even a6 h6
          have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
          have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
          clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha3 ha4 ha6 ha8 h0 h1 h2 h2a h3 h5 h7
          omega
    ·
      have ha4 : a4 = 3 * a3 + 1 := by simpa [step, h3] using hs4
      have h4 : a4 % 2 = 0 := by rw [ha4]; exact eight_odd_step_even a3 h3
      have ha5 : a5 = a4 / 2 := by simpa [step, h4] using hs5
      have he4 : a4 = 2 * a5 := eight_div2_eq a4 a5 h4 ha5
      by_cases h5 : a5 % 2 = 0
      ·
        have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
        have he5 : a5 = 2 * a6 := eight_div2_eq a5 a6 h5 ha6
        by_cases h6 : a6 % 2 = 0
        ·
          have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
          have he6 : a6 = 2 * a7 := eight_div2_eq a6 a7 h6 ha7
          by_cases h7 : a7 % 2 = 0
          ·
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha3 ha5 ha6 ha7 ha8 h0 h1 h2 h2a h4 h5 h6 h7
            omega
          ·
            have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha3 ha5 ha6 ha7 h0 h1 h2 h2a h4 h5 h6
            omega
        ·
          have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
          have h7 : a7 % 2 = 0 := by rw [ha7]; exact eight_odd_step_even a6 h6
          have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
          have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
          clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha3 ha5 ha6 ha8 h0 h1 h2 h2a h4 h5 h7
          omega
      ·
        have ha6 : a6 = 3 * a5 + 1 := by simpa [step, h5] using hs6
        have h6 : a6 % 2 = 0 := by rw [ha6]; exact eight_odd_step_even a5 h5
        have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
        have he6 : a6 = 2 * a7 := eight_div2_eq a6 a7 h6 ha7
        by_cases h7 : a7 % 2 = 0
        ·
          have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
          have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
          clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha3 ha5 ha7 ha8 h0 h1 h2 h2a h4 h6 h7
          omega
        ·
          have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
          clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha3 ha5 ha7 h0 h1 h2 h2a h4 h6
          omega
  ·
    have ha3 : a3 = 3 * a2 + 1 := by simpa [step, h2] using hs3
    have h3 : a3 % 2 = 0 := by rw [ha3]; exact eight_odd_step_even a2 h2
    have ha4 : a4 = a3 / 2 := by simpa [step, h3] using hs4
    have he3 : a3 = 2 * a4 := eight_div2_eq a3 a4 h3 ha4
    by_cases h4 : a4 % 2 = 0
    ·
      have ha5 : a5 = a4 / 2 := by simpa [step, h4] using hs5
      have he4 : a4 = 2 * a5 := eight_div2_eq a4 a5 h4 ha5
      by_cases h5 : a5 % 2 = 0
      ·
        have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
        have he5 : a5 = 2 * a6 := eight_div2_eq a5 a6 h5 ha6
        by_cases h6 : a6 % 2 = 0
        ·
          have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
          have he6 : a6 = 2 * a7 := eight_div2_eq a6 a7 h6 ha7
          by_cases h7 : a7 % 2 = 0
          ·
            have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
            have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha4 ha5 ha6 ha7 ha8 h0 h1 h2 h2a h3 h4 h5 h6 h7
            omega
          ·
            have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
            clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha4 ha5 ha6 ha7 h0 h1 h2 h2a h3 h4 h5 h6
            omega
        ·
          have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
          have h7 : a7 % 2 = 0 := by rw [ha7]; exact eight_odd_step_even a6 h6
          have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
          have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
          clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha4 ha5 ha6 ha8 h0 h1 h2 h2a h3 h4 h5 h7
          omega
      ·
        have ha6 : a6 = 3 * a5 + 1 := by simpa [step, h5] using hs6
        have h6 : a6 % 2 = 0 := by rw [ha6]; exact eight_odd_step_even a5 h5
        have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
        have he6 : a6 = 2 * a7 := eight_div2_eq a6 a7 h6 ha7
        by_cases h7 : a7 % 2 = 0
        ·
          have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
          have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
          clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha4 ha5 ha7 ha8 h0 h1 h2 h2a h3 h4 h6 h7
          omega
        ·
          have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
          clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha4 ha5 ha7 h0 h1 h2 h2a h3 h4 h6
          omega
    ·
      have ha5 : a5 = 3 * a4 + 1 := by simpa [step, h4] using hs5
      have h5 : a5 % 2 = 0 := by rw [ha5]; exact eight_odd_step_even a4 h4
      have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
      have he5 : a5 = 2 * a6 := eight_div2_eq a5 a6 h5 ha6
      by_cases h6 : a6 % 2 = 0
      ·
        have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
        have he6 : a6 = 2 * a7 := eight_div2_eq a6 a7 h6 ha7
        by_cases h7 : a7 % 2 = 0
        ·
          have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
          have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
          clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha4 ha6 ha7 ha8 h0 h1 h2 h2a h3 h5 h6 h7
          omega
        ·
          have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
          clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha4 ha6 ha7 h0 h1 h2 h2a h3 h5 h6
          omega
      ·
        have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
        have h7 : a7 % 2 = 0 := by rw [ha7]; exact eight_odd_step_even a6 h6
        have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
        have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
        clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha4 ha6 ha8 h0 h1 h2 h2a h3 h5 h7
        omega

theorem no_eight_cycle_odd_odd (n : Nat) (_hn : 0 < n) (h0 : ¬ n % 2 = 0) (h2 : ¬ (3 * n + 1) / 2 % 2 = 0) : orbit n 8 = n → False := by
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
  have ha0 : a0 = n := rfl
  have h0a : ¬ a0 % 2 = 0 := by simpa [ha0] using h0
  have hs1 : a1 = step a0 := rfl
  have hs2 : a2 = step a1 := rfl
  have hs3 : a3 = step a2 := rfl
  have hs4 : a4 = step a3 := rfl
  have hs5 : a5 = step a4 := rfl
  have hs6 : a6 = step a5 := rfl
  have hs7 : a7 = step a6 := rfl
  have hs8 : a8 = step a7 := rfl
  have hfix : a8 = n := by simpa [orbit, a0, a1, a2, a3, a4, a5, a6, a7, a8] using h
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
  have ha1 : a1 = 3 * a0 + 1 := by simpa [step, h0a] using hs1
  have h1 : a1 % 2 = 0 := by rw [ha1]; exact eight_odd_step_even a0 h0a
  have ha2 : a2 = a1 / 2 := by simpa [step, h1] using hs2
  have he1 : a1 = 2 * a2 := eight_div2_eq a1 a2 h1 ha2
  have h2a : ¬ a2 % 2 = 0 := by rw [ha2, ha1, ha0]; exact h2
  have ha3 : a3 = 3 * a2 + 1 := by simpa [step, h2a] using hs3
  have h3 : a3 % 2 = 0 := by rw [ha3]; exact eight_odd_step_even a2 h2a
  have ha4 : a4 = a3 / 2 := by simpa [step, h3] using hs4
  have he3 : a3 = 2 * a4 := eight_div2_eq a3 a4 h3 ha4
  by_cases h4 : a4 % 2 = 0
  ·
    have ha5 : a5 = a4 / 2 := by simpa [step, h4] using hs5
    have he4 : a4 = 2 * a5 := eight_div2_eq a4 a5 h4 ha5
    by_cases h5 : a5 % 2 = 0
    ·
      have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
      have he5 : a5 = 2 * a6 := eight_div2_eq a5 a6 h5 ha6
      by_cases h6 : a6 % 2 = 0
      ·
        have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
        have he6 : a6 = 2 * a7 := eight_div2_eq a6 a7 h6 ha7
        by_cases h7 : a7 % 2 = 0
        ·
          have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
          have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
          clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha4 ha5 ha6 ha7 ha8 h0 h1 h2 h2a h3 h4 h5 h6 h7
          omega
        ·
          have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
          clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha4 ha5 ha6 ha7 h0 h1 h2 h2a h3 h4 h5 h6
          omega
      ·
        have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
        have h7 : a7 % 2 = 0 := by rw [ha7]; exact eight_odd_step_even a6 h6
        have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
        have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
        clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha4 ha5 ha6 ha8 h0 h1 h2 h2a h3 h4 h5 h7
        omega
    ·
      have ha6 : a6 = 3 * a5 + 1 := by simpa [step, h5] using hs6
      have h6 : a6 % 2 = 0 := by rw [ha6]; exact eight_odd_step_even a5 h5
      have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
      have he6 : a6 = 2 * a7 := eight_div2_eq a6 a7 h6 ha7
      by_cases h7 : a7 % 2 = 0
      ·
        have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
        have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
        clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha4 ha5 ha7 ha8 h0 h1 h2 h2a h3 h4 h6 h7
        omega
      ·
        have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
        clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha4 ha5 ha7 h0 h1 h2 h2a h3 h4 h6
        omega
  ·
    have ha5 : a5 = 3 * a4 + 1 := by simpa [step, h4] using hs5
    have h5 : a5 % 2 = 0 := by rw [ha5]; exact eight_odd_step_even a4 h4
    have ha6 : a6 = a5 / 2 := by simpa [step, h5] using hs6
    have he5 : a5 = 2 * a6 := eight_div2_eq a5 a6 h5 ha6
    by_cases h6 : a6 % 2 = 0
    ·
      have ha7 : a7 = a6 / 2 := by simpa [step, h6] using hs7
      have he6 : a6 = 2 * a7 := eight_div2_eq a6 a7 h6 ha7
      by_cases h7 : a7 % 2 = 0
      ·
        have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
        have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
        clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha4 ha6 ha7 ha8 h0 h1 h2 h2a h3 h5 h6 h7
        omega
      ·
        have ha8 : a8 = 3 * a7 + 1 := by simpa [step, h7] using hs8
        clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha4 ha6 ha7 h0 h1 h2 h2a h3 h5 h6
        omega
    ·
      have ha7 : a7 = 3 * a6 + 1 := by simpa [step, h6] using hs7
      have h7 : a7 % 2 = 0 := by rw [ha7]; exact eight_odd_step_even a6 h6
      have ha8 : a8 = a7 / 2 := by simpa [step, h7] using hs8
      have he7 : a7 = 2 * a8 := eight_div2_eq a7 a8 h7 ha8
      clear hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 ha2 ha4 ha6 ha8 h0 h1 h2 h2a h3 h5 h7
      omega

theorem no_other_eight_cycle (n : Nat) (hn : 0 < n) : orbit n 8 = n → False := by
  intro h
  by_cases h0 : n % 2 = 0
  ·
    exact no_eight_cycle_even n hn h0 h
  ·
    by_cases h2 : (3 * n + 1) / 2 % 2 = 0
    ·
      exact no_eight_cycle_odd_even n hn h0 h2 h
    ·
      exact no_eight_cycle_odd_odd n hn h0 h2 h

end Collatz
