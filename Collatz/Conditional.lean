/-
  Conditional.lean — kernel-checked conditional theorem. The hypothesis is a
  precise, non-trivial, presently unproved descent property; it is NOT asserted.
  Author: Vaibhav (https://github.com/thisisforlearn)
-/
import Collatz.Definitions
import Collatz.Iteration
import Collatz.Parity

namespace Collatz

/-- If every positive `n` has an iterate that is either 1 or strictly smaller,
    then the Collatz Conjecture follows by strong induction. -/
theorem collatz_conditional
    (H : ∀ n : ℕ, 0 < n → ∃ k : ℕ, orbit n k = 1 ∨ orbit n k < n) :
    CollatzConjecture := by
  intro n
  exact Nat.strongRecOn n (fun n ih => by
    intro hn
    rcases H n hn with ⟨k, hk | hk⟩
    · exact ⟨k, hk⟩
    · have hm : 0 < orbit n k := orbit_pos hn k
      rcases ih (orbit n k) hk hm with ⟨j, hj⟩
      refine ⟨k + j, ?_⟩
      rw [orbit_add]
      exact hj)

/-- Stronger conditional: odd-start descent suffices, since even starts descend
    in one step. The hypothesis H is stated, not asserted. -/
theorem collatz_odd_descent_conditional
    (H : ∀ n : ℕ, 0 < n → n % 2 = 1 → ∃ k : ℕ, orbit n k < n) :
    CollatzConjecture := by
  intro n
  exact Nat.strongRecOn n (fun n ih => by
    intro hn
    by_cases hodd : n % 2 = 1
    · rcases H n hn hodd with ⟨k, hk⟩
      have hm : 0 < orbit n k := orbit_pos hn k
      rcases ih (orbit n k) hk hm with ⟨j, hj⟩
      exact ⟨k + j, by rw [orbit_add]; exact hj⟩
    · have h2 : 2 * (n / 2) = n := by
        have hdiv := Nat.div_add_mod n 2
        omega
      have hstep : step n = n / 2 := by
        calc
          step n = step (2 * (n / 2)) := by rw [h2]
          _ = n / 2 := step_even (n / 2)
      have hlt : n / 2 < n := by omega
      have hpos : 0 < n / 2 := by omega
      rcases ih (n / 2) hlt hpos with ⟨j, hj⟩
      refine ⟨1 + j, ?_⟩
      rw [orbit_add]
      change orbit (step n) j = 1
      rw [hstep]
      exact hj)

/-- A least counterexample (if one exists) must be odd: its half would be a
    smaller counterexample. Statement only; no counterexample is asserted. -/
theorem least_counterexample_is_odd (n : ℕ) (hn : 0 < n)
    (hmin : ∀ m : ℕ, 0 < m → m < n → ReachesOne m)
    (hbad : ¬ ReachesOne n) : n % 2 = 1 := by
  by_cases hodd' : n % 2 = 1
  · exact hodd'
  · exfalso
    have hmodlt : n % 2 < 2 := Nat.mod_lt n (by omega)
    have heven : n % 2 = 0 := by omega
    have h2 : 2 * (n / 2) = n := by
      have hdiv := Nat.div_add_mod n 2
      rw [heven] at hdiv
      omega
    have hpos : 0 < n / 2 := by omega
    have hlt : n / 2 < n := by omega
    have hhalf : ¬ ReachesOne (n / 2) := by
      intro hm
      apply hbad
      rw [← h2]
      exact (reaches_one_even_iff (n / 2)).2 hm
    exact hhalf (hmin (n / 2) hpos hlt)

/-- Local descent: for n ≡ 1 (mod 4) with n > 1, three steps land strictly
    below n. This covers half of all odd inputs. -/
theorem descent_mod_four_one (n : ℕ) (hn : 1 < n) (h : n % 4 = 1) : orbit n 3 < n := by
  have hodd : n % 2 = 1 := by omega
  have hs2 : orbit n 2 = (3 * n + 1) / 2 := orbit_two_of_odd n hodd
  have heven2 : ((3 * n + 1) / 2) % 2 = 0 := accelerated_even_of_mod_four_one n h
  have hdiv4 : (3 * n + 1) % 4 = 0 := by omega
  have hs3 : orbit n 3 = (3 * n + 1) / 4 := by
    rw [show 3 = 2 + 1 by omega]
    rw [orbit_add]
    rw [hs2]
    simp [orbit, step, heven2]
    omega
  rw [hs3]
  omega

/-- Stronger conditional: it suffices to prove descent for n ≡ 3 (mod 4),
    since n ≡ 1 (mod 4) descends in three steps and even n descends in one.
    The hypothesis H is stated, not asserted. -/
theorem collatz_mod_four_descent_conditional
    (H : ∀ n : ℕ, 0 < n → n % 4 = 3 → ∃ k : ℕ, orbit n k < n) :
    CollatzConjecture := by
  intro n
  exact Nat.strongRecOn n (fun n ih => by
    intro hn
    by_cases h1 : n = 1
    · subst n
      exact ⟨0, rfl⟩
    · by_cases heven : n % 2 = 0
      · have h2 : 2 * (n / 2) = n := by
          have hdiv := Nat.div_add_mod n 2
          rw [heven] at hdiv
          omega
        have hpos : 0 < n / 2 := by omega
        have hlt : n / 2 < n := by omega
        rcases ih (n / 2) hlt hpos with ⟨j, hj⟩
        have hm0 : ReachesOne (n / 2) := ⟨j, hj⟩
        have hm : ReachesOne (2 * (n / 2)) := (reaches_one_even_iff (n / 2)).2 hm0
        simpa [h2] using hm
      · have hodd : n % 2 = 1 := by
          have hmodlt : n % 2 < 2 := Nat.mod_lt n (by omega)
          omega
        have hmodlt4 : n % 4 < 4 := Nat.mod_lt n (by omega)
        by_cases h14 : n % 4 = 1
        · have hlt := descent_mod_four_one n (by omega) h14
          have hpos : 0 < orbit n 3 := orbit_pos hn 3
          rcases ih (orbit n 3) hlt hpos with ⟨j, hj⟩
          exact ⟨3 + j, by rw [orbit_add]; exact hj⟩
        · have h34 : n % 4 = 3 := by omega
          rcases H n hn h34 with ⟨k, hk⟩
          have hpos : 0 < orbit n k := orbit_pos hn k
          rcases ih (orbit n k) hk hpos with ⟨j, hj⟩
          exact ⟨k + j, by rw [orbit_add]; exact hj⟩)

end Collatz
