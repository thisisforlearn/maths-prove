/-
  SmallCycles.lean — Round 10: consolidated classification of all positive
  cycles of length 1..9. Author: Vaibhav (https://github.com/thisisforlearn).
  Supporting lemma only; the conjecture is NOT asserted.
-/
import Collatz.Definitions
import Collatz.Cycles
import Collatz.SixCycle
import Collatz.SevenCycle
import Collatz.EightCycle
import Collatz.NineCycle

namespace Collatz

/-- Every positive cycle of length 1..9 is the known cycle, and its length is
    divisible by 3. -/
theorem small_cycle_classification (n k : ℕ) (hn : 0 < n) (hkpos : 0 < k) (hk : k ≤ 9)
    (h : orbit n k = n) : (n = 1 ∨ n = 2 ∨ n = 4) ∧ k % 3 = 0 := by
  rcases (by omega :
      k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso
    exact no_positive_fixed_point n hn (by simpa [orbit] using h)
  · exfalso
    exact no_positive_two_cycle n hn h
  · exact ⟨no_other_three_cycle n hn h, by omega⟩
  · exfalso
    exact no_positive_four_cycle n hn h
  · exfalso
    exact no_positive_five_cycle n hn h
  · exact ⟨no_other_six_cycle n hn h, by omega⟩
  · exfalso
    exact no_other_seven_cycle n hn h
  · exfalso
    exact no_other_eight_cycle n hn h
  · exact ⟨no_other_nine_cycle n hn h, by omega⟩

end Collatz
