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

end Collatz
