/-
  Descent.lean — finite sanity check only. This is NOT a proof of the conjecture;
  it is a kernel-reduced machine check of a bounded initial segment.
  Author: Vaibhav (https://github.com/thisisforlearn)
-/
import Collatz.Definitions

namespace Collatz

/-- `reachesOneWithin n bound` decides whether `orbit n k = 1` for some `k ≤ bound`. -/
def reachesOneWithin (n bound : ℕ) : Bool :=
  go n bound
where
  go : ℕ → ℕ → Bool
  | m, 0 => m == 1
  | m, k + 1 => if m == 1 then true else go (step m) k

/-- Verify all `n` with `1 ≤ n ≤ N`, each for at most `K` steps. -/
def verifyRange (N K : ℕ) : Bool :=
  loop 1 N
where
  loop : ℕ → ℕ → Bool
  | _, 0 => true
  | n, c + 1 => reachesOneWithin n K && loop (n + 1) c

-- Kernel-reduced `decide`; only recursion depth is raised, not the heartbeat cap,
-- and no trusted native-code oracle is used.
set_option maxRecDepth 400000 in
theorem verified_first_1000 : verifyRange 1000 250 = true := by decide

end Collatz
