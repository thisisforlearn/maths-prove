/-
  Main.lean — the target statement, FIXED verbatim from the mission spec.

  STATUS: NOT PROVED. The Collatz Conjecture is an open mathematical problem.
  This module deliberately contains NO theorem asserting `CollatzConjecture`.
  Any future assertion must pass every gate in the mission spec first.

  Author: Vaibhav (https://github.com/thisisforlearn)
-/
import Collatz.Definitions
import Collatz.Parity
import Collatz.Iteration
import Collatz.Cycles
import Collatz.Descent
import Collatz.Conditional
import Collatz.SixCycle
import Collatz.SevenCycle
import Collatz.EightCycle
import Collatz.NineCycle
import Collatz.SmallCycles

namespace Collatz

#check CollatzConjecture
#check ReachesOne

-- Intended final form (do NOT promote until independently verified):
--   theorem collatz_conjecture : CollatzConjecture := by ...

end Collatz
