import Conjectures.UlamOddLowCase
import Conjectures.UlamOddHighCase
import Conjectures.UlamOddOrientation
import Conjectures.UlamOddAlignResult
import Conjectures.UlamOddLower
import Conjectures.UlamOddExamples
import Conjectures.UlamOddOrder
import Conjectures.UlamOddExact
import Conjectures.UlamOddFive

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}

/-! Ulam decompositions of pairs of odd-uniform hypergraphs, issue #1515.
Here r = 2d+1. Each piece permits its own permutation of the vertices. -/

theorem uniform_lower (hd : 2 ≤ d) : Lower d :=
  lower hd (intermediate hd (low hd (Align.align hd)) (high hd (Align.align hd))) (linear d)

/-- Both bounds on the largest guaranteed common piece hold simultaneously
for every feasible positive edge count. The comparison is with the maximum
of one, the logarithmic term and the random-permutation term. -/
theorem common_pieces (hd : 2 ≤ d) : Overlap d :=
  simultaneous hd (uniform_lower hd) (two_examples hd)

/-- The maximum, over all pairs of equal edge count on n vertices, of the
minimum number of corresponding isomorphic pieces has order
n^(d+d/(2d+1)) / (log n)^((d+1)/(2d+1)). -/
theorem decompositions (hd : 2 ≤ d) : Order d (rate d) :=
  order hd (uniform_lower hd) (two_examples hd)

theorem five_uniform : Order 2 (fun n => n^(12/5:ℝ)/(log n)^(3/5:ℝ)) :=
  five (decompositions le_rfl)

end
end Ulam.Odd
