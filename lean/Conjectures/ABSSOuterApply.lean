import Conjectures.ABSSOuterScale
import Conjectures.ABSSOuterPack

/-! Apply the criterion with the smaller degree bound on the rows. -/

namespace ABSS.Outer
open Finset
open scoped Classical
noncomputable section

open Real Filter Equiv

variable {V : Type} [Fintype V] [DecidableEq V]
open SimpleGraph

theorem apply_smaller {C : ℝ} (env : Suitable C) (F H : SimpleGraph V)
    {d D : ℕ} (one : 1 ≤ d) (big : d ≤ D) (row : F.maxDegree ≤ d) (col : H.maxDegree ≤ D)
    (tri : F.CliqueFree 3 ∨ H.CliqueFree 3)
    (size : C*D*d/log (2+(d:ℝ)) ≤ Fintype.card V) : Packs F.Adj H.Adj := by
  rcases env (by positivity) (by exact_mod_cast one) (Nat.cast_le.mpr big) size with
    small | ⟨applyAt,order,limit⟩
  · have lt : 2+2*D*d < Fintype.card V := by exact_mod_cast small
    apply crude
    rw [mul_assoc 2, mul_comm D] at lt
    rw [mul_assoc 2]
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul row col)) _) lt
  · exact applyAt F H tri order (Nat.cast_le.mpr row) ((Nat.cast_le.mpr col).trans limit)

end
end ABSS.Outer
