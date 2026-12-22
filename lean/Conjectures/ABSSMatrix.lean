import Conjectures.ABSSState
import Conjectures.ABSSFlowPairs

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

/-- The matching law on the current groups. Outside their rectangles
every assignment probability vanishes. -/
structure Matrix (S : State G) (m : ℝ) (P : V → V → ℝ) : Prop where
  pos : ∀ x i, 0 ≤ P x i
  supp : ∀ x i, P x i ≠ 0 → S.allowed (x,i)
  cap : ∀ x i, S.allowed (x,i) → m * P x i ≤ 16 * S.w (x,i)
  row : ∀ x ∈ S.X, ∑ i, P x i = 1
  col : ∀ i ∈ S.I, ∑ x, P x i = 1

namespace Matrix

variable {S : State G} {m : ℝ} {P : V → V → ℝ}

theorem zero (M : Matrix S m P) (x i : V) (h : ¬ S.allowed (x,i)) :
    P x i = 0 := by_contra fun n => h (M.supp x i n)

theorem positive (M : Matrix S m P) (hm : 0 < m) (x i : V) (n : P x i ≠ 0) :
    0 < S.w (x,i) := by
  have pos := mul_pos hm (lt_of_le_of_ne (M.pos x i) (Ne.symm n))
  linarith [M.cap x i (M.supp x i n)]

theorem sum (M : Matrix S m P) (b : Bool) (x : V) :
    ∑ i, uncurry P (cell b x i) = if x ∈ S.live b then (1:ℝ) else 0 := by
  split
  next h =>
    cases b
    · exact M.row x h
    · exact M.col x h
  next h =>
    apply sum_eq_zero
    intro i _
    apply M.zero
    intro a
    exact h ((S.valid (b:=b) (x:=x) (i:=i)).mp a).1

end Matrix

end
end ABSS
