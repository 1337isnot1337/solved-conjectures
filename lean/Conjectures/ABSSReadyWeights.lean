import Conjectures.ABSSReadyMass

/-! The row and column energy lower bounds transfer to total entry weights. -/

namespace ABSS.Window
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  {B d Q p K ε : ℝ}

variable (a : Window S B d Q p K ε) (room : Room B p K ε)

include a room

omit room in
theorem between {u : Cell V} (v : S.allowed u) : 0 ≤ S.w u ∧ S.w u ≤ K := by
  obtain ⟨lo,hi⟩ := a.entry u v
  refine ⟨?_,hi⟩
  rcases lo with e | e <;> linarith

theorem weight (b : Bool) {x : V} (hx : x ∈ S.live b) :
    98/100*((S.line b x).card:ℝ) ≤ ∑ i ∈ S.line b x, S.w (cell b x i) := by
  apply le_trans _ (show S.energy K b x ≤ _ from sum_le_sum fun i hi => by
    have h := a.entry (cell b x i) (S.valid.mpr ⟨hx,hi⟩)
    exact (pot_bounds room.k1 h.1 h.2).2)
  have h : ((S.line b x).card:ℝ) - p*(G.group (G.g x)).card ≤ ε*B :=
    (abs_le.mp (a.size _ (!b))).2
  linarith only [h,a.energy b x hx,mul_le_mul_of_nonneg_right room.linear room.pb.le,
    mul_le_mul_of_nonneg_left (a.sh.large x) room.pp.le,mul_pos room.pp room.pb,
    mul_nonneg (sq_nonneg p) room.pb.le]

end
end ABSS.Window
