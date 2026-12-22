import Conjectures.ABSSReadyWeights

/-! The change of reference size costs at most one additive tolerance per label. -/

namespace ABSS.Window
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  {B d Q p K ε : ℝ}

variable (a : Window S B d Q p K ε) (room : Room B p K ε)

include a room

theorem adjusted {i : V} (hi : i ∈ S.I) :
    ∑ j ∈ S.part true (G.g i), max (S.correlation i j - ((S.line true i).card:ℝ)) 0 ≤
    1/1000*((S.line true i).card:ℝ)^2 := by
  apply le_trans _ (room.small_mass (a.mass room false i))
  have h : -(ε*B) ≤ ((S.line true i).card:ℝ) - p*(G.group (G.g i)).card :=
    (abs_le.mp (a.size _ false)).1
  have nn := mul_nonneg room.ne room.pb.le
  have size : ((S.part true (G.g i)).card:ℝ) ≤ 2*B := S.line_size a.sh false i
  calc
    _ ≤ ∑ j ∈ S.part true (G.g i),
        (max (S.correlation i j - p*((G.group (G.g i)).card:ℝ)) 0 + ε*B) := by
      refine sum_le_sum fun j _ => max_le ?_ ?_
      · linarith only [h,le_max_left (S.correlation i j - p*((G.group (G.g i)).card:ℝ)) 0]
      · exact add_nonneg (le_max_right _ _) nn
    _ = S.excess p i + ((S.part true (G.g i)).card:ℝ)*(ε*B) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      rfl
    _ ≤ _ := by linarith only [a.gram i hi,mul_le_mul_of_nonneg_right size nn]

end
end ABSS.Window
