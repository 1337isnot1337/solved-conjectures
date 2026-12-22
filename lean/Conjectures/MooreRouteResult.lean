import Conjectures.MooreRouteBound
import Conjectures.MooreRouteCard

namespace MooreGap.Route
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d t : ℕ} {x y a b : V}

theorem Thin.estimate (h : Thin G) (reg : G.IsRegularOfDegree d)
    (diam : G.ediam ≤ ↑(3:ℕ)) (ht : 1 ≤ t) :
    let f : ℝ := (M d 3:ℝ) - Fintype.card V
    ∑ x, ∑ y, (B G 3 x y - 1 - Rect.P (L G t) (R G t) (forbid G) x y)^2 ≤
      (6*(t:ℝ)+1)*Fintype.card V*f + 4*Fintype.card V*f^2/(t:ℝ)^3 := by
  have e : ∑ x, ∑ y, (defect G x y:ℝ) =
      Fintype.card V*((M d 3:ℝ)-Fintype.card V) := by
    simp only [← Nat.cast_sum,defect_row reg diam,sum_const,nsmul_eq_mul,card_univ,
      Nat.cast_sub (order reg diam)]
  have le : ∑ x, ∑ y, (costs G t x y:ℝ) ≤ ∑ x, ∑ y, (t:ℝ)*defect G x y := by
    exact_mod_cast (h.total diam t)
  simp only [← mul_sum,e] at le
  have hit := h.hit_total reg diam ht
  dsimp only
  refine (sum_le_sum (s:=univ) (fun x _ => sum_le_sum (s:=univ)
    (fun y _ => h.point diam ht x y))).trans ?_
  simp only [sum_add_distrib,← mul_sum,e]
  push_cast
  linarith only [le,hit]

theorem lists (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d)
    (diam : G.ediam ≤ ↑(3:ℕ)) (near : M d 3 < Fintype.card V + (d-2))
    (t : ℕ) (ht : 1 ≤ t) :
    let f : ℝ := (M d 3:ℝ) - Fintype.card V
    ∃ (L R : V → Finset V) (forbid : V → V → V),
      (∀ a, ((L a).card:ℝ) ≤ 2*f / (t:ℝ)^2) ∧
      (∀ a, ((R a).card:ℝ) ≤ 2*f / (t:ℝ)) ∧
      ∑ x, ∑ y, (B G 3 x y - 1 - Rect.P L R forbid x y)^2 ≤
        (6*(t:ℝ)+1)*Fintype.card V*f + 4*Fintype.card V*f^2/(t:ℝ)^3 := by
  have h : Thin G := diam_unique hd reg diam near (by decide : 2 < 3)
  exact ⟨L G t,R G t,Route.forbid G,real_L reg diam ht,real_R reg diam ht,h.estimate reg diam ht⟩

end
end MooreGap.Route
