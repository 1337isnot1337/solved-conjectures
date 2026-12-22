import Conjectures.MooreRouteEntry

namespace MooreGap.Route
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d t : ℕ} {x y a b : V}

theorem order (reg : G.IsRegularOfDegree d) (diam : G.ediam ≤ ↑(3:ℕ)) :
    Fintype.card V ≤ M d 3 := by
  by_cases h : Nonempty V
  · exact moore_diam (fun v => (reg v).le) diam
  · have : IsEmpty V := not_nonempty_iff.mp h
    simp

theorem real_L (reg : G.IsRegularOfDegree d) (diam : G.ediam ≤ ↑(3:ℕ)) (ht : 1 ≤ t) (a : V) :
    ((L G t a).card:ℝ) ≤ 2*((M d 3:ℝ)-Fintype.card V)/(t:ℝ)^2 := by
  rw [le_div_iff₀ (by positivity),← Nat.cast_sub (order reg diam)]
  exact_mod_cast L_bound reg diam t a

theorem real_R (reg : G.IsRegularOfDegree d) (diam : G.ediam ≤ ↑(3:ℕ)) (ht : 1 ≤ t) (a : V) :
    ((R G t a).card:ℝ) ≤ 2*((M d 3:ℝ)-Fintype.card V)/(t:ℝ) := by
  rw [le_div_iff₀ (by positivity),← Nat.cast_sub (order reg diam)]
  exact_mod_cast R_bound reg diam t a

theorem Thin.hit_total (h : Thin G) (reg : G.IsRegularOfDegree d)
    (diam : G.ediam ≤ ↑(3:ℕ)) (ht : 1 ≤ t) :
    ∑ x, ∑ y, ((hit G t x y).card:ℝ) ≤
    4*Fintype.card V*((M d 3:ℝ)-Fintype.card V)^2/(t:ℝ)^3 := by
  let f : ℝ := (M d 3:ℝ) - Fintype.card V
  have nn : 0 ≤ f := sub_nonneg.mpr (Nat.cast_le.mpr (order reg diam))
  calc
    _ ≤ ∑ x, ∑ y, ∑ a, (if x ∈ L G t a then if y ∈ R G t a then (1:ℝ) else 0 else 0) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      rw [h.hit_eq ht,Rect.P_apply]
      refine sum_le_sum fun a _ => ?_
      by_cases left : x ∈ L G t a
      · by_cases right : y ∈ R G t a
        · simp only [left,right,true_and,ite_true]
          split <;> norm_num
        · simp [right]
      · simp [left]
    _ = ∑ a, ((L G t a).card:ℝ)*(R G t a).card := by
      rw [sum_comm]
      conv_lhs =>
        arg 2
        ext y
        rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      have inner (y : V) : (∑ x, (if x ∈ L G t a then
          if y ∈ R G t a then (1:ℝ) else 0 else 0)) =
          if y ∈ R G t a then ((L G t a).card:ℝ) else 0 := by
        by_cases hy : y ∈ R G t a <;> simp [hy]
      simp_rw [inner]
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ _a : V, (2*f/(t:ℝ)^2)*(2*f/(t:ℝ)) := by
      refine sum_le_sum fun a _ => ?_
      exact mul_le_mul (real_L reg diam ht a) (real_R reg diam ht a) (Nat.cast_nonneg _)
        (by change 0 ≤ 2*f/(t:ℝ)^2; positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ]; unfold f; ring

end
end MooreGap.Route
