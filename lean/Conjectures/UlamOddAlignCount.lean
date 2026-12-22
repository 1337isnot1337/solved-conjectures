import Conjectures.UlamOddAlignCoincide

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d n K k : ℕ} {C t z N E : ℝ} {A R : System (Fin n)}
    {U : Finset (Fin n)} {l : Finset (Fin n) → Finset (Fin n)}

theorem fixed_intersection [NeZero n] (r : Spread d n C t z N E R U l)
    (s : Scale d K n C t z N) (a : Row d n t N A)
    (p : Trial (Fin n)) (hp : p.2 ∈ A) {b : Finset (Fin n)} (hb : b ⊆ p.2) :
    ∑ e ∈ A.filter (fun e => p.2 ∩ e = b), ∑ w ∈ U, ((p.2 ∩ e).card:ℝ)*both R p (w,e) ≤
      total A R U / N^988 * prob (occurs R p) := by
  let D := A.filter (fun e => p.2 ∩ e = b)
  have hj := (card_le_card hb).trans_eq (a.uniform _ hp)
  have cnt : (D.card:ℝ) ≤ N^2*t^(d-b.card) := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (a.cap b hj)
    intro e m
    obtain ⟨he,h⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨he,h ▸ inter_subset_right⟩
  have hn := s.pos
  have pe := r.pos s
  have pn := s.npos
  have ht := s.tpos
  have one (e) (he : e ∈ D) : ∑ w ∈ U, ((p.2 ∩ e).card:ℝ)*both R p (w,e) ≤
      (N^3 * E * t^b.card / (N^1000*(n:ℝ)^d)) * prob (occurs R p) := by
    convert pair_cost r s a p hp (mem_filter.mp he).1 using 2
    rw [(mem_filter.mp he).2]
  refine (sum_le_sum one).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (prob_nonneg _)
  calc
    _ ≤ N^2*t^(d-b.card) * (N^3*E*t^b.card/(N^1000*(n:ℝ)^d)) :=
        mul_le_mul_of_nonneg_right cnt (by positivity)
    _ = (t^d*E)/(N^995*(n:ℝ)^d) := by
      field_simp
      rw [← pow_add,Nat.sub_add_cancel hj]
    _ ≤ (N^7*(n:ℝ)^d*total A R U)/(N^995*(n:ℝ)^d) :=
        div_le_div_of_nonneg_right (total_base r s a) (by positivity)
    _ = _ := by field_simp

theorem fixed_trial [NeZero n] (r : Spread d n C t z N E R U l)
    (s : Scale d K n C t z N) (a : Row d n t N A)
    (p : Trial (Fin n)) (hp : p.2 ∈ A) :
    ∑ q ∈ U ×ˢ A, ((p.2 ∩ q.2).card:ℝ)*both R p q ≤
      total A R U / N^987 * prob (occurs R p) := by
  have hn := s.pos
  have pp := prob_nonneg (occurs R p)
  have pm := total_nn A R U
  have cnt : (p.2.powerset.card:ℝ) ≤ N := by
    rw [card_powerset,a.uniform _ hp,Nat.cast_pow,Nat.cast_ofNat]
    refine le_trans (pow_le_pow_left₀ (by norm_num) ?_ _) s.dim
    have h : (2:ℝ) ≤ d := by exact_mod_cast s.hd
    linarith
  rw [sum_product,sum_comm,← sum_fiberwise_of_maps_to
    (t:=p.2.powerset) (g:=fun e => p.2 ∩ e) (fun _ _ => mem_powerset.mpr inter_subset_left)]
  refine (sum_le_sum fun _ m => fixed_intersection r s a p hp (mem_powerset.mp m)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right cnt (by positivity)).trans_eq (by field_simp)

theorem overlap_sum [NeZero n] (r : Spread d n C t z N E R U l)
    (s : Scale d K n C t z N) (a : Row d n t N A) :
    ∑ x, avg (fun f => influence A R U x f ^ 2) ≤ (total A R U)^2/N^987 := by
  rw [influence_eq]
  refine (sum_le_sum fun p hp => fixed_trial r s a p (mem_product.mp hp).2).trans_eq ?_
  rw [← mul_sum]
  unfold total
  ring

end
end Ulam.Odd.Align
