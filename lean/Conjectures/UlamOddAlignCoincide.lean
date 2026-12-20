import Conjectures.UlamOddAlignOverlap
import Conjectures.UlamOddAlignEstimate

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d n K k : ℕ} {C t z N E : ℝ} {A R : System (Fin n)}
    {U : Finset (Fin n)} {l : Finset (Fin n) → Finset (Fin n)}

theorem target_cap [NeZero n] (r : Spread d n C t z N E R U l)
    (s : Scale d K n C t z N) (a : Row d n t N A)
    (p : Trial (Fin n)) (hp : p.2 ∈ A) {e : Finset (Fin n)} (he : e ∈ A)
    (h : 1 ≤ (p.2 ∩ e).card) :
    ∑ w ∈ U, both R p (w,e) ≤
      (N^2 * E * t^(p.2 ∩ e).card / (N^1000*(n:ℝ)^d)) * prob (occurs R p) := by
  refine conditional_rows _ _ _ fun f hf => (overlap_cost r.uniform U f p.2 e).trans ?_
  let j := (p.2 ∩ e).card
  have hj : j ≤ d := (card_le_card inter_subset_right).trans_eq (a.uniform e he)
  have inj := (hit.full r.uniform
    (by rw [card_singleton,a.uniform _ hp,Nat.add_comm]) hf).2
  have card : ((p.2 ∩ e).image f).card = j :=
    card_image_iff.mpr (inj.mono (coe_subset.mpr inter_subset_left))
  have cap := r.cap _ (card.symm ▸ h) (card.symm ▸ hj)
  rw [card] at cap
  have sub : (e \ p.2).card = d-j := by
    have eq := card_sdiff_add_card_inter e p.2
    rw [inter_comm,a.uniform _ he] at eq
    unfold j
    omega
  have hn := s.pos
  have ht := s.tpos
  have pe := r.pos s
  have pn := s.npos
  have fact : ((d:ℝ)+1)^(d-j) ≤ N :=
    (pow_le_pow_right₀ (by simp : 1 ≤ (d:ℝ)+1) (Nat.sub_le d j)).trans s.dim
  rw [sub,div_pow]
  refine le_trans (mul_le_mul (mul_le_mul s.dcap cap (by positivity) hn.le)
    (div_le_div_of_nonneg_right fact (by positivity)) (by positivity) (by positivity)) ?_
  change _ ≤ N^2*E*t^j/(N^1000*(n:ℝ)^d)
  rw [div_pow]
  apply le_of_eq
  field_simp
  rw [← pow_add,Nat.add_sub_of_le hj]

theorem pair_cost [NeZero n] (r : Spread d n C t z N E R U l)
    (s : Scale d K n C t z N) (a : Row d n t N A)
    (p : Trial (Fin n)) (hp : p.2 ∈ A) {e : Finset (Fin n)} (he : e ∈ A) :
    ∑ w ∈ U, ((p.2 ∩ e).card:ℝ)*both R p (w,e) ≤
      (N^3 * E * t^(p.2 ∩ e).card / (N^1000*(n:ℝ)^d)) * prob (occurs R p) := by
  have hn := s.pos
  have ht := s.tpos
  have pe := r.pos s
  have pp := prob_nonneg (occurs R p)
  rw [← mul_sum]
  by_cases h : (p.2 ∩ e).card = 0
  · rw [h,Nat.cast_zero,zero_mul]
    positivity
  have hj : ((p.2 ∩ e).card:ℝ) ≤ (d:ℝ) := by
    exact_mod_cast (card_le_card inter_subset_right).trans_eq (a.uniform e he)
  refine (mul_le_mul (hj.trans (by linarith [s.dcap] : (d:ℝ) ≤ N))
    (target_cap r s a p hp he (by omega))
    (sum_nonneg fun _ _ => both_nn _ _ _) hn.le).trans_eq ?_
  ring

end
end Ulam.Odd.Align
