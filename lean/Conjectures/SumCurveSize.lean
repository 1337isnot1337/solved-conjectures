import Conjectures.SumCurveAccount

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open Rohrbach

abbrev RealTags (n t : ℕ) (w : ℕ → ℝ) := Rohrbach.Labels n (copies w t)

theorem Profile.cost (h : Profile n w) (t : ℕ) :
    (Fintype.card (RealTags n t w):ℝ) ≤ total n w*t + 2*n := by
  unfold RealTags Rohrbach.Labels
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Fin.sum_univ_eq_sum_range]
  have hl : (↑(∑ i ∈ range n, copies w t i) : ℝ) ≤ ∑ i ∈ range n, ((t:ℝ)*w i + 2) := by
    rw [Nat.cast_sum]
    refine sum_le_sum fun i _ => ?_
    have hm := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg t) (h.pos i))
    rw [copies,Nat.cast_add,Nat.cast_one]
    linarith
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at hl
  unfold total
  linarith

theorem extra_tags {T : Type} [Fintype T] (hT : (Fintype.card T:ℝ) ≤ a*t)
    (h : (2:ℝ)*n*(4*(a+4*n)) ≤ t) :
    2*n*(4*Fintype.card (Tag T (2*n) t)) ≤ t^2 := by
  have hm : (Fintype.card (Tag T (2*n) t):ℝ) ≤ (a+4*n)*t := by
    simp only [Tag,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    push_cast
    linarith
  have hl := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2:ℝ)*n*4)
  have hu := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) t)
  exact_mod_cast (show (2:ℝ)*n*(4*(Fintype.card (Tag T (2*n) t):ℝ)) ≤ (t:ℝ)^2 by linarith)

theorem Profile.resources (h : Profile n w) (ha : total n w < a) (Q : ℕ) :
    ∃ z > 0, let t := (Q+1)*z
             (Fintype.card (RealTags n t w):ℝ) ≤ a*t ∧
             2*n*(4*Fintype.card (Tag (RealTags n t w) (2*n) t)) ≤ t^2 := by
  have hp := sub_pos.mpr ha
  obtain ⟨m,hm⟩ := exists_nat_gt
    (max ((2:ℝ)*n/(a-total n w)) (2*n*(4*(a+4*n))))
  let t := (Q+1)*(m+1)
  have ht : (m:ℝ) ≤ t := by
    exact_mod_cast (Nat.le_succ m).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos Q))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hm.le.trans ht)
  have h₃ := (div_le_iff₀ hp).mp h₁
  have ht' : (Fintype.card (RealTags n t w):ℝ) ≤ a*t := (h.cost t).trans (by linarith)
  exact ⟨m+1,Nat.succ_pos _,ht',extra_tags ht' h₂⟩

end
end SumCurve
