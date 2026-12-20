import Conjectures.UlamEmbedQualityRows

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Embed
variable [Fintype V] [DecidableEq V] {Q : System V} {N t L z W b a A : ℝ}

theorem Q_mass (s : Scale V N t L z W b) (q : Pairs Q)
    (size : a*t^2 ≤ Q.card) (supp : ((Q.biUnion id).card:ℝ) ≤ A*t*L)
    (hA : 0 < A) (ab : b ≤ a/100) (ab' : b ≤ a/(100*A))
    (B : V → Finset V) (len : ∀ x, (B x).card = min (degree Q x) ⌊t⌋₊) :
    b*t^2 ≤ ∑ y ∈ (Q.biUnion id).filter (fun v => b*t/L ≤ (B v).card), ((B y).card:ℝ) := by
  let T := Q.biUnion id
  let H := T.filter fun x => ⌊t⌋₊ < degree Q x
  let Y := T.filter fun x => b*t/L ≤ (B x).card
  have pb := s.bpos
  have pt := s.tpos
  have pl := s.lpos
  have bg : 2 ≤ t := by
    have dom : N ≤ N^332 := by simpa using s.pow (show 1 ≤ 332 by decide)
    linarith only [s.big,s.low,dom]
  have high : t/2 ≤ ⌊t⌋₊ := by linarith only [bg,Nat.lt_floor_add_one t]
  have thin : b*t/L ≤ t/2 := by
    rw [div_le_iff₀ pl]
    linarith only [mul_le_mul_of_nonneg_right s.bhi pt.le,
      mul_le_mul_of_nonneg_right s.loglo pt.le,pt]
  have large (x) (hx : x ∈ H) : t/2 ≤ (B x).card := by
    rw [len,min_eq_right (mem_filter.mp hx).2.le]
    exact high
  have incl : H ⊆ Y := fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,thin.trans (large x hx)⟩
  have l : (H.card:ℝ)*(t/2) ≤ ∑ y ∈ Y, ((B y).card:ℝ) := by
    have h := sum_le_sum large
    rw [sum_const,nsmul_eq_mul] at h
    exact h.trans (sum_le_sum_of_subset_of_nonneg incl (by intros; positivity))
  have tot : (Q.card:ℝ) ≤ (H.card:ℝ)^2 + ∑ y ∈ T, ((B y).card:ℝ) := by
    have c : Q.card ≤ H.card^2 + ∑ y ∈ T, (B y).card := by
      refine (Q_cover q H).trans (Nat.add_le_add_left ?_ _)
      refine le_trans ?_ (sum_le_sum_of_subset (show T \ H ⊆ T from sdiff_subset))
      refine sum_le_sum fun x hx => ?_
      rw [len,min_eq_left (le_of_not_gt (fun h => (mem_sdiff.mp hx).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)))]
    exact_mod_cast c
  have low : ∑ y ∈ T \ Y, ((B y).card:ℝ) ≤ A*b*t^2 := by
    have k (y) (hy : y ∈ T \ Y) : ((B y).card:ℝ) ≤ b*t/L :=
      (lt_of_not_ge (fun h => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,h⟩))).le
    have sm : ((T \ Y).card:ℝ) ≤ A*t*L := (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans supp
    refine (sum_le_sum k).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right sm (by positivity : 0 ≤ b*t/L)).trans_eq (by field_simp)
  by_contra! fail
  have few : (H.card:ℝ) ≤ 2*b*t :=
    le_of_mul_le_mul_right (by linarith only [l,fail]) pt
  have ht : (H.card:ℝ)^2 ≤ b*t^2 := by
    refine (pow_le_pow_left₀ (by positivity) few 2).trans ?_
    linarith only [mul_le_mul_of_nonneg_right s.bhi (show 0 ≤ b*t^2 by positivity),
      show 0 ≤ b*t^2 by positivity]
  rw [← sum_sdiff (show Y ⊆ T from filter_subset _ _)] at tot
  linarith only [tot,low,ht,fail,size,
    mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp ab') (sq_nonneg t),
    mul_le_mul_of_nonneg_right ab (sq_nonneg t),show 0 < b*t^2 by positivity]

end Embed

end
end Ulam
