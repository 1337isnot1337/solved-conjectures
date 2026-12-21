import Conjectures.SumCurveMarks

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
open Rohrbach

theorem two_terms (hw : ∀ i, 0 ≤ w i) (hi : w i = 1) (hj : w j = 1) :
    (if i = j then 1 else 2 : ℝ) ≤ Rohrbach.square w (i+j) := by
  have hs : ({i,j} : Finset ℕ) ⊆ range (i+j+1) := by
    simp only [insert_subset_iff,mem_range,singleton_subset_iff]
    omega
  unfold Rohrbach.square
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun u _ _ =>
    mul_nonneg (hw u) (hw _))
  split
  · subst j
    simp [hi]
  rename_i h
  norm_num [sum_insert,h,hi,hj]

theorem Inside.gap (ha : Inside n A) (s : ℕ) :
    flag (sums A) 2 s ≤ capped (marks A) s + flag (double A) 2 s / 2 := by
  have h₀ := ha.marks_profile
  by_cases h : (s:ℤ)+2 ∈ sums A
  · rw [flag,ite_eq_left h]
    obtain ⟨⟨x,y⟩,hp,hs⟩ := mem_image.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    change x+y=(s:ℤ)+2 at hs
    have hu := mem_Icc.mp (ha hx)
    have hv := mem_Icc.mp (ha hy)
    let i := (x-1).toNat
    let j := (y-1).toNat
    have hi : (i:ℤ)+1=x := by unfold i;omega
    have hj : (j:ℤ)+1=y := by unfold j;omega
    have hc : i+j=s := by omega
    have h₁ : marks A i = 1 := by simp [marks,flag,hi,hx]
    have h₂ : marks A j = 1 := by simp [marks,flag,hj,hy]
    have hh := two_terms h₀.pos h₁ h₂
    rw [hc] at hh
    rw [capped]
    split at hh
    · have hD : (s:ℤ)+2 ∈ double A :=
        mem_image.mpr ⟨x,hx,show x+x=(s:ℤ)+2 by omega⟩
      rw [flag,ite_eq_left hD]
      linarith [show (1:ℝ)/2 ≤ min 1 (Rohrbach.square (marks A) s/2) by
        exact le_min (by norm_num) (by linarith)]
    rw [min_eq_left (show (1:ℝ) ≤ Rohrbach.square (marks A) s / 2 by linarith)]
    exact le_add_of_nonneg_right (div_nonneg (flag_nonneg _ _ _) (by norm_num))
  rw [flag,ite_eq_right h]
  exact add_nonneg (le_min zero_le_one (div_nonneg (h₀.sq_pos _) (by norm_num)))
    (div_nonneg (flag_nonneg _ _ _) (by norm_num))

theorem Inside.score (ha : Inside n A) :
    ((sums A).card:ℝ) ≤ SumCurve.score n (marks A) + A.card / 2 := by
  have hh := sum_le_sum (s:=range (2*n)) fun i _ => ha.gap i
  rw [sum_add_distrib,← divide_sum,← total,ha.total_sums] at hh
  exact hh.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ha.total_double (by norm_num)))

end
end SumCurve
