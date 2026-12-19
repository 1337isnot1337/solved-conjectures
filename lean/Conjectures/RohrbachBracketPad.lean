import Conjectures.RohrbachBracketLower
import Conjectures.RohrbachConvolve

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


def marks (h : ℕ) := range h ∪ (range h).image (fun i => h*i)

def bonus (h n i : ℕ) : ℝ := if i ∈ marks h then unitMark n else 0

theorem bonus_pos (h n i : ℕ) : 0 ≤ bonus h n i := by
  unfold bonus
  split
  · exact mark_pos _
  exact le_rfl

theorem bonus_cost (h n : ℕ) : total n (bonus h n) ≤ 2*h*unitMark n := by
  have hc : ((range n).filter (· ∈ marks h)).card ≤ 2*h := by
    apply (card_le_card (show (range n).filter (· ∈ marks h) ⊆ marks h from
      fun _ h => (mem_filter.mp h).2)).trans
    apply (card_union_le _ _).trans
    rw [two_mul,card_range]
    exact Nat.add_le_add_left (card_image_le.trans_eq (card_range h)) _
  rw [total]
  simp only [bonus,← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (mark_pos _)

theorem short_sum (hs : s < h^2) :
    ∃ i ≤ s, i ∈ marks h ∧ s-i ∈ marks h := by
  rw [sq] at hs
  have hp : 0 < h := by by_contra! hh;rw [show h=0 by omega] at hs;omega
  refine ⟨s%h,Nat.mod_le _ _,mem_union_left _ (mem_range.mpr (Nat.mod_lt _ hp)),
    mem_union_right _ (mem_image.mpr ⟨s/h,
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr hs),?_⟩)⟩
  have := Nat.div_add_mod s h
  omega

theorem bonus_bound (hn : 0 < n) (hs : s < h^2) :
    1 ≤ n * square (bonus h n) s := by
  obtain ⟨i,hi,h₁,h₂⟩ := short_sum hs
  have hu : bonus h n i * bonus h n (s-i) ≤ square (bonus h n) s :=
    single_le_sum (f:=fun j => bonus h n j * bonus h n (s-j))
      (fun _ _ => mul_nonneg (bonus_pos _ _ _) (bonus_pos _ _ _)) (mem_range.mpr (by omega))
  unfold bonus at hu
  rw [ite_eq_left h₁,ite_eq_left h₂,← sq,mark_sq] at hu
  rw [mul_comm,← div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  exact hu

end
end Rohrbach
