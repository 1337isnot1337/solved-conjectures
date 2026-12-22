import Conjectures.ABSSPartApply
import Conjectures.ABSSDefs

namespace ABSS.Part
open Finset Function Equiv
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : Board V} {B d q : ℝ}

def adjacent (G : Board V) (A : V) := univ.filter fun C => G.linked A C

def trials (G : Board V) := univ.filter fun p : V × V => G.linked (G.g p.1) p.2

theorem adj_limit (size : ∀ A, vol (G.group A) ≤ 2*B)
    (deg : ∀ x, vol (nbr G.R x) ≤ d) (hd : 0 ≤ d) (A : V) :
    vol (adjacent G A) ≤ 2*B*d := by
  have h : adjacent G A ⊆ (G.group A).biUnion (fun x => (nbr G.R x).image G.g) := by
    intro C m
    obtain ⟨_,x,hx,y,hy,e⟩ := mem_filter.mp m
    exact mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,e⟩,
      G.mem_group.mp hy⟩⟩
  refine (vol_cover h).trans ((sum_le_sum (fun x _ =>
    (show vol ((nbr G.R x).image G.g) ≤ d from (Nat.cast_le.mpr card_image_le).trans
      (deg x)))).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (size A) hd

theorem trial_limit (lim : ∀ A, vol (adjacent G A) ≤ 2*B*d) :
    vol (trials G) ≤ Fintype.card V * (2*B*d) := by
  have h : trials G ⊆ univ.biUnion
      (fun x => (adjacent G (G.g x)).image (Prod.mk x)) := by
    rintro ⟨x,A⟩ m
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr ⟨A,mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp m).2⟩,rfl⟩⟩
  refine (vol_cover h).trans ((sum_le_sum (fun x _ =>
    (show vol ((adjacent G (G.g x)).image (Prod.mk x)) ≤ 2*B*d from
      (Nat.cast_le.mpr card_image_le).trans (lim _)))).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_univ]
end
end ABSS.Part
