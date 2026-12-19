import Conjectures.SumCurvePlan
import Conjectures.SumCurveCombine

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

/-- The two summands may coincide. -/
def sums (A : Finset ℤ) := (A ×ˢ A).image (fun p => p.1 + p.2)

theorem mem_sums {z a d : ℤ} (ha : a ∈ A) (hd : d ∈ A) (hz : a+d=z) :
    z ∈ sums A :=
  mem_image.mpr ⟨(a,d),mem_product.mpr ⟨ha,hd⟩,hz⟩

theorem sums_mono (h : A ⊆ B) : sums A ⊆ sums B :=
  image_mono (fun p : ℤ × ℤ => p.1+p.2) (product_subset_product h h)

def Inside (n : ℕ) (A : Finset ℤ) := A ⊆ Icc 1 (n:ℤ)

variable {T Y : Type} [Fintype T] [Fintype Y]

def outcome (F : Tag T (2*n) t → Y → ℤ) :=
  univ.image fun p : T × Y => F (.inl p.1) p.2

theorem outcome_card (F : Tag T (2*n) t → Y → ℤ) :
    (outcome F).card ≤ Fintype.card T * Fintype.card Y :=
  card_image_le.trans_eq (by rw [card_univ,Fintype.card_prod])

theorem outcome_mem (F : Tag T (2*n) t → Y → ℤ) (a : T) (y : Y) :
    F (.inl a) y ∈ outcome F :=
  mem_image.mpr ⟨(a,y),mem_univ _,rfl⟩

variable (f : T → ℕ) (F : Tag T (2*n) t → Y → ℤ)

def voidSums :=
  ((hits (fun r : Row (2*n) t => ¬ realRow f r)) ×ˢ (univ : Finset (Fin 2 → Y))).image
    fun p => F (team f p.1 0) (p.2 0) + F (team f p.1 1) (p.2 1)

theorem void_card :
    (voidSums f F).card ≤ shortage f (2*n) (t^2) * (Fintype.card Y)^2 :=
  card_image_le.trans_eq (by
    rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fin]
    rfl)

theorem split_sum (p : Row (2*n) t) (d : Fin 2 → Y) :
    F (team f p 0) (d 0) + F (team f p 1) (d 1) ∈ sums (outcome F) ∪ voidSums f F := by
  by_cases h : realRow f p
  · obtain ⟨a,b,h₁,h₂⟩ := duo_real f p h
    have hv : team f p 0 = .inl a := h₁
    have hu : team f p 1 = .inl b := h₂
    rw [hu,hv]
    exact mem_union_left _ (mem_sums (outcome_mem _ _ _) (outcome_mem _ _ _) rfl)
  exact mem_union_right _ (mem_image.mpr
    ⟨(p,d),mem_product.mpr ⟨mem_hits.mpr h,mem_univ _⟩,rfl⟩)

end
end SumCurve
