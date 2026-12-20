import Conjectures.PathPairExpiry

namespace PathPair.Price
open Finset Real PCF
open scoped Classical
noncomputable section

variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y] {r : ℕ}
    {H : X → Y → ℝ} {δ : ℝ}

def reliable (H : X → Y → ℝ) (δ : ℝ) (L : V → Fin r → X) (K : V → Fin r → Y) :=
  ∃ A B : Finset V,
    (A.card:ℝ) ≤ δ*Fintype.card V ∧ (B.card:ℝ) ≤ 2*δ*Fintype.card V ∧
    ∀ a ∉ A, ∀ b ∉ B,
      avg (fun ij : Fin r × Fin r => H (L a ij.1) (K b ij.2)) ≤
        avg (fun xy : X × Y => H xy.1 xy.2) + 3*δ

variable [Nonempty X] [NeZero r] [DecidableEq V]

theorem small_exceptions (hδ : 0 < δ) (hH : ∀ x y, 0 ≤ H x y ∧ H x y ≤ 1)
    {L : V → Fin r → X} {K : V → Fin r → Y}
    (ha : ((outliers (rare H δ) L).card:ℝ) ≤ δ*Fintype.card V)
    (hb : ((outliers (bias H δ) K).card:ℝ) ≤ δ*Fintype.card V)
    (hc : ((outliers (expires H δ L) K).card:ℝ) ≤ δ*Fintype.card V) :
    reliable H δ L K := by
  let B := outliers (bias H δ) K
  let C := outliers (expires H δ L) K
  refine ⟨_,B ∪ C,ha,?_,?_⟩
  · have bound : ((B ∪ C).card:ℝ) ≤ (B.card:ℝ) + C.card := by
      exact_mod_cast card_union_le B C
    change (B.card:ℝ) ≤ _ at hb
    change (C.card:ℝ) ≤ _ at hc
    linarith only [bound,hb,hc]
  · intro a h₁ b h₂
    have h₃ : ¬rare H δ (L a) := fun h => h₁ (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact list_average hδ hH
      (fun h => h₂ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
      (fun h => h₂ (mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _,a,mem_univ _,h₃,h⟩)))

theorem prob_unreliable [Nonempty Y]
    (hδ : 0 < δ) (hd : δ ≤ 1) (hH : ∀ x y, 0 ≤ H x y ∧ H x y ≤ 1)
    (hrow : (Fintype.card V : ℝ)*2^r * exp (-(ν δ)*δ*r*r) ≤ exp (-(ν δ)*r)) :
    prob (fun w : (V → Fin r → X) × (V → Fin r → Y) => ¬reliable H δ w.1 w.2) ≤
      3*tail δ r (Fintype.card V) := by
  let s := δ * Fintype.card V
  let B (L : V → Fin r → X) := s < ((outliers (rare H δ) L).card:ℝ)
  have hB : prob B ≤ tail δ r (Fintype.card V) :=
    outlier_bound _ (prob_rare hδ hd hH)
  have ht : 0 ≤ tail δ r (Fintype.card V) := by unfold tail; positivity
  refine le_trans (prob_condition _ B (b := 2*tail δ r (Fintype.card V)) (by positivity) ?_)
    (by linarith)
  intro L hL
  let D (K : V → Fin r → Y) := s < ((outliers (bias H δ) K).card:ℝ)
  let E (K : V → Fin r → Y) := s < ((outliers (expires H δ L) K).card:ℝ)
  have hd' : prob D ≤ tail δ r (Fintype.card V) :=
    outlier_bound _ (prob_bias hδ hd hH)
  have he : prob E ≤ tail δ r (Fintype.card V) :=
    outlier_bound _ (prob_expires L hrow)
  refine (prob_mono ?_).trans ((prob_or D E).trans (by linarith))
  intro K h
  by_contra! hn
  exact h (small_exceptions hδ hH (le_of_not_gt hL) (le_of_not_gt hn.1)
    (le_of_not_gt hn.2))

end
end PathPair.Price
