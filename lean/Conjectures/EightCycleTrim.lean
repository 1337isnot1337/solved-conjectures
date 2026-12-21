import Conjectures.EightCyclePairs

namespace EightCycle
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}
variable {d₀ N₀ δ ℓ : ℝ}

variable {R : α → α → Prop}

theorem trim (hf : d₀ ≤ (X.card : ℝ)) (hc : cost R X ≤ δ * (d₀/2)) (hδ : 0 < δ) :
    ∃ Y ⊆ X, d₀/2 ≤ (Y.card : ℝ) ∧
      ∀ y ∈ Y, ((foes X R y).card : ℝ) ≤ δ := by
  let Y := X.filter fun x => ((foes X R x).card : ℝ) ≤ δ
  have hy : Y ⊆ X := filter_subset _ _
  refine ⟨Y,hy,?_,fun _ h => (mem_filter.mp h).2⟩
  have hm : ((X \ Y).card : ℝ) * δ ≤ cost R X := by
    calc
      _ = ∑ _ ∈ X \ Y, δ := by simp
      _ ≤ ∑ x ∈ X \ Y, ((foes X R x).card : ℝ) := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hx,hh⟩ := mem_sdiff.mp hx
        exact le_of_not_ge (fun ht => hh (mem_filter.mpr ⟨hx,ht⟩))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros;positivity)
  have ht : ((X \ Y).card : ℝ) ≤ d₀/2 := by
    apply le_of_mul_le_mul_left _ hδ
    rw [mul_comm]; exact hm.trans hc
  have he : ((X \ Y).card : ℝ) + Y.card = X.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hy
  linarith only [he,hf,ht]

theorem foes_mono (R : α → α → Prop) (a : α) (h : X ⊆ Y) : foes X R a ⊆ foes Y R a :=
  filter_subset_filter _ h

structure Clean (R : α → α → Prop) (X B : Finset α) (z : α) (δ d₀ : ℝ) : Prop where
  sub : B ⊆ X
  pin : z ∈ B
  clear : ∀ x ∈ B, ¬R z x
  few : ∀ x ∈ B, ((foes B R x).card : ℝ) ≤ δ
  large : 3*d₀/8 ≤ (B.card : ℝ)

theorem clean (hirr : ∀ x, ¬R x x) (hf : d₀ ≤ (X.card : ℝ)) (hc : cost R X ≤ δ*(d₀/2))
    (hδ : 0 < δ) (hs : δ ≤ d₀/8) : ∃ B z, Clean R X B z δ d₀ := by
  obtain ⟨Y,hy,hh,ht⟩ := trim hf hc hδ
  have hv : 0 < (Y.card : ℝ) := by linarith only [hh,hδ,hs]
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Y.card by exact_mod_cast hv)
  let B := Y \ foes Y R z
  have hb : B ⊆ Y := sdiff_subset
  refine ⟨B,z,hb.trans hy,mem_sdiff.mpr ⟨hz,fun h => hirr z (mem_filter.mp h).2⟩,?_,?_,?_⟩
  · exact fun _ hx hr => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hb hx,hr⟩)
  · exact fun x hx => (size_mono (foes_mono R x (hb.trans hy))).trans (ht x (hb hx))
  · have h1 : (B.card : ℝ) + (foes Y R z).card = Y.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (show foes Y R z ⊆ Y from filter_subset _ _)
    have h2 := (size_mono (foes_mono R z hy)).trans (ht z hz)
    linarith only [h1,h2,hh,hs]

end
end EightCycle
