import Conjectures.UlamOddPoly

namespace Ulam.Odd.Construction
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n d r q m u s b h : ℕ} {A B F : System (Fin n)} {x t z : ℝ}

variable [Fact b.Prime]

theorem blocks (hd : 0 < d) (hs : s ≤ b) (room : s*b ≤ n) :
    ∃ L : (Fin d → ZMod b) → Finset (Fin n), (∀ f, (L f).card = s) ∧
      ∀ f g, f ≠ g → (L f ∩ L g).card < d := by
  obtain ⟨ι⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (Fin s) ≤ Fintype.card (ZMod b) by rwa [Fintype.card_fin,ZMod.card])
  obtain ⟨w⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (Fin s × ZMod b) ≤ Fintype.card (Fin n) by
      rwa [Fintype.card_prod,Fintype.card_fin,ZMod.card,Fintype.card_fin])
  let point (f : Fin d → ZMod b) (i : Fin s) := w (i,(poly f).eval (ι i))
  let L (f : Fin d → ZMod b) := univ.image (point f)
  have inj (f) : Injective (point f) := fun _ _ h => (Prod.mk.inj (w.injective h)).1
  refine ⟨L,fun f => ?_,?_⟩
  · rw [show L f = univ.image (point f) from rfl,card_image_of_injective _ (inj f),
      card_univ,Fintype.card_fin]
  intro f g ne
  let I := univ.filter fun i : Fin s => (poly f).eval (ι i) = (poly g).eval (ι i)
  have sub : L f ∩ L g ⊆ I.image (point f) := by
    intro v hv
    obtain ⟨hf,hg⟩ := mem_inter.mp hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
    obtain ⟨j,_,e⟩ := mem_image.mp hg
    obtain ⟨rfl,t⟩ := Prod.mk.inj (w.injective e)
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hi,t.symm⟩,rfl⟩
  exact lt_of_le_of_lt ((card_le_card sub).trans card_image_le) (few_agree hd ι ne)

end
end Ulam.Odd.Construction
