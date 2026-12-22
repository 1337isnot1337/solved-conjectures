import Conjectures.UlamThinExample
import Conjectures.UlamLinkExample

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

theorem center_cover {b h : ℕ} (fit : 3*b ≤ n) (hb : h ≤ b) :
    ∃ A : System (Fin n), Triple A ∧ A.card = h*b^2 ∧
      ∃ S : Finset (Fin n), S.card ≤ h ∧ ∀ e ∈ A, ∃ v ∈ S, v ∈ e := by
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le (show
      Fintype.card (Fin 3 × Fin b) ≤ Fintype.card (Fin n) by
    simpa only [Fintype.card_prod,Fintype.card_fin])
  let w (x : Fin h × Fin b × Fin b) : Fin 3 → Fin b :=
    ![Fin.castLE hb x.1,x.2.1,x.2.2]
  have inj : Injective w := by
    intro i j e
    have r : Fin.castLE hb i.1 = Fin.castLE hb j.1 := congrFun e 0
    have e' := congrArg Fin.val r
    exact Prod.ext (Fin.ext e') (Prod.ext (congrFun e 1) (congrFun e 2))
  obtain ⟨t,c⟩ := family_ok (f := f) inj
  let g (i : Fin h) := f (0,Fin.castLE hb i)
  refine ⟨family f w,t,?_,univ.image g,card_image_le.trans ?_,?_⟩
  · simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using c
  · rw [card_univ,Fintype.card_fin]
  · intro e he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    exact ⟨g x.1,mem_image_of_mem _ (mem_univ _),edge_get.mpr rfl⟩

theorem star_in_block {b : ℕ} {F : System (Fin n)} (v : Fin n) (p : Equiv.Perm (Fin n))
    {f : Fin 3 × (Fin b × Fin a) ↪ Fin n} (hp : ∀ e ∈ F, e.map p.toEmbedding ∈ family f block)
    (center : ∀ e ∈ F, v ∈ e) : F.card ≤ (3*a)^2 := by
  obtain ⟨U,c,h⟩ := confined p center hp
  rw [Fintype.card_fin] at c
  have sub : F ⊆ (U.powersetCard 3).filter fun e => {v} ⊆ e := by
    intro e he
    have t : e.card = 3 := by
      have y := (family_ok (f := f) block_inj).1 _ (hp e he)
      simpa only [card_map] using y
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨h _ he,t⟩,singleton_subset_iff.mpr (center e he)⟩
  have g : ((U.powersetCard 3).filter fun e => {v} ⊆ e).card ≤ U.card^2 :=
    centered_small (v := v)
  exact (card_le_card sub).trans (g.trans (Nat.pow_le_pow_left c 2))

end Examples
end
end Ulam
