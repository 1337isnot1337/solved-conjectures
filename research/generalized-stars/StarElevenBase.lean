import StarElevenDefs

/-! # The four-set family, its neighbourhoods and the two complete five-sets -/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)} {V : Finset A} {x y : A}

/-- Points belonging to just one of the two five-sets. -/
def rim (L R : Finset A) := (L ∪ R) \ (L ∩ R)

/-- Members lying in neither of the two five-sets. -/
def extra (E : Finset (Finset A)) (L R : Finset A) :=
  E.filter fun F => ¬ F ⊆ L ∧ ¬ F ⊆ R

theorem Setup.sub [Fintype A] (s : Setup E H V) : E ⊆ cliques H 2 4 := by
  intro F hf
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, s.uniform F hf⟩, ?_⟩
  rw [s.shadow]
  exact subset_biUnion_of_mem (powersetCard 3) hf

theorem Setup.cap (s : Setup E H V) (x : A) : linkDegree H {x} ≤ 11 :=
  s.degree _ (card_singleton x)

theorem mem_nbr : y ∈ nbr E x ↔ y ≠ x ∧ ∃ F ∈ E, x ∈ F ∧ y ∈ F := by
  constructor
  · intro h
    obtain ⟨T, ht, yt⟩ := mem_biUnion.mp h
    obtain ⟨F, hf, rfl⟩ := mem_image.mp ht
    obtain ⟨mem, xf⟩ := mem_filter.mp hf
    obtain ⟨yf, out⟩ := mem_sdiff.mp yt
    exact ⟨fun e => out (mem_singleton.mpr e), F, mem, singleton_subset_iff.mp xf, yf⟩
  rintro ⟨ne, F, hf, xf, yf⟩
  refine mem_biUnion.mpr ⟨F \ {x}, mem_image.mpr
    ⟨F, mem_filter.mpr ⟨hf, singleton_subset_iff.mpr xf⟩, rfl⟩, ?_⟩
  exact mem_sdiff.mpr ⟨yf, fun h => ne (mem_singleton.mp h)⟩

theorem Setup.nbr_subset (s : Setup E H V) (x : A) : nbr E x ⊆ V := by
  intro y h
  obtain ⟨_, F, hf, _, yf⟩ := mem_nbr.mp h
  exact s.inside F hf yf

end Stars.Eleven
