import StarElevenBase

/-!
# The triple shadow and the neighbourhood of a point

All pairs in the link of a point lie on its neighbours. Opposite
each four-clique at that point is a distinct triple on those neighbours.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)}
    {V : Finset A} {x : A}

theorem Setup.host_uniform (setup : Setup E H V) : Uniform H 3 := by
  rw [setup.shadow]
  intro T ht
  obtain ⟨_, _, mem⟩ := mem_biUnion.mp ht
  exact (mem_powersetCard.mp mem).2

theorem Setup.host_inside (setup : Setup E H V) : ∀ T ∈ H, T ⊆ V := by
  rw [setup.shadow]
  intro T ht
  obtain ⟨F, hf, mem⟩ := mem_biUnion.mp ht
  exact (mem_powersetCard.mp mem).1.trans (setup.inside F hf)

theorem Setup.host_nbr (setup : Setup E H V) {T : Finset A} (ht : T ∈ H) (hx : x ∈ T) :
    T ⊆ insert x (nbr E x) := by
  rw [setup.shadow] at ht
  obtain ⟨F, hf, mem⟩ := mem_biUnion.mp ht
  have sub := (mem_powersetCard.mp mem).1
  intro y hy
  by_cases h : y = x
  · exact mem_insert.mpr (Or.inl h)
  exact mem_insert_of_mem (mem_nbr.mpr ⟨h, F, hf, sub hx, sub hy⟩)

end Stars.Eleven
