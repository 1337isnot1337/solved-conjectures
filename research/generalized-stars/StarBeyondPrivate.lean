import StarBeyondDefs

/-!
# A small subfamily with too many outside vertices

In a minimal cover of more than l points outside X, each member contains
a private point outside X. Deleting one member bounds the size of every
remaining member by reserving a point for each of the others.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E : Finset (Finset A)} {X : Finset A} {l : ℕ}

/-- A large union has a witness in which the number of members limits
how far any one member extends outside X. -/
theorem private_cover (small : ∀ Y ∈ E, (Y \ X).card ≤ l)
    (large : l < (E.biUnion id \ X).card) :
    ∃ S ⊆ E, l < (S.biUnion id \ X).card ∧
      ∀ Y ∈ S, (Y \ X).card + S.card ≤ l+2 := by
  let candidates := E.powerset.filter fun F => l < (F.biUnion id \ X).card
  have he : E ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr (fun _ h => h), large⟩
  obtain ⟨S, hs, minimal⟩ := exists_min_image candidates card ⟨E, he⟩
  obtain ⟨hse, big⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hse
  have drop (B) (hb : B ∈ S) : ((S.erase B).biUnion id \ X).card ≤ l := by
    by_contra! h
    exact (card_erase_lt_of_mem hb).not_ge (minimal (S.erase B)
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset B S).trans sub), h⟩))
  have priv (B) (hb : B ∈ S) : ∃ x ∈ B \ X, ∀ C ∈ S, x ∈ C → C = B := by
    obtain ⟨x, hx, lost⟩ := exists_mem_notMem_of_card_lt_card ((drop B hb).trans_lt big)
    obtain ⟨hu, out⟩ := mem_sdiff.mp hx
    have only (C) (hc : C ∈ S) (hxc : x ∈ C) : C = B := by
      by_contra ne
      exact lost (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨C, mem_erase.mpr ⟨ne, hc⟩, hxc⟩, out⟩)
    obtain ⟨C, hc, hxc⟩ := mem_biUnion.mp hu
    exact ⟨x, mem_sdiff.mpr ⟨only C hc hxc ▸ (show x ∈ C from hxc), out⟩, only⟩
  refine ⟨S, sub, big, ?_⟩
  intro Y hy
  by_cases few : S.card ≤ 2
  · have := small Y (sub hy)
    omega
  obtain ⟨Z, hz, hzy⟩ := exists_mem_ne (by omega : 1 < S.card) Y
  have hy' := mem_erase.mpr ⟨hzy.symm, hy⟩
  let U := (S.erase Z).biUnion id \ X
  have inside : Y \ X ⊆ U := by
    intro x hx
    obtain ⟨hxy, out⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨Y, hy', hxy⟩, out⟩
  -- Distinct members other than Y and Z contribute distinct points outside Y.
  obtain ⟨a, _⟩ := priv Y hy
  have : Nonempty A := ⟨a⟩
  choose! f hf only using priv
  have count : ((S.erase Z).erase Y).card ≤ (U \ (Y \ X)).card := by
    apply card_le_card_of_injOn f
    · intro B hb
      obtain ⟨ne, hb'⟩ := mem_erase.mp hb
      have hbs := mem_of_mem_erase hb'
      obtain ⟨hfb, out⟩ := mem_sdiff.mp (hf B hbs)
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨B, hb', hfb⟩, out⟩, ?_⟩
      exact fun h => ne (only B hbs Y hy (mem_sdiff.mp h).1).symm
    · intro B hb C hc eq
      have hbs := mem_of_mem_erase (mem_of_mem_erase hb)
      have hcs := mem_of_mem_erase (mem_of_mem_erase hc)
      exact only C hcs B hbs (eq ▸ (mem_sdiff.mp (hf B hbs)).1)
  rw [card_erase_of_mem hy', card_erase_of_mem hz] at count
  have := card_sdiff_add_card_eq_card inside
  have bound : U.card ≤ l := drop Z hz
  omega

end Stars
