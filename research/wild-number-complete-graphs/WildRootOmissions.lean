import WildRootDefs

/-! # The omitted vertices of supported triples on four points -/

namespace WildFour.Factorization.Rooted
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] (F : Factorization V C) (z : V)

/-- Each supported face is specified by the vertex it omits. -/
theorem omitted_card {Q : Finset V} (size : Q.card = 4) :
    (Q.filter fun x => 0 < wt F z (Q.erase x)).card = (faces F z Q).card := by
  refine card_bij (fun x _ => Q.erase x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨xq, pos⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset _ _,
      by rw [card_erase_of_mem xq, size]⟩, pos⟩
  · intro x hx y _ eq
    by_contra ne
    have h := mem_erase.mpr ⟨ne, (mem_filter.mp hx).1⟩
    exact notMem_erase x Q (eq.symm ▸ h)
  intro T ht
  obtain ⟨h, pos⟩ := mem_filter.mp ht
  obtain ⟨sub, card⟩ := mem_powersetCard.mp h
  obtain ⟨x, eq⟩ := card_eq_one.mp
    (show (Q \ T).card = 1 by rw [card_sdiff_of_subset sub, size, card])
  have xq := (mem_sdiff.mp (show x ∈ Q \ T by rw [eq]; exact mem_singleton_self _)).1
  have erase : Q.erase x = T := by
    rw [← sdiff_singleton_eq_erase, ← eq, Finset.sdiff_sdiff_eq_self sub]
  exact ⟨x, mem_filter.mpr ⟨xq, by rwa [erase]⟩, erase⟩

end WildFour.Factorization.Rooted
