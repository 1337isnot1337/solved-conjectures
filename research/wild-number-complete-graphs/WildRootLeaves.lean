import WildRootCycle

/-!
# Four-sets with all rooted faces in a group

Deleting a leaf gives four supported faces precisely when the other
three leaves form a supported triple. In a full group every point
can be deleted and a centre still remains.
-/

namespace WildFour.Factorization.Rooted
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
    (F : Factorization V C) (z : V) {G : Finset V} {x : V}

omit [Fintype V] in
private theorem erase_inj {A : Finset V} (sub : A ⊆ G) :
    Set.InjOn (fun y => G.erase y) ↑A := by
  intro a ha b _ eq
  by_contra ne
  change G.erase a = G.erase b at eq
  exact notMem_erase a G (eq.symm ▸ mem_erase.mpr ⟨ne, sub ha⟩)

theorem all_leaves (hg : G ∈ (pool z).powersetCard 5) (hx : x ∈ centres F z G) :
    (faces F z (G.erase x)).card ≤
      ((G.powersetCard 4).filter fun Q =>
        ¬ Disjoint Q (centres F z G) ∧ (faces F z Q).card = 4).card := by
  have xg := (mem_filter.mp hx).1
  have size := (mem_powersetCard.mp hg).2
  have four : (G.erase x).card = 4 := by rw [card_erase_of_mem xg, size]
  rw [← omitted_card F z four]
  refine card_le_card_of_injOn (fun y => G.erase y) ?_
    (erase_inj ((filter_subset _ _).trans (erase_subset ..)))
  intro y hy
  obtain ⟨yx, pos⟩ := mem_filter.mp hy
  obtain ⟨ne, yg⟩ := mem_erase.mp yx
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset _ _,
    by rw [card_erase_of_mem yg, size]⟩,
    not_disjoint_iff.mpr ⟨x, mem_erase.mpr ⟨ne.symm, xg⟩, hx⟩, ?_⟩
  rw [centre_faces F z hg hx yx, ite_eq_left pos]

theorem heavy_leaves (hg : G ∈ (pool z).powersetCard 5) (two : 2 ≤ (centres F z G).card) :
    (centres F z G).card ≤
      ((G.powersetCard 4).filter fun Q =>
        ¬ Disjoint Q (centres F z G) ∧ (faces F z Q).card = 4).card := by
  by_cases full : (centres F z G).card = 5
  · refine card_le_card_of_injOn (fun y => G.erase y) ?_ (erase_inj (filter_subset _ _))
    intro y hy
    have yg := (mem_filter.mp hy).1
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < ((centres F z G).erase y).card by
      rw [card_erase_of_mem hy, full]; decide)
    obtain ⟨ne, cx⟩ := mem_erase.mp hx
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset _ _,
      by rw [card_erase_of_mem yg, (mem_powersetCard.mp hg).2]⟩,
      not_disjoint_iff.mpr ⟨x, mem_erase.mpr ⟨ne, (mem_filter.mp cx).1⟩, cx⟩, ?_⟩
    change (faces F z (G.erase y)).card = 4
    have cases := centre_cases F z hg hy
    dsimp only at cases
    omega
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (centres F z G).card by omega)
  have cases := centre_cases F z hg hx
  dsimp only at cases
  exact le_trans (by omega) (all_leaves F z hg hx)

end WildFour.Factorization.Rooted
