import StarElevenBase

/-!
# Common neighbours on ten points

Two adjacent points share a four-set. For two nonadjacent points,
both neighbourhoods lie in the other eight points.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)} {V : Finset A} {p q : A}

theorem common_nbr (setup : Setup E H V) (size : V.card = 10) (pV : p ∈ V) (qV : q ∈ V)
    (ne : p ≠ q) (pn : 5 ≤ (nbr E p).card) (qn : 5 ≤ (nbr E q).card) :
    ∃ u ∈ V, p ∈ nbr E u ∧ q ∈ nbr E u := by
  have sym {a b : A} (h : a ∈ nbr E b) : b ∈ nbr E a := by
    obtain ⟨ab, F, hf, bf, af⟩ := mem_nbr.mp h
    exact mem_nbr.mpr ⟨ab.symm, F, hf, af, bf⟩
  by_cases adj : q ∈ nbr E p
  · obtain ⟨_, F, hf, pf, qf⟩ := mem_nbr.mp adj
    have sub : ({p, q} : Finset A) ⊆ F := insert_subset pf (singleton_subset_iff.mpr qf)
    have pos : 0 < (F \ {p, q}).card := by
      rw [card_sdiff_of_subset sub, setup.uniform F hf, card_pair ne]
      decide
    obtain ⟨u, hu⟩ := card_pos.mp pos
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hu
    exact ⟨u, setup.inside F hf hu.1, mem_nbr.mpr ⟨Ne.symm hu.2.1, F, hf, hu.1, pf⟩,
      mem_nbr.mpr ⟨Ne.symm hu.2.2, F, hf, hu.1, qf⟩⟩
  have sub : ({p, q} : Finset A) ⊆ V := insert_subset pV (singleton_subset_iff.mpr qV)
  have inc : nbr E p ∪ nbr E q ⊆ V \ {p, q} := by
    intro u hu
    refine mem_sdiff.mpr ⟨union_subset (setup.nbr_subset p) (setup.nbr_subset q) hu, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl)
    · exact (mem_union.mp hu).elim (fun h => (mem_nbr.mp h).1 rfl) (fun h => adj (sym h))
    · exact (mem_union.mp hu).elim adj (fun h => (mem_nbr.mp h).1 rfl)
  have count := card_le_card inc
  rw [card_sdiff_of_subset sub, size, card_pair ne] at count
  have all := card_union_add_card_inter (nbr E p) (nbr E q)
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (nbr E p ∩ nbr E q).card by omega)
  obtain ⟨up, uq⟩ := mem_inter.mp hu
  exact ⟨u, setup.nbr_subset p up, sym up, sym uq⟩

end Stars.Eleven
