import WildRootCentreCount

/-!
# How many centres can a group have?

Only triples on the four leaves can be missing. A point is a centre
exactly when it lies outside every missing triple. One missing triple
leaves two centres. Two distinct missing triples cover all four leaves.
-/

namespace WildFour.Factorization.Rooted
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
    (F : Factorization V C) (z : V) {G : Finset V} {x y : V}

/-- Of the four triples remaining after deleting one leaf, only the
triple opposite the centre can be absent. -/
theorem centre_faces (hg : G ∈ (pool z).powersetCard 5)
    (hx : x ∈ centres F z G) (hy : y ∈ G.erase x) :
    (faces F z (G.erase y)).card =
      3 + (if 0 < wt F z ((G.erase x).erase y) then 1 else 0) := by
  let B := G.erase y
  let A := B.erase x
  have four : B.card = 4 := by
    rw [show B = G.erase y from rfl, card_erase_of_mem (mem_of_mem_erase hy),
      (mem_powersetCard.mp hg).2]
  have xb : x ∈ B := mem_erase.mpr ⟨(mem_erase.mp hy).1.symm, (mem_filter.mp hx).1⟩
  have three : A.card = 3 := by unfold A; rw [card_erase_of_mem xb, four]
  have top : A ∈ B.powersetCard 3 := mem_powersetCard.mpr ⟨erase_subset .., three⟩
  have pos (T) (ht : T ∈ B.powersetCard 3) (ne : T ≠ A) : 0 < wt F z T := by
    refine ((mem_centre_iff F z hg).mp hx).2 _ (powersetCard_mono (erase_subset ..) ht) ?_
    by_contra out
    obtain ⟨sub, size⟩ := mem_powersetCard.mp ht
    exact ne (eq_of_subset_of_card_le (subset_erase.mpr ⟨sub, out⟩) (by omega))
  rw [erase_right_comm]
  change (faces F z B).card = 3 + (if 0 < wt F z A then 1 else 0)
  by_cases ha : 0 < wt F z A
  · have all : faces F z B = B.powersetCard 3 := by
      apply filter_true_of_mem
      intro T ht
      exact Classical.byCases (fun e : T = A => e.symm ▸ ha) (pos T ht)
    rw [all, card_powersetCard, four, ite_eq_left ha]
    decide
  have rest : faces F z B = (B.powersetCard 3).erase A := by
    ext T
    rw [faces, mem_filter, mem_erase]
    exact ⟨fun h => ⟨fun e => ha (e ▸ h.2), h.1⟩, fun h => ⟨h.2, pos T h.2 h.1⟩⟩
  rw [rest, card_erase_of_mem top, card_powersetCard, four, ite_eq_right ha]
  decide

private theorem missing_cover (hg : G ∈ (pool z).powersetCard 5)
    (hx : x ∈ centres F z G) :
    centres F z G = G \ (((G.erase x).powersetCard 3 \ faces F z (G.erase x)).biUnion id) := by
  ext a
  rw [mem_centre_iff F z hg, mem_sdiff, mem_biUnion]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro all ⟨T, ht, at'⟩
    obtain ⟨inc, no⟩ := mem_sdiff.mp ht
    exact no (mem_filter.mpr ⟨inc, all T (powersetCard_mono (erase_subset ..) inc) at'⟩)
  intro out T ht at'
  by_cases hit : x ∈ T
  · exact ((mem_centre_iff F z hg).mp hx).2 T ht hit
  obtain ⟨sub, size⟩ := mem_powersetCard.mp ht
  by_contra no
  exact out ⟨T, mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_erase.mpr ⟨sub, hit⟩,
    size⟩, fun h => no (mem_filter.mp h).2⟩, at'⟩

theorem centre_cases (hg : G ∈ (pool z).powersetCard 5) (hx : x ∈ centres F z G) :
    let n := (centres F z G).card
    let i := (faces F z (G.erase x)).card
    (i ≤ 2 ∧ n = 1) ∨ (i = 3 ∧ n = 2) ∨ (i = 4 ∧ n = 5) := by
  let B := G.erase x
  let D := B.powersetCard 3 \ faces F z B
  have size := (mem_powersetCard.mp hg).2
  have four : B.card = 4 := by unfold B; rw [card_erase_of_mem (mem_filter.mp hx).1, size]
  have total : D.card + (faces F z B).card = 4 := by
    unfold D
    rw [card_sdiff_add_card_eq_card (show faces F z B ⊆ B.powersetCard 3 from filter_subset ..),
      card_powersetCard, four]
    decide
  have mem (T) (ht : T ∈ D) : T ⊆ B ∧ T.card = 3 :=
    mem_powersetCard.mp (mem_sdiff.mp ht).1
  have sub : D.biUnion id ⊆ B := biUnion_subset_iff_forall_subset.mpr fun T h => (mem T h).1
  have count : (centres F z G).card + (D.biUnion id).card = 5 := by
    rw [missing_cover F z hg hx]
    exact (card_sdiff_add_card_eq_card (sub.trans (erase_subset ..))).trans size
  dsimp only
  change D.card + (faces F z (G.erase x)).card = 4 at total
  by_cases zero : D.card = 0
  · have n : (D.biUnion id).card = 0 := by simp [card_eq_zero.mp zero]
    omega
  by_cases one : D.card = 1
  · obtain ⟨T, eq⟩ := card_eq_one.mp one
    have n : (D.biUnion id).card = 3 := by
      have := (mem T (by rw [eq]; exact mem_singleton_self _)).2
      simpa [eq] using this
    omega
  obtain ⟨T, ht, U, hu, ne⟩ := one_lt_card.mp (show 1 < D.card by omega)
  have large : 4 ≤ (D.biUnion id).card := by
    by_contra! small
    have same (A) (ha : A ∈ D) : A = D.biUnion id :=
      eq_of_subset_of_card_le (subset_biUnion_of_mem id ha)
        (by rw [(mem A ha).2]; omega)
    exact ne ((same T ht).trans (same U hu).symm)
  have := (card_le_card sub).trans_eq four
  omega

end WildFour.Factorization.Rooted
