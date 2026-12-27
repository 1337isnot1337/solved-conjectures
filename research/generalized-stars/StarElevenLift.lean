import StarElevenDefs

/-!
# Lifting complete parts of a link

Taking the two-shadow of the link at a vertex commutes with taking the
link of the three-shadow. A complete family of triples on four link
vertices gives all ten host triples on adjoining the vertex.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)} {V : Finset A} {x : A}

private theorem in_link {T : Finset A} :
    T ∈ linkFamily E {x} ↔ x ∉ T ∧ insert x T ∈ E := by
  constructor
  · intro h
    obtain ⟨Y, hy, rfl⟩ := mem_image.mp h
    obtain ⟨mem, hit⟩ := mem_filter.mp hy
    rw [sdiff_singleton_eq_erase, insert_erase (singleton_subset_iff.mp hit)]
    exact ⟨notMem_erase _ _, mem⟩
  rintro ⟨out, mem⟩
  exact mem_image.mpr ⟨insert x T, mem_filter.mpr
    ⟨mem, singleton_subset_iff.mpr (mem_insert_self ..)⟩,
    by rw [sdiff_singleton_eq_erase, erase_insert out]⟩

theorem setup_graph (s : Setup E H V) (x : A) :
    Uniform (linkFamily E {x}) 3 ∧
      (linkFamily E {x}).biUnion (powersetCard 2) = linkFamily H {x} := by
  refine ⟨KK.link_uniform s.uniform x, ?_⟩
  ext P
  rw [mem_biUnion, in_link, s.shadow, mem_biUnion]
  constructor
  · rintro ⟨T, ht, hp⟩
    obtain ⟨out, mem⟩ := in_link.mp ht
    obtain ⟨sub, size⟩ := mem_powersetCard.mp hp
    have xp : x ∉ P := fun h => out (sub h)
    exact ⟨xp, _, mem, mem_powersetCard.mpr
      ⟨insert_subset_insert x sub, by rw [card_insert_of_notMem xp, size]⟩⟩
  rintro ⟨out, Y, hy, hp⟩
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hp
  obtain ⟨xy, py⟩ := insert_subset_iff.mp sub
  rw [card_insert_of_notMem out] at size
  exact ⟨Y.erase x, in_link.mpr ⟨notMem_erase _ _, by rwa [insert_erase xy]⟩,
    mem_powersetCard.mpr ⟨subset_erase.mpr ⟨py, out⟩, by omega⟩⟩

private theorem lift_side (s : Setup E H V) {L : Finset A} (four : L.card = 4)
    (complete : powersetCard 3 L ⊆ linkFamily E {x}) :
    x ∉ L ∧ insert x L ⊆ V ∧ powersetCard 3 (insert x L) ⊆ H := by
  have extend {P : Finset A} (sub : P ⊆ L) (small : P.card ≤ 3) :
      ∃ T, P ⊆ T ∧ x ∉ T ∧ insert x T ∈ E := by
    obtain ⟨T, pt, tl, size⟩ := exists_subsuperset_card_eq sub small (by omega)
    exact ⟨T, pt, in_link.mp (complete (mem_powersetCard.mpr ⟨tl, size⟩))⟩
  have point (y : A) (hy : y ∈ L) : y ≠ x ∧ y ∈ V := by
    obtain ⟨T, h, out, mem⟩ := extend (singleton_subset_iff.mpr hy) (by simp)
    have yt := singleton_subset_iff.mp h
    exact ⟨fun e => out (e ▸ yt), s.inside _ mem (mem_insert_of_mem yt)⟩
  obtain ⟨_, _, _, mem⟩ := extend (empty_subset L) (by simp)
  refine ⟨fun h => (point x h).1 rfl, insert_subset (s.inside _ mem (mem_insert_self ..))
    (fun y hy => (point y hy).2), ?_⟩
  intro U hu
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hu
  obtain ⟨T, h, _, ht⟩ := extend (subset_insert_iff.mp sub)
    ((card_le_card (erase_subset _ _)).trans_eq size)
  rw [s.shadow]
  exact mem_biUnion.mpr ⟨_, ht, mem_powersetCard.mpr ⟨subset_insert_iff.mpr h, size⟩⟩

/-- Two complete four-sets in the link sharing a pair lift to complete
five-sets in the host sharing a triple. -/
theorem lift_group (s : Setup E H V) {L R : Finset A}
    (lc : L.card = 4) (rc : R.card = 4) (two : (L ∩ R).card = 2)
    (left : powersetCard 3 L ⊆ linkFamily E {x})
    (right : powersetCard 3 R ⊆ linkFamily E {x}) : ∃ L' R', Group H V L' R' := by
  obtain ⟨xl, sl, hl⟩ := lift_side s lc left
  obtain ⟨xr, sr, hr⟩ := lift_side s rc right
  refine ⟨insert x L, insert x R, sl, sr, ?_, ?_, ?_, hl, hr⟩
  · rw [card_insert_of_notMem xl, lc]
  · rw [card_insert_of_notMem xr, rc]
  · rw [← insert_inter_distrib, card_insert_of_notMem (fun h => xl (mem_inter.mp h).1), two]

/-- Distinct complete four-sets on a six-point support share a pair.
If they shared a triple, their union would contain seven triples of the
family on only five points. -/
theorem block_inter {F : Finset (Finset A)} {L R : Finset A}
    (six : (F.biUnion id).card = 6)
    (sparse : ∀ W : Finset A, W.card = 5 → (F.filter (· ⊆ W)).card ≤ 6)
    (lc : L.card = 4) (rc : R.card = 4) (ne : L ≠ R)
    (left : powersetCard 3 L ⊆ F) (right : powersetCard 3 R ⊆ F) :
    (L ∩ R).card = 2 := by
  have support (B : Finset A) (four : B.card = 4) (sub : powersetCard 3 B ⊆ F) :
      B ⊆ F.biUnion id := by
    intro y hy
    obtain ⟨T, yt, tb, size⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hy)
      (show ({y} : Finset A).card ≤ 3 by simp) (by omega)
    exact mem_biUnion.mpr ⟨T, sub (mem_powersetCard.mpr ⟨tb, size⟩), singleton_subset_iff.mp yt⟩
  have bound := card_le_card (union_subset (support L lc left) (support R rc right))
  have sum := card_union_add_card_inter L R
  have atMost := pair_small lc rc ne
  by_contra fail
  have inter : (L ∩ R).card = 3 := by omega
  have sub : powersetCard 3 L ∪ powersetCard 3 R ⊆ F.filter (· ⊆ L ∪ R) := by
    intro T ht
    rcases mem_union.mp ht with a | b
    · exact mem_filter.mpr ⟨left a, (mem_powersetCard.mp a).1.trans subset_union_left⟩
    · exact mem_filter.mpr ⟨right b, (mem_powersetCard.mp b).1.trans subset_union_right⟩
  have count := (card_le_card sub).trans (sparse _ (by omega))
  rw [card_union, ← powersetCard_inter, card_powersetCard, card_powersetCard,
    card_powersetCard, lc, rc, inter] at count
  exact (by decide : ¬ (Nat.choose 4 3 + Nat.choose 4 3 - Nat.choose 3 3 ≤ 6)) count

end Stars.Eleven
