import StarTenDefs
import StarTenTriangles

/-!
# Seven four-cliques force a dense six-set

Remove the common point x. Each pair in the remaining triples extends
with x to a distinct host triple. The triangle support lemma places
all these pairs on five points. On adjoining x we can count the two
disjoint families of host triples inside the resulting six-set.
-/

namespace Stars.Ten
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A] {E H : Finset (Finset A)}
    {V : Finset A} {x : A}

/-- At most four of the twenty triples on the six points are missing. -/
theorem dense_six (inside : E ⊆ cliques H 2 4) (sub : ∀ Y ∈ E, Y ⊆ V)
    (degree : linkDegree H {x} ≤ 10) (many : 7 ≤ linkDegree E {x}) :
    ∃ X ⊆ V, X.card = 6 ∧ (missingInside H X 3).card ≤ 4 := by
  let F := linkFamily E {x}
  let G := F.biUnion (powersetCard 2)
  let S := F.biUnion id
  have data (Y) (hy : Y ∈ F) : x ∉ Y ∧ insert x Y ∈ E := by
    obtain ⟨Z, hz, rfl⟩ := mem_image.mp hy
    obtain ⟨mem, hit⟩ := mem_filter.mp hz
    rw [sdiff_singleton_eq_erase, insert_erase (singleton_subset_iff.mp hit)]
    exact ⟨notMem_erase _ _, mem⟩
  have u : Uniform F 3 :=
    KK.link_uniform (fun Y hy => cliques_uniform _ _ _ Y (inside hy)) x
  have rich : 7 ≤ F.card := many.trans_eq (linkFamily_card E {x}).symm
  have hit (P) (hp : P ∈ G) : x ∉ P ∧ insert x P ∈ H ∧ P ⊆ S ∧ P.card = 2 := by
    obtain ⟨Y, hy, py⟩ := mem_biUnion.mp hp
    obtain ⟨inc, size⟩ := mem_powersetCard.mp py
    obtain ⟨out, mem⟩ := data Y hy
    have xp : x ∉ P := fun h => out (inc h)
    refine ⟨xp, (mem_filter.mp (inside mem)).2 (mem_powersetCard.mpr ?_),
      inc.trans (subset_biUnion_of_mem id hy), size⟩
    exact ⟨insert_subset_insert x inc, by rw [card_insert_of_notMem xp, size]⟩
  have inj : Set.InjOn (insert x) (↑G : Set (Finset A)) := by
    intro P hp Q hq eq
    simpa only [erase_insert (hit P hp).1, erase_insert (hit Q hq).1] using
      congrArg (fun R : Finset A => R.erase x) eq
  have small : G.card ≤ 10 := by
    apply le_trans _ degree
    refine card_le_card_of_injOn (insert x) ?_ inj
    exact fun P hp => mem_filter.mpr ⟨(hit P hp).2.1, singleton_subset_iff.mpr (mem_insert_self ..)⟩
  obtain ⟨five, nine⟩ := triangle_support u rich small
  change S.card = 5 at five
  change 9 ≤ G.card at nine
  have out : x ∉ S := by
    intro hx
    obtain ⟨Y, hy, xy⟩ := mem_biUnion.mp hx
    exact (data Y hy).1 xy
  let X := insert x S
  have six : X.card = 6 := by simp [X, out, five]
  have inc : X ⊆ V := by
    obtain ⟨Z, hz⟩ := card_pos.mp (show 0 < F.card by omega)
    refine insert_subset (sub _ (data Z hz).2 (mem_insert_self ..)) ?_
    intro z h
    obtain ⟨Y, hy, zy⟩ := mem_biUnion.mp h
    exact sub _ (data Y hy).2 (mem_insert_of_mem zy)
  have dis : Disjoint F (G.image (insert x)) := by
    refine disjoint_left.mpr ?_
    intro Y hy h
    obtain ⟨P, _, rfl⟩ := mem_image.mp h
    exact (data _ hy).1 (mem_insert_self ..)
  have both : F ∪ G.image (insert x) ⊆ powersetCard 3 X ∩ H := by
    refine union_subset ?_ ?_
    · intro Y hy
      have subY : Y ⊆ S := subset_biUnion_of_mem id hy
      exact mem_inter.mpr ⟨mem_powersetCard.mpr ⟨subY.trans (subset_insert _ _), u Y hy⟩,
        (mem_filter.mp (inside (data Y hy).2)).2
          (mem_powersetCard.mpr ⟨subset_insert _ _, u Y hy⟩)⟩
    intro Y hy
    obtain ⟨P, hp, rfl⟩ := mem_image.mp hy
    obtain ⟨xp, mem, ps, size⟩ := hit P hp
    exact mem_inter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset_insert x ps, by rw [card_insert_of_notMem xp, size]⟩, mem⟩
  have count := card_le_card both
  rw [card_union_of_disjoint dis, card_image_of_injOn inj] at count
  have all := card_sdiff_add_card_inter (powersetCard 3 X) H
  rw [card_powersetCard, six, show Nat.choose 6 3 = 20 by decide] at all
  exact ⟨X, inc, six, by unfold missingInside; omega⟩

end Stars.Ten
