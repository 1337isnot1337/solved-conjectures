import WildSix

/-!
# From five triples to ten wild edges

Complete the matchings by the root. A partition is spoiled if the
union of two of its six blocks is closed in a colour. We construct
the ten wild edges and check the cut condition for a partition that
survives every colour.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] {z : V} {P : Finset (Finset V)}

/-- The root is a separate singleton. P contains only the five triples. -/
structure FiveTriples (z : V) (P : Finset (Finset V)) : Prop where
  number : P.card = 5
  three : ∀ T ∈ P, T.card = 3
  avoid : ∀ T ∈ P, z ∉ T
  separate : ∀ T ∈ P, ∀ U ∈ P, T ≠ U → Disjoint T U
  cover : ∀ x, x ≠ z → ∃ T ∈ P, x ∈ T

variable (F : Factorization V C)

/-- A closed union of the root and one triple, or of two triples. -/
def Spoiled (z : V) (P : Finset (Finset V)) (c : C) : Prop :=
  (∃ T ∈ P, F.ends (insert z T) c = insert z T) ∨
    ∃ T ∈ P, ∃ U ∈ P, T ≠ U ∧ F.ends (T ∪ U) c = T ∪ U

def Surviving (z : V) (P : Finset (Finset V)) : Prop :=
  FiveTriples z P ∧ ∀ c, ¬ F.Spoiled z P c

namespace FiveTriples

/-- Choose a centre in each nonempty block. -/
private noncomputable def hub (z : V) (T : Finset V) : V := by
  classical
  exact if h : T.Nonempty then Classical.choose h else z

private noncomputable def tree (z : V) (T : Finset V) : Finset (Finset V) :=
  (T.erase (hub z T)).image (fun x => {hub z T, x})

variable (h : FiveTriples z P) {T : Finset V}
include h

omit [DecidableEq V] in
private theorem centre (ht : T ∈ P) : hub z T ∈ T := by
  have pos := card_pos.mp (show 0 < T.card by rw [h.three T ht]; decide)
  simp only [hub, dite_eq_left pos]
  exact Classical.choose_spec pos

private theorem tree_size (ht : T ∈ P) : (tree z T).card = 2 := by
  unfold tree
  rw [card_image_of_injOn, card_erase_of_mem (h.centre ht), h.three T ht]
  intro x hx y _ eq
  change ({hub z T, x} : Finset V) = {hub z T, y} at eq
  have hx' : x ∈ ({hub z T, y} : Finset V) := eq ▸ (show x ∈ ({hub z T, x} : Finset V) by simp)
  exact mem_singleton.mp ((mem_insert.mp hx').resolve_left (mem_erase.mp hx).1)

private theorem tree_edge (ht : T ∈ P) {e : Finset V} (he : e ∈ tree z T) :
    e.card = 2 ∧ e ⊆ T := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp he
  obtain ⟨ne, inside⟩ := mem_erase.mp hx
  exact ⟨card_pair ne.symm, insert_subset (h.centre ht) (singleton_subset_iff.mpr inside)⟩

private theorem wild_edges :
    (P.biUnion (tree z)).card = 10 ∧
      ∀ e ∈ P.biUnion (tree z), e.card = 2 ∧ z ∉ e := by
  constructor
  · have dis : (P : Set (Finset V)).PairwiseDisjoint (tree z) := by
      intro T ht U hu ne
      apply disjoint_left.mpr
      intro e he hf
      obtain ⟨size, sub⟩ := h.tree_edge ht he
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < e.card by omega)
      exact disjoint_left.mp (h.separate T ht U hu ne) (sub hx) ((h.tree_edge hu hf).2 hx)
    rw [card_biUnion dis, sum_const_nat (fun _ ht => h.tree_size ht), h.number]
  intro e he
  obtain ⟨T, ht, inTree⟩ := mem_biUnion.mp he
  obtain ⟨size, sub⟩ := h.tree_edge ht inTree
  exact ⟨size, fun hz => h.avoid T ht (sub hz)⟩

/-- A cut missing all tree edges respects the triples. -/
private theorem whole {S : Finset V}
    (nocut : ∀ x ∈ S, ∀ y ∉ S, y ≠ z → ({x,y} : Finset V) ∉ P.biUnion (tree z))
    (ht : T ∈ P) {x : V} (hx : x ∈ T) (hs : x ∈ S) : T ⊆ S := by
  have nz {y : V} (hy : y ∈ T) : y ≠ z := fun e => h.avoid T ht (e ▸ hy)
  have atHub : hub z T ∈ S := by
    by_contra out
    apply nocut x hs _ out (nz (h.centre ht))
    rw [pair_comm]
    exact mem_biUnion.mpr ⟨T, ht, mem_image.mpr
      ⟨x, mem_erase.mpr ⟨fun e => out (e ▸ hs), hx⟩, rfl⟩⟩
  intro y hy
  by_contra out
  apply nocut _ atHub y out (nz hy)
  exact mem_biUnion.mpr ⟨T, ht, mem_image.mpr
    ⟨y, mem_erase.mpr ⟨fun e => out (e.symm ▸ atHub), hy⟩, rfl⟩⟩

variable [Fintype V]

/-- An even nonempty proper union of closed triples has either two
or four triples. In the second case its complement is also closed. -/
private theorem spoiled_of_side (nv : Fintype.card V = 16) (c : C) {S : Finset V}
    (hz : z ∉ S) (nonempty : S.Nonempty)
    (closed : ∀ x ∈ S, F.mate c x ∈ S)
    (nocut : ∀ x ∈ S, ∀ y ∉ S, y ≠ z → ({x,y} : Finset V) ∉ P.biUnion (tree z)) :
    F.Spoiled z P c := by
  let D := P.filter (· ⊆ S)
  have sub : D ⊆ P := filter_subset _ _
  have cover : D.biUnion id = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨T, ht, inside⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp ht).2 inside
    intro hx
    obtain ⟨T, ht, inside⟩ := h.cover x (fun e => hz (e ▸ hx))
    exact mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨ht, h.whole nocut ht inside hx⟩, inside⟩
  have dis : (D : Set (Finset V)).PairwiseDisjoint id :=
    fun T ht U hu ne => h.separate T (sub ht) U (sub hu) ne
  have size : S.card = D.card * 3 := by
    rw [← cover, card_biUnion dis]
    exact sum_const_nat (fun T ht => h.three T (sub ht))
  have eq : F.ends S c = S := filter_true_of_mem closed
  have even := F.endpoints_even S c
  rw [eq] at even
  have bound := card_le_card sub
  have number := h.number
  have pos := card_pos.mpr nonempty
  rcases (show D.card = 2 ∨ D.card = 4 by omega) with two | four
  · obtain ⟨T, U, ne, pair⟩ := card_eq_two.mp two
    rw [pair] at sub cover
    simp only [biUnion_insert, singleton_biUnion, id_eq] at cover
    exact Or.inr ⟨T, sub (by simp), U, sub (by simp), ne, by rw [cover, eq]⟩
  obtain ⟨T, ht⟩ := card_pos.mp (show 0 < (P \ D).card by
    rw [card_sdiff_of_subset sub, number, four]; decide)
  obtain ⟨hp, out⟩ := mem_sdiff.mp ht
  have inc : insert z T ⊆ Sᶜ := by
    refine insert_subset (mem_compl.mpr hz) ?_
    intro x hx
    exact mem_compl.mpr (fun hs => out (mem_filter.mpr ⟨hp, h.whole nocut hp hx hs⟩))
  have comp : insert z T = Sᶜ := eq_of_subset_of_card_le inc (by
    rw [card_insert_of_notMem (h.avoid T hp), h.three T hp, card_compl, nv, size, four])
  refine Or.inl ⟨T, hp, ?_⟩
  rw [comp]
  refine filter_true_of_mem fun x hx => mem_compl.mpr fun hm => ?_
  have hmem := closed _ hm
  rw [F.invol] at hmem
  exact mem_compl.mp hx hmem

end FiveTriples

variable [Fintype V]

/-- The closed-pair test implies the original cut formulation after the
root is deleted. Choose the side of the cut avoiding the mate of the root. -/
theorem winning_of_surviving (nv : Fintype.card V = 16) (good : F.Surviving z P) :
    F.Winning z := by
  obtain ⟨h, survives⟩ := good
  refine ⟨_, h.wild_edges.1, h.wild_edges.2, ?_⟩
  intro c A hz left right
  by_contra none
  have side : ∃ S : Finset V, z ∉ S ∧ S.Nonempty ∧ F.mate c z ∉ S ∧
      ∀ x ∈ S, ∀ y ∉ S, y ≠ z →
        ¬ (F.mate c x = y ∨ ({x,y} : Finset V) ∈ P.biUnion (FiveTriples.tree z)) := by
    by_cases m : F.mate c z ∈ A
    · refine ⟨univ.erase z \ A, by simp, right, fun hx => (mem_sdiff.mp hx).2 m, ?_⟩
      intro x hx y hy ne edge
      have ya : y ∈ A := by
        by_contra out
        exact hy (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne, mem_univ _⟩, out⟩)
      apply none
      refine ⟨y, ya, x, hx, ?_⟩
      rcases edge with rfl | tree
      · exact Or.inl (F.invol c x)
      · exact Or.inr (by rwa [pair_comm])
    refine ⟨A, hz, left, m, ?_⟩
    intro x hx y hy ne edge
    exact none ⟨x, hx, y, mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne, mem_univ _⟩, hy⟩, edge⟩
  obtain ⟨S, out, pos, mate, cut⟩ := side
  apply survives c
  apply h.spoiled_of_side F nv c out pos
  · intro x hx
    by_contra gone
    have ne : F.mate c x ≠ z := by
      intro eq
      apply mate
      rw [← eq, F.invol]
      exact hx
    exact cut _ hx _ gone ne (Or.inl rfl)
  exact fun _ hx _ hy ne edge => cut _ hx _ hy ne (Or.inr edge)

end WildFour.Factorization
