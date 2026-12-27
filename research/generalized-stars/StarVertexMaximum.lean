import StarCliques

/-!
# Maximum clique counts on prescribed vertex sets

Restrict the host edges to the given vertices. Permuting the whole
ambient type respects the degree condition and carries cliques to
cliques, so equal-sized vertex sets give the same maximum.
-/

namespace Stars
open Finset
open scoped Classical

variable {A : Type*} [DecidableEq A] [Fintype A] {V W : Finset A}

/-- Hosts have rank j+1 and vertex degrees at most D. When j+1 ≤ r,
every r-clique of such a host on V is itself contained in V. -/
noncomputable def vertexMax (V : Finset A) (j r D : ℕ) : ℕ :=
  (univ.filter fun H : Finset (Finset A) => Uniform H (j+1) ∧
    (∀ P : Finset A, P.card = 1 → linkDegree H P ≤ D) ∧
    (∀ T ∈ H, T ⊆ V)).sup fun H => (cliques H j r).card

theorem vertexMax_spec (V : Finset A) (j r D : ℕ) :
    IsGreatest {m : ℕ | ∃ H : Finset (Finset A), Uniform H (j+1) ∧
      (∀ P : Finset A, P.card = 1 → linkDegree H P ≤ D) ∧
      (∀ T ∈ H, T ⊆ V) ∧ (cliques H j r).card = m} (vertexMax V j r D) := by
  let hosts := univ.filter fun H : Finset (Finset A) => Uniform H (j+1) ∧
    (∀ P : Finset A, P.card = 1 → linkDegree H P ≤ D) ∧ (∀ T ∈ H, T ⊆ V)
  have empty : ∅ ∈ hosts := mem_filter.mpr ⟨mem_univ _, by simp [Uniform, linkDegree]⟩
  obtain ⟨H, h, eq⟩ := exists_mem_eq_sup hosts ⟨∅, empty⟩ fun G => (cliques G j r).card
  obtain ⟨u, degree, inside⟩ := (mem_filter.mp h).2
  refine ⟨⟨H, u, degree, inside, eq.symm⟩, ?_⟩
  rintro m ⟨G, unif, cap, sub, rfl⟩
  exact Finset.le_sup (f := fun H => (cliques H j r).card)
    (show G ∈ hosts from mem_filter.mpr ⟨mem_univ _, unif, cap, sub⟩)

private theorem vertexMax_relabel (size : V.card = W.card) (j r D : ℕ) :
    vertexMax V j r D ≤ vertexMax W j r D := by
  let e := Finset.equivOfCardEq size
  let p : Equiv.Perm A := Equiv.extendSubtype e
  let f := p.toEmbedding
  let g := (mapEmbedding f).toEmbedding
  obtain ⟨H, hu, degree, inside, count⟩ := (vertexMax_spec V j r D).1
  have uniform : Uniform (H.map g) (j+1) := by
    intro T ht
    obtain ⟨S, hs, rfl⟩ := mem_map.mp ht
    exact (card_map (s := S) f).trans (hu S hs)
  have sub (T) (ht : T ∈ H.map g) : T ⊆ W := by
    obtain ⟨S, hs, rfl⟩ := mem_map.mp ht
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp (show y ∈ S.map f from hy)
    exact Equiv.extendSubtype_mem e x (inside S hs hx)
  have cap (P : Finset A) (hp : P.card = 1) : linkDegree (H.map g) P ≤ D := by
    obtain ⟨x, rfl⟩ := card_eq_one.mp hp
    obtain ⟨y, rfl⟩ := p.surjective x
    have eq : (H.map g).filter ({p y} ⊆ ·) = (H.filter ({y} ⊆ ·)).map g := by
      rw [filter_map]
      apply congrArg (Finset.map g)
      refine filter_congr fun T _ => ?_
      change {f y} ⊆ T.map f ↔ {y} ⊆ T
      rw [← map_singleton, map_subset_map]
    rw [linkDegree, eq, card_map]
    exact degree {y} (card_singleton y)
  have inc : (cliques H j r).map g ⊆ cliques (H.map g) j r := by
    intro T ht
    obtain ⟨S, hs, rfl⟩ := mem_map.mp ht
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      (card_map (s := S) f).trans (cliques_uniform H j r S hs)⟩, ?_⟩
    change powersetCard (j+1) (S.map f) ⊆ H.map g
    rw [powersetCard_map]
    exact map_subset_map.mpr (mem_filter.mp hs).2
  have lower := card_le_card inc
  rw [card_map, count] at lower
  exact lower.trans ((vertexMax_spec W j r D).2 ⟨_, uniform, cap, sub, rfl⟩)

/-- A relabelling inside one ambient type preserves the maximum. -/
theorem vertexMax_congr (size : V.card = W.card) (j r D : ℕ) :
    vertexMax V j r D = vertexMax W j r D :=
  le_antisymm (vertexMax_relabel size j r D) (vertexMax_relabel size.symm j r D)

end Stars
