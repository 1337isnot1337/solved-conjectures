import WildRootDefs

/-!
# Triangles in a graph of maximum degree three

The triangles form vertex-disjoint blocks. A block consists of one triangle,
two triangles sharing an edge, or all four triangles of a four-clique.
Other edges of the graph may join different blocks.
-/

namespace WildFour.Factorization.Rooted
open Finset

variable {V : Type*} [DecidableEq V] {A B T U : Finset V} {N : V → Finset V}
  {k : ℕ} {x : V}

private theorem block_mem :
    T ∈ cliques A N k ↔ T ⊆ A ∧ T.card = k ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → b ∈ N a := by
  simp [cliques, and_assoc]

private theorem subset_closed (h : T ∈ cliques A N k) (hx : x ∈ T) :
    T ⊆ insert x (N x) := by
  intro y hy
  by_cases he : x = y
  · exact mem_insert.mpr (Or.inl he.symm)
  exact mem_insert.mpr (Or.inr ((block_mem.mp h).2.2 x hx y hy he))

private theorem closed_card (deg : ∀ v ∈ A, (N v).card ≤ 3) (hx : x ∈ A) :
    (insert x (N x)).card ≤ 4 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (deg x hx) 1)

private theorem all_subsets (h : B ∈ cliques A N k) (l : ℕ) :
    (cliques B N l).card = k.choose l := by
  have eq : cliques B N l = B.powersetCard l := by
    ext T
    rw [block_mem, mem_powersetCard]
    exact ⟨fun h => ⟨h.1,h.2.1⟩, fun ⟨s,n⟩ =>
      ⟨s,n,fun a ha b hb => (block_mem.mp h).2.2 a (s ha) b (s hb)⟩⟩
  rw [eq, card_powersetCard, (block_mem.mp h).2.1]

/-- Removing a block separates the counts of cliques of each relevant size. -/
private theorem split_cliques (sub : B ⊆ A) (pos : 0 < k)
    (closed : ∀ T ∈ cliques A N k, ∀ x ∈ T, x ∈ B → T ⊆ B) :
    (cliques A N k).card = (cliques (A \ B) N k).card + (cliques B N k).card := by
  have eq : cliques A N k = cliques (A \ B) N k ∪ cliques B N k := by
    ext T
    rw [mem_union]
    constructor
    · intro h
      obtain ⟨s,n,c⟩ := block_mem.mp h
      by_cases hit : ∃ x ∈ T, x ∈ B
      · obtain ⟨x,hx,xb⟩ := hit
        exact Or.inr (block_mem.mpr ⟨closed T h x hx xb,n,c⟩)
      exact Or.inl (block_mem.mpr ⟨fun x hx =>
        mem_sdiff.mpr ⟨s hx, fun xb => hit ⟨x,hx,xb⟩⟩, n, c⟩)
    simp only [block_mem]
    rintro (⟨s,h⟩ | ⟨s,h⟩)
    · exact ⟨s.trans sdiff_subset,h⟩
    · exact ⟨s.trans sub,h⟩
  rw [eq, card_union_of_disjoint]
  apply disjoint_left.mpr
  intro T h g
  obtain ⟨s,n,_⟩ := block_mem.mp h
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
  exact (mem_sdiff.mp (s hx)).2 ((block_mem.mp g).1 hx)

/-- If a triangle meets one of two overlapping triangles on four vertices,
it passes through a shared vertex. This vertex already has three neighbours. -/
private theorem stays_inside (deg : ∀ v ∈ A, (N v).card ≤ 3)
    (ht : T ∈ cliques A N 3) (hu : U ∈ cliques A N 3) (four : (T ∪ U).card = 4)
    (h : B ∈ cliques A N 3) (hx : x ∈ B) (xt : x ∈ T) : B ⊆ T ∪ U := by
  have small := (card_le_card (union_subset (subset_closed ht xt)
    (subset_closed h hx))).trans (closed_card deg ((block_mem.mp h).1 hx))
  have hit : 0 < ((T ∩ B) ∩ (T ∩ U)).card := by
    have := card_union_add_card_inter T B
    have := card_union_add_card_inter T U
    have := card_union_add_card_inter (T ∩ B) (T ∩ U)
    have le : ((T ∩ B) ∪ (T ∩ U)).card ≤ T.card :=
      card_le_card (union_subset inter_subset_left inter_subset_left)
    have := (block_mem.mp h).2.1
    have := (block_mem.mp ht).2.1
    have := (block_mem.mp hu).2.1
    omega
  obtain ⟨y,hy⟩ := card_pos.mp hit
  obtain ⟨yb,yu⟩ := mem_inter.mp hy
  obtain ⟨yt,yu⟩ := mem_inter.mp yu
  have eq := eq_of_subset_of_card_le (union_subset (subset_closed ht yt)
    (subset_closed hu yu)) ((closed_card deg ((block_mem.mp ht).1 yt)).trans four.ge)
  rw [eq]
  exact subset_closed h (mem_inter.mp yb).2

/-- A nonedge in a four-set must meet the omitted vertex of each triangle. -/
private theorem diamond_bound (sub : B ⊆ A) (four : B.card = 4)
    (miss : B ∉ cliques A N 4) : (cliques B N 3).card ≤ 2 := by
  have bad : ¬ ∀ a ∈ B, ∀ b ∈ B, a ≠ b → b ∈ N a :=
    fun good => miss (block_mem.mpr ⟨sub,four,good⟩)
  push Not at bad
  obtain ⟨a,ha,b,hb,ne,gap⟩ := bad
  have covers : cliques B N 3 ⊆ {B.erase a,B.erase b} := by
    intro T h
    obtain ⟨s,n,c⟩ := block_mem.mp h
    have erase_eq (x : V) (hx : x ∈ B) (out : x ∉ T) : T = B.erase x := by
      apply eq_of_subset_of_card_le
      · exact fun y hy => mem_erase.mpr ⟨fun e => out (e ▸ hy),s hy⟩
      rw [card_erase_of_mem hx, four, n]
    rw [mem_insert, mem_singleton]
    by_cases hit : a ∈ T
    · exact Or.inr (erase_eq b hb (fun t => gap (c a hit b t ne)))
    exact Or.inl (erase_eq a ha hit)
  exact (card_le_card covers).trans ((card_insert_le _ _).trans (by simp))

private theorem triangle_or_diamond (deg : ∀ v ∈ A, (N v).card ≤ 3)
    (none : cliques A N 4 = ∅) (ht : T ∈ cliques A N 3) :
    ∃ B ⊆ A, (cliques A N 3).card = (cliques (A \ B) N 3).card + (cliques B N 3).card ∧
      (B.card = 3 ∧ (cliques B N 3).card = 1 ∨ B.card = 4 ∧ (cliques B N 3).card = 2) := by
  obtain ⟨st,nt,ct⟩ := block_mem.mp ht
  by_cases meet : ∃ U ∈ cliques A N 3, T ≠ U ∧ ∃ x ∈ T, x ∈ U
  · obtain ⟨U,hu,ne,x,xt,xu⟩ := meet
    obtain ⟨su,nu,cu⟩ := block_mem.mp hu
    have sub := union_subset st su
    have four : (T ∪ U).card = 4 := by
      have small := (card_le_card (union_subset (subset_closed ht xt)
        (subset_closed hu xu))).trans (closed_card deg (st xt))
      have lt : T.card < (T ∪ U).card := by
        apply card_lt_card
        refine ⟨subset_union_left, fun s => ne ?_⟩
        exact (eq_of_subset_of_card_le (subset_union_right.trans s) (by omega)).symm
      omega
    refine ⟨T ∪ U, sub, split_cliques sub (by decide) ?_, Or.inr ⟨four,?_⟩⟩
    · intro L h y hy yh
      rcases mem_union.mp yh with yt | yu
      · exact stays_inside deg ht hu four h hy yt
      rw [union_comm] at four ⊢
      exact stays_inside deg hu ht four h hy yu
    have two : ({T,U} : Finset (Finset V)) ⊆ cliques (T ∪ U) N 3 := by
      rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨block_mem.mpr ⟨subset_union_left,nt,ct⟩,
        block_mem.mpr ⟨subset_union_right,nu,cu⟩⟩
    have le := card_le_card two
    rw [card_pair ne] at le
    exact le.antisymm' (diamond_bound sub four (by simp [none]))
  refine ⟨T,st,split_cliques st (by decide) ?_,Or.inl ⟨nt,all_subsets ht 3⟩⟩
  intro U hu x xu xt
  have eq : T = U := by
    by_contra ne
    exact meet ⟨U,hu,ne,x,xt,xu⟩
  exact eq.symm.subset

/-- In a subcubic link, account for all triangles by four-cliques, single
triangles and diamonds. Their respective vertex costs are four, three and four. -/
theorem triangle_blocks (A : Finset V) (N : V → Finset V)
    (deg : ∀ x ∈ A, (N x).card ≤ 3) :
    ∃ u b : ℕ, 4 * (cliques A N 4).card + 3 * u + 4 * b ≤ A.card ∧
      (cliques A N 3).card = 4 * (cliques A N 4).card + u + 2 * b := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases full : (cliques A N 4).Nonempty
    · obtain ⟨B,hb⟩ := full
      obtain ⟨s,n,_⟩ := block_mem.mp hb
      have split (k : ℕ) (pos : 0 < k) :
          (cliques A N k).card = (cliques (A \ B) N k).card + Nat.choose 4 k := by
        rw [← all_subsets hb k]
        apply split_cliques s pos
        intro T ht x xt xb
        have eq := eq_of_subset_of_card_le (subset_closed hb xb)
          ((closed_card deg (s xb)).trans n.ge)
        rw [eq]
        exact subset_closed ht xt
      obtain ⟨u,b,le,eq⟩ := ih (A \ B) (sdiff_ssubset s (card_pos.mp (by omega)))
        (fun x hx => deg x (mem_sdiff.mp hx).1)
      rw [card_sdiff_of_subset s, n] at le
      have bound := card_le_card s
      rw [split 3 (by decide), split 4 (by decide), show Nat.choose 4 3 = 4 by decide,
        show Nat.choose 4 4 = 1 by decide]
      exact ⟨u,b,by omega,by omega⟩
    have empty := not_nonempty_iff_eq_empty.mp full
    by_cases tri : (cliques A N 3).Nonempty
    · obtain ⟨T,ht⟩ := tri
      obtain ⟨B,s,count,cost⟩ := triangle_or_diamond deg empty ht
      have pos : 0 < B.card := by omega
      obtain ⟨u,b,le,eq⟩ := ih (A \ B) (sdiff_ssubset s (card_pos.mp pos))
        (fun x hx => deg x (mem_sdiff.mp hx).1)
      have rest : cliques (A \ B) N 4 = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        rintro ⟨U,h⟩
        obtain ⟨su,n,c⟩ := block_mem.mp h
        exact full ⟨U,block_mem.mpr ⟨su.trans sdiff_subset,n,c⟩⟩
      rw [card_sdiff_of_subset s, rest, card_empty] at le
      rw [rest, card_empty] at eq
      rw [empty, card_empty]
      have bound := card_le_card s
      rcases cost with h | h
      · exact ⟨u + 1,b,by omega,by omega⟩
      · exact ⟨u,b + 1,by omega,by omega⟩
    exact ⟨0,0,by simp [empty],by simp [empty,not_nonempty_iff_eq_empty.mp tri]⟩

end WildFour.Factorization.Rooted
