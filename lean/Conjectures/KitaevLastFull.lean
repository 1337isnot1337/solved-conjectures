import Conjectures.KitaevBlockOrder

/-! Insert all cut tours into the visits to the open neighborhood. -/

namespace KitaevTours.Last
open Finset Surplus Block
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {D : SemiTransitive G}

def Compatible (D : SemiTransitive G) (p q : Chunk V) : Prop :=
  D.costs.c q.first p.last ≤ p.weight D ∨ D.costs.c p.first q.last ≤ q.weight D

structure Cuts (D : SemiTransitive G) (R : Finset V) (ps : List (Chunk V)) (r : ℕ) : Prop where
  positive : ∀ p ∈ ps, 0 < p.weight D
  cover : ∀ x, x ∈ R ↔ ∃ p ∈ ps, x ∈ p.nodes
  pairs : ps.Pairwise (Compatible D)
  bound : (ps.map fun p => p.price D).sum ≤ r

variable [Fintype V] {X : Finset V}

private theorem compare (D : SemiTransitive G) (X : Finset V) (b c : Block V)
    (eq : key D X b = key D X c → Fits D X b c ∨ Fits D X c b) :
    Ready D X b c ∨ Ready D X c b := by
  rcases lt_trichotomy (key D X b) (key D X c) with lt|e|gt
  · exact Or.inl (Or.inl lt)
  · exact (eq e).imp (fun h => Or.inr ⟨e,h⟩) fun h => Or.inr ⟨e.symm,h⟩
  exact Or.inr (Or.inl gt)

def visits (G : SimpleGraph V) (X : Finset V) (ps : List (Chunk V)) :=
  (neighbors G X).toList.map full ++ ps.map Block.path

theorem ordered (X : Finset V) {ps : List (Chunk V)} (pairs : ps.Pairwise (Compatible D)) :
    ∃ s : List (Block V), s.Perm (visits G X ps) ∧ s.IsChain (Ready D X) := by
  apply arrange
  refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
  · apply (neighbors G X).nodup_toList.imp
    intro i j ne
    apply compare
    intro e
    exact (ne (Block.full.inj (at_full e))).elim
  · exact pairs.imp fun {p q} h => compare _ _ _ _ (fun _ => h)
  intro b hb c hc
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hc
  apply compare
  intro e
  simp only [key] at e
  omega

theorem bill_visits (D : SemiTransitive G) (X : Finset V) (ps : List (Chunk V)) :
    bill D (visits G X ps) = (neighbors G X).card + (ps.map fun p => p.price D).sum := by
  simp [bill,visits,List.map_map,Function.comp_def,pay]

variable [DecidableEq V]

theorem Cuts.word {ps : List (Chunk V)} {r k : ℕ}
    (cuts : Cuts D (univ \ (X ∪ neighbors G X)) ps r)
    (none : NoTwoTwo D X) (dj : Disjoint X (neighbors G X)) (pos : (neighbors G X).Nonempty)
    (large : 2 ≤ k) (room : (neighbors G X).card + r + 1 ≤ k) :
    ∃ out : List V, (∀ x, out.count x = k) ∧ Represents G out := by
  obtain ⟨s,perm,chain⟩ := ordered X cuts.pairs
  have inside (i) (hi : i ∈ neighbors G X) : full i ∈ s :=
    perm.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩))
  cases s with
  | nil =>
    obtain ⟨i,hi⟩ := pos
    exact False.elim (List.not_mem_nil (inside i hi))
  | cons b bs =>
    refine Block.word none dj b bs ?_ (fit_chain chain fun i hi => Or.inr (inside i hi))
      inside ?_ k large ?_
    · intro c hc
      rcases List.mem_append.mp (perm.mem_iff.mp hc) with m|m
      · obtain ⟨i,h,rfl⟩ := List.mem_map.mp m
        exact mem_toList.mp h
      obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
      refine ⟨cuts.positive p h,fun x hx => ?_⟩
      have := (cuts.cover x).mpr ⟨p,h,hx⟩
      simpa using this
    · intro x hx hy
      obtain ⟨p,hp,h⟩ := (cuts.cover x).mp (by simp [hx,hy])
      exact ⟨p,perm.mem_iff.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩)),h⟩
    have eq : bill D (b::bs) = bill D (visits G X ps) := (perm.map (pay D)).sum_eq
    rw [eq,bill_visits]
    exact (Nat.add_le_add_right (Nat.add_le_add_left cuts.bound _) _).trans room

end
end KitaevTours.Last
