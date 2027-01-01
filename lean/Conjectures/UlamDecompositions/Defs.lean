/-
Common edge decompositions of graphs: definitions.

The four set-valued definitions copy the reviewed statement in
`integrations/prove2me/Definitions/Def_Prove2MeChungErdosGrahamUlamDecompositions.lean`.
-/
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Set.Card

namespace UlamDecompositions

open Finset

/-- The graphs on `n` labelled vertices with `m` edges. -/
def graphsWithEdges (n m : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | Nat.card G.edgeSet = m}

/-- The lengths of the common decompositions of a family. -/
def commonPieceCounts {n : ℕ} (F : Set (SimpleGraph (Fin n))) : Set ℕ :=
  {r | ∃ H : Fin r → SimpleGraph (Fin n),
    (∀ i, (H i).edgeSet.Nonempty) ∧
    ∀ G ∈ F, ∃ P : Fin r → SimpleGraph (Fin n),
      (⋃ i, (P i).edgeSet) = G.edgeSet ∧
      Pairwise (fun i j => Disjoint (P i).edgeSet (P j).edgeSet) ∧
      ∀ i, Nonempty (SimpleGraph.Iso (P i) (H i))}

/-- The least counts of the families of `k` graphs with a common number of edges. -/
def kGraphMinima (n k : ℕ) : Set ℕ :=
  {r | ∃ (m : ℕ) (F : Set (SimpleGraph (Fin n))),
    F ⊆ graphsWithEdges n m ∧ Nat.card F = k ∧ IsLeast (commonPieceCounts F) r}

/-- The least counts of the families of all graphs with a given number of edges. -/
def fullFamilyMinima (n : ℕ) : Set ℕ :=
  {r | ∃ m : ℕ, (graphsWithEdges n m).Nonempty ∧
    IsLeast (commonPieceCounts (graphsWithEdges n m)) r}

variable {n : ℕ}

/-- Two edge sets differ by a permutation of the vertices. -/
def Iso (A B : Finset (Sym2 (Fin n))) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), A = B.image (Sym2.map σ)

theorem Iso.refl (A : Finset (Sym2 (Fin n))) : Iso A A :=
  ⟨Equiv.refl _, by simp⟩

theorem Iso.card {A B : Finset (Sym2 (Fin n))} (h : Iso A B) : A.card = B.card := by
  obtain ⟨σ, rfl⟩ := h
  exact card_image_of_injective _ (Sym2.map.injective σ.injective)

/-- `G` splits into parts isomorphic to the members of `H`. -/
def Decomp {r : ℕ} (H : Fin r → Finset (Sym2 (Fin n))) (G : Finset (Sym2 (Fin n))) : Prop :=
  ∃ P : Fin r → Finset (Sym2 (Fin n)),
    univ.biUnion P = G ∧ Pairwise (fun i j => Disjoint (P i) (P j)) ∧ ∀ i, Iso (P i) (H i)

theorem Decomp.card {r : ℕ} {H : Fin r → Finset (Sym2 (Fin n))} {G : Finset (Sym2 (Fin n))}
    (h : Decomp H G) : G.card = ∑ i, (H i).card := by
  obtain ⟨P, rfl, hd, hi⟩ := h
  rw [card_biUnion (fun i _ j _ hij => hd hij)]
  exact sum_congr rfl fun i _ => (hi i).card

/-- The edge set of a graph as a finset. -/
noncomputable def edges (G : SimpleGraph (Fin n)) : Finset (Sym2 (Fin n)) :=
  (Set.toFinite G.edgeSet).toFinset

@[simp] theorem coe_edges (G : SimpleGraph (Fin n)) : (edges G : Set (Sym2 (Fin n))) = G.edgeSet :=
  Set.Finite.coe_toFinset _

@[simp] theorem mem_edges {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ edges G ↔ e ∈ G.edgeSet :=
  Set.Finite.mem_toFinset _

theorem card_edges (G : SimpleGraph (Fin n)) : (edges G).card = Nat.card G.edgeSet := by
  rw [Nat.card_coe_set_eq, ← coe_edges, Set.ncard_coe_finset]

/-- The graph with a given loopless edge set. -/
def graph (E : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet ↑E

theorem edgeSet_graph {E : Finset (Sym2 (Fin n))} (h : ∀ e ∈ E, ¬ e.IsDiag) :
    (graph E).edgeSet = ↑E := by
  rw [graph, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
  rw [Set.disjoint_left]
  exact fun e he hd => h e he hd

theorem edges_graph {E : Finset (Sym2 (Fin n))} (h : ∀ e ∈ E, ¬ e.IsDiag) :
    edges (graph E) = E := by
  ext e
  rw [mem_edges, edgeSet_graph h, mem_coe]

theorem loopless (G : SimpleGraph (Fin n)) : ∀ e ∈ edges G, ¬ e.IsDiag :=
  fun _ he => G.not_isDiag_of_mem_edgeSet (mem_edges.1 he)

/-- A graph isomorphism is the same as a permutation carrying one edge set to the other. -/
theorem iso_iff (A B : SimpleGraph (Fin n)) :
    Nonempty (SimpleGraph.Iso A B) ↔ Iso (edges A) (edges B) := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f.toEquiv.symm, ?_⟩
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edges, SimpleGraph.mem_edgeSet, mem_image]
      constructor
      · intro h
        refine ⟨s(f a, f b), f.map_adj_iff.2 h, ?_⟩
        rw [Sym2.map_mk]
        exact congrArg₂ (fun x y => s(x, y)) (f.toEquiv.symm_apply_apply a)
          (f.toEquiv.symm_apply_apply b)
      · rintro ⟨e, he, hab⟩
        induction e using Sym2.ind with
        | _ c d =>
          have he' : A.Adj (f.symm c) (f.symm d) := by
            rw [← f.map_adj_iff]; simpa using he
          simp only [Sym2.map_mk] at hab
          rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [he', he'.symm]
  · rintro ⟨σ, h⟩
    refine ⟨⟨σ.symm, ?_⟩⟩
    intro a b
    have key : s(a, b) ∈ edges A ↔ s(σ.symm a, σ.symm b) ∈ edges B := by
      rw [h, mem_image]
      constructor
      · rintro ⟨e, he, hab⟩
        have h2 := congrArg (Sym2.map σ.symm) hab
        rw [Sym2.map_map] at h2
        simp only [Equiv.symm_comp_self, Sym2.map_id', id_eq, Sym2.map_mk] at h2
        exact h2 ▸ he
      · intro he
        exact ⟨_, he, by simp⟩
    simpa using key.symm

/-- Every common decomposition of a family of graphs is one of their edge sets. -/
theorem mem_commonPieceCounts {F : Set (SimpleGraph (Fin n))} {r : ℕ} :
    r ∈ commonPieceCounts F ↔ ∃ H : Fin r → Finset (Sym2 (Fin n)),
      (∀ i, (H i).Nonempty) ∧ (∀ i, ∀ e ∈ H i, ¬ e.IsDiag) ∧ ∀ G ∈ F, Decomp H (edges G) := by
  constructor
  · rintro ⟨H, hne, h⟩
    refine ⟨fun i => edges (H i), fun i => ?_, fun i => loopless _, fun G hG => ?_⟩
    · obtain ⟨e, he⟩ := hne i
      exact ⟨e, mem_edges.2 he⟩
    · obtain ⟨P, hu, hd, hi⟩ := h G hG
      refine ⟨fun i => edges (P i), ?_, fun i j hij => ?_, fun i => (iso_iff _ _).1 (hi i)⟩
      · apply coe_injective
        rw [coe_biUnion, coe_edges, ← hu]
        simp
      · show Disjoint (edges (P i)) (edges (P j))
        rw [← disjoint_coe, coe_edges, coe_edges]
        exact hd hij
  · rintro ⟨H, hne, hl, h⟩
    refine ⟨fun i => graph (H i), fun i => ?_, fun G hG => ?_⟩
    · obtain ⟨e, he⟩ := hne i
      exact ⟨e, by rw [edgeSet_graph (hl i)]; exact he⟩
    · obtain ⟨P, hu, hd, hi⟩ := h G hG
      have hP : ∀ i, ∀ e ∈ P i, ¬ e.IsDiag := fun i e he =>
        loopless G e (hu ▸ mem_biUnion.2 ⟨i, mem_univ _, he⟩)
      refine ⟨fun i => graph (P i), ?_, fun i j hij => ?_, fun i => ?_⟩
      · rw [← coe_edges G, ← hu, coe_biUnion]
        simp [edgeSet_graph (hP _)]
      · show Disjoint (graph (P i)).edgeSet (graph (P j)).edgeSet
        rw [edgeSet_graph (hP _), edgeSet_graph (hP _), disjoint_coe]
        exact hd hij
      · rw [iso_iff, edges_graph (hP i), edges_graph (hl i)]
        exact hi i

theorem commonPieceCounts_anti {F F' : Set (SimpleGraph (Fin n))} (h : F ⊆ F') :
    commonPieceCounts F' ⊆ commonPieceCounts F :=
  fun _ ⟨H, hne, hG⟩ => ⟨H, hne, fun G hGF => hG G (h hGF)⟩

end UlamDecompositions
