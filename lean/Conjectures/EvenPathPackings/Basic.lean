import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Packings of even paths: definitions

Degeneracy, maximal collections of edge-disjoint paths of a given length, the number of paths of
a collection that end at a vertex, and the statement of the conjecture of Füredi, Riet and
Tyomkyn for paths of length `2 * k`. The second half describes paths by their vertex lists.
-/

namespace EvenPathPackings

open SimpleGraph

variable {V : Type*}

/-- Every nonempty subgraph of `G` has a vertex of degree at most `d` (in the subgraph). -/
def DegenerateLE (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ H : G.Subgraph, H.verts.Nonempty → ∃ v ∈ H.verts, (H.neighborSet v).ncard ≤ d

/-- The degeneracy: the least `d` such that every nonempty subgraph has a vertex of degree at
most `d`. -/
noncomputable def degeneracy (G : SimpleGraph V) : ℕ := sInf {d | DegenerateLE G d}

/-- The edges used by a finite collection of walks. -/
def usedEdges {G : SimpleGraph V} (C : Finset (Σ u v : V, G.Walk u v)) : Set (Sym2 V) :=
  {e | ∃ p ∈ C, e ∈ p.2.2.edges}

/-- `C` is a maximal collection of edge-disjoint paths of length `n` in `G`: its members are
paths with `n` edges, different members have no common edge, and `G` minus all edges of `C`
contains no path of length `n`. -/
structure IsMaximalPacking (G : SimpleGraph V) (n : ℕ) (C : Finset (Σ u v : V, G.Walk u v)) :
    Prop where
  isPath : ∀ p ∈ C, p.2.2.IsPath
  length_eq : ∀ p ∈ C, p.2.2.length = n
  disjoint : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → ∀ e ∈ p.2.2.edges, e ∉ q.2.2.edges
  maximal : ∀ (u v : V) (q : (G.deleteEdges (usedEdges C)).Walk u v), q.IsPath → q.length ≠ n

/-- The number of paths of `C` that have `x` as an end. -/
noncomputable def endCount {G : SimpleGraph V} (C : Finset (Σ u v : V, G.Walk u v)) (x : V) : ℕ :=
  {p | p ∈ C ∧ (p.1 = x ∨ p.2.1 = x)}.ncard

/-- The conjecture of Füredi, Riet and Tyomkyn for paths of length `2 * k`: there is a constant
`c` such that every finite graph `G` has a maximal collection of edge-disjoint paths of length
`2 * k` in which every vertex is an end of at most `c * degeneracy G` paths. -/
def EvenPathConjecture (k : ℕ) : Prop :=
  ∃ c : ℝ, ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    ∃ C : Finset (Σ u v : V, G.Walk u v), IsMaximalPacking G (2 * k) C ∧
      ∀ x, (endCount C x : ℝ) ≤ c * degeneracy G

/-! ## Vertex lists -/

/-- The list `l` is the vertex list of a path with `n` edges in `F`. -/
structure PathList (F : SimpleGraph V) (n : ℕ) (l : List V) : Prop where
  chain : l.IsChain F.Adj
  nodup : l.Nodup
  len : l.length = n + 1

/-- The edges between consecutive vertices of a list. -/
def listEdges (l : List V) : List (Sym2 V) := List.zipWith (s(·, ·)) l l.tail

@[simp] lemma listEdges_nil : listEdges ([] : List V) = [] := rfl
@[simp] lemma listEdges_single (a : V) : listEdges [a] = [] := rfl
@[simp] lemma listEdges_cons (a b : V) (l : List V) :
    listEdges (a :: b :: l) = s(a, b) :: listEdges (b :: l) := rfl

lemma mem_listEdges {l : List V} {e : Sym2 V} :
    e ∈ listEdges l ↔ ∃ (i : ℕ) (h : i + 1 < l.length), e = s(l[i], l[i + 1]) := by
  unfold listEdges
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_zipWith, List.length_tail] at hi
    exact ⟨i, by omega, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simp only [List.length_zipWith, List.length_tail]; omega, by simp⟩

lemma mem_of_mem_listEdges {l : List V} {a b : V} (h : s(a, b) ∈ listEdges l) :
    a ∈ l ∧ b ∈ l := by
  obtain ⟨i, hi, he⟩ := mem_listEdges.mp h
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact ⟨List.getElem_mem _, List.getElem_mem _⟩

lemma mem_listEdges_reverse {l : List V} {e : Sym2 V} :
    e ∈ listEdges l.reverse ↔ e ∈ listEdges l := by
  have key : ∀ (l : List V) (e : Sym2 V), e ∈ listEdges l → e ∈ listEdges l.reverse := by
    intro l e h
    obtain ⟨i, hi, rfl⟩ := mem_listEdges.mp h
    refine mem_listEdges.mpr ⟨l.length - 2 - i, by simp only [List.length_reverse]; omega, ?_⟩
    simp only [List.getElem_reverse]
    rw [Sym2.eq_swap]
    congr 2 <;> omega
  exact ⟨fun h => by simpa using key _ _ h, key l e⟩

lemma PathList.reverse {F : SimpleGraph V} {n : ℕ} {l : List V} (h : PathList F n l) :
    PathList F n l.reverse :=
  ⟨List.isChain_reverse.mpr (h.chain.imp fun _ _ hab => hab.symm), List.nodup_reverse.mpr h.nodup,
    by simpa using h.len⟩

lemma PathList.adj {F : SimpleGraph V} {n : ℕ} {l : List V} (h : PathList F n l) {a b : V}
    (he : s(a, b) ∈ listEdges l) : F.Adj a b := by
  obtain ⟨i, hi, he⟩ := mem_listEdges.mp he
  have := List.isChain_iff_getElem.mp h.chain i hi
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact this
  · exact this.symm

/-- Paths of `F` that avoid a set of edges are the paths of `F` with this set deleted. -/
lemma pathList_deleteEdges {F : SimpleGraph V} {s : Set (Sym2 V)} {n : ℕ} {l : List V} :
    PathList (F.deleteEdges s) n l ↔ PathList F n l ∧ ∀ e ∈ listEdges l, e ∉ s := by
  constructor
  · intro h
    refine ⟨⟨h.chain.imp fun _ _ hab => ((deleteEdges_adj).mp hab).1, h.nodup, h.len⟩, ?_⟩
    intro e he
    induction e using Sym2.ind with
    | _ a b => exact ((deleteEdges_adj).mp (h.adj he)).2
  · rintro ⟨h, hs⟩
    refine ⟨List.isChain_iff_getElem.mpr fun i hi => ?_, h.nodup, h.len⟩
    exact (deleteEdges_adj).mpr ⟨List.isChain_iff_getElem.mp h.chain i hi,
      hs _ (mem_listEdges.mpr ⟨i, hi, rfl⟩)⟩

lemma edges_eq_listEdges {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.edges = listEdges p.support := Walk.edges_eq_zipWith_support

lemma pathList_support {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsPath) {n : ℕ}
    (hn : p.length = n) : PathList G n p.support :=
  ⟨p.isChain_adj_support, hp.support_nodup, by rw [Walk.length_support, hn]⟩

/-- Every vertex list of a path comes from a path in the sense of Mathlib. -/
lemma PathList.exists_walk {G : SimpleGraph V} {n : ℕ} {l : List V} (h : PathList G n l) :
    ∃ p : Σ u v : V, G.Walk u v, p.2.2.IsPath ∧ p.2.2.length = n ∧ p.2.2.support = l := by
  have hne : l ≠ [] := by
    rintro rfl
    simpa using h.len
  have hs := Walk.support_ofSupport hne h.chain
  refine ⟨⟨_, _, Walk.ofSupport l hne h.chain⟩, Walk.IsPath.mk' (by rw [hs]; exact h.nodup), ?_, hs⟩
  rw [Walk.length_ofSupport, h.len, Nat.add_sub_cancel]

/-- Maximality of a collection in terms of vertex lists. -/
lemma maximal_iff {G : SimpleGraph V} {n : ℕ} {C : Finset (Σ u v : V, G.Walk u v)} :
    (∀ (u v : V) (q : (G.deleteEdges (usedEdges C)).Walk u v), q.IsPath → q.length ≠ n) ↔
      ∀ l, PathList G n l → ∃ p ∈ C, ∃ e ∈ listEdges l, e ∈ listEdges p.2.2.support := by
  constructor
  · intro h l hl
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨u, v, q⟩, hq, hn, -⟩ := ((pathList_deleteEdges (s := usedEdges C)).mpr ⟨hl, by
      rintro e he ⟨p, hp, hep⟩
      rw [edges_eq_listEdges] at hep
      exact hcon p hp e he hep⟩).exists_walk
    exact h u v q hq hn
  · intro h u v q hq hn
    obtain ⟨hl, hs⟩ := pathList_deleteEdges.mp (pathList_support hq hn)
    obtain ⟨p, hp, e, he, hep⟩ := h _ hl
    exact hs e he ⟨p, hp, by rwa [edges_eq_listEdges]⟩

lemma degeneracy_spec [Finite V] (G : SimpleGraph V) : DegenerateLE G (degeneracy G) := by
  refine Nat.sInf_mem (s := {d | DegenerateLE G d}) ⟨Nat.card V, ?_⟩
  rintro H ⟨v, hv⟩
  exact ⟨v, hv, by rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _)⟩

lemma degeneracy_le {G : SimpleGraph V} {d : ℕ} (h : DegenerateLE G d) : degeneracy G ≤ d :=
  Nat.sInf_le h

end EvenPathPackings
