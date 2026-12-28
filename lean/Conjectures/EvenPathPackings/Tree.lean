import Conjectures.EvenPathPackings.Counter
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# The question about trees

Füredi, Riet and Tyomkyn asked whether the path of length `2 * k` can be replaced by any tree in
which all distances between leaves are even. The paths of length at least twelve show that the
answer is negative.
-/

namespace EvenPathPackings

open SimpleGraph Finset

variable {V W : Type*}

/-- `C` is a maximal collection of edge-disjoint copies of `T` in `G`: its members are subgraphs
isomorphic to `T`, different members have no common edge, and `G` minus all edges of `C` contains
no copy of `T`. -/
structure IsMaximalCopyPacking (T : SimpleGraph W) (G : SimpleGraph V) (C : Finset G.Subgraph) :
    Prop where
  iso : ∀ H ∈ C, Nonempty (T ≃g H.coe)
  disjoint : ∀ H ∈ C, ∀ H' ∈ C, H ≠ H' → Disjoint H.edgeSet H'.edgeSet
  maximal : T.Free (G.deleteEdges {e | ∃ H ∈ C, e ∈ H.edgeSet})

/-- The number of members of `C` in which `x` is a leaf, that is, a vertex of degree one. -/
noncomputable def leafCount {G : SimpleGraph V} (C : Finset G.Subgraph) (x : V) : ℕ :=
  {H | H ∈ C ∧ (H.neighborSet x).ncard = 1}.ncard

/-- All distances between leaves of `T` are even. -/
def EvenLeafDistances (T : SimpleGraph W) : Prop :=
  ∀ a b, (T.neighborSet a).ncard = 1 → (T.neighborSet b).ncard = 1 → Even (T.dist a b)

/-- The statement of the conjecture with the tree `T` in place of the path: there is a constant
`c` such that every finite graph `G` has a maximal collection of edge-disjoint copies of `T` in
which every vertex is a leaf of at most `c * degeneracy G` copies. -/
def TreePackingStatement (T : SimpleGraph W) : Prop :=
  ∃ c : ℝ, ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    ∃ C : Finset G.Subgraph, IsMaximalCopyPacking T G C ∧
      ∀ x, (leafCount C x : ℝ) ≤ c * degeneracy G

/-- All distances between leaves of the path of length `2 * k` are even. -/
theorem pathGraph_evenLeafDistances {k : ℕ} (hk : 1 ≤ k) :
    EvenLeafDistances (pathGraph (2 * k + 1)) := by
  have hends : ∀ a : Fin (2 * k + 1), ((pathGraph (2 * k + 1)).neighborSet a).ncard = 1 →
      a.1 % 2 = 0 := by
    intro a ha
    by_contra hodd
    have h1 : 1 < ((pathGraph (2 * k + 1)).neighborSet a).ncard := by
      rw [Set.one_lt_ncard (Set.toFinite _)]
      refine ⟨⟨a.1 - 1, by omega⟩, ?_, ⟨a.1 + 1, by omega⟩, ?_, fun h => ?_⟩
      · rw [mem_neighborSet, pathGraph_adj]; right; simp only; omega
      · rw [mem_neighborSet, pathGraph_adj]; left; rfl
      · have := Fin.mk.inj_iff.mp h; omega
    omega
  intro a b ha hb
  obtain ⟨p, hp⟩ := (connected_pathGraph_add_one (2 * k)).exists_walk_length_eq_dist a b
  rw [← hp, (pathGraph.bicoloring (2 * k + 1)).even_length_iff_congr p]
  have := hends a ha
  have := hends b hb
  simp [pathGraph.bicoloring, Coloring.mk, *]

section copies

variable {G : SimpleGraph V} {n : ℕ} {H : G.Subgraph}

/-- The vertex list of a copy of a path. -/
def copyList (φ : pathGraph (n + 1) ≃g H.coe) : List V := List.ofFn fun i => (φ i).1

lemma copy_adj (φ : pathGraph (n + 1) ≃g H.coe) (i j : Fin (n + 1)) :
    H.Adj (φ i).1 (φ j).1 ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
  rw [← Subgraph.coe_adj, φ.map_adj_iff, pathGraph_adj]

lemma copyList_pathList (φ : pathGraph (n + 1) ≃g H.coe) : PathList G n (copyList φ) := by
  refine ⟨?_, ?_, List.length_ofFn⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [copyList, List.getElem_ofFn]
    exact H.adj_sub ((copy_adj φ _ _).mpr (Or.inl rfl))
  · exact List.nodup_ofFn.mpr fun i j e => φ.injective (Subtype.ext e)

lemma mem_copyList (φ : pathGraph (n + 1) ≃g H.coe) {e : Sym2 V} (he : e ∈ H.edgeSet) :
    e ∈ listEdges (copyList φ) := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : H.Adj a b := he
    obtain ⟨i, hi⟩ := φ.surjective ⟨a, H.edge_vert hab⟩
    obtain ⟨j, hj⟩ := φ.surjective ⟨b, H.edge_vert hab.symm⟩
    have ha : a = (φ i).1 := by rw [hi]
    have hb : b = (φ j).1 := by rw [hj]
    have hij := (copy_adj φ i j).mp (by rw [← ha, ← hb]; exact hab)
    rw [mem_listEdges]
    rcases hij with h | h
    · refine ⟨i.1, by simp only [copyList, List.length_ofFn]; omega, ?_⟩
      simp only [copyList, List.getElem_ofFn, h, Fin.eta]
      rw [ha, hb]
    · refine ⟨j.1, by simp only [copyList, List.length_ofFn]; omega, ?_⟩
      simp only [copyList, List.getElem_ofFn, h, Fin.eta]
      rw [ha, hb, Sym2.eq_swap]

lemma copy_leaf (φ : pathGraph (n + 1) ≃g H.coe) (i j : Fin (n + 1))
    (h : ∀ l : Fin (n + 1), (i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) ↔ l = j) :
    (H.neighborSet (φ i).1).ncard = 1 := by
  rw [Set.ncard_eq_one]
  refine ⟨(φ j).1, ?_⟩
  ext v
  rw [Set.mem_singleton_iff, Subgraph.mem_neighborSet]
  constructor
  · intro hv
    obtain ⟨l, hl⟩ := φ.surjective ⟨v, H.edge_vert hv.symm⟩
    have hl : v = (φ l).1 := by rw [hl]
    rw [hl, copy_adj, h] at hv
    rw [hl, hv]
  · rintro rfl
    rw [copy_adj, h]

end copies

/-- In every maximal collection of edge-disjoint copies of the path of length `2 * k` in
`chain k m`, one of the two extreme hubs is a leaf of at least `(m - 1) / 4` copies. -/
theorem chain_leafCount {k m : ℕ} (hk : 6 ≤ k) (hm : 2 ≤ m) {C : Finset (chain k m).Subgraph}
    (hC : IsMaximalCopyPacking (pathGraph (2 * k + 1)) (chain k m) C) :
    ∃ x, m ≤ 4 * leafCount C x + 1 := by
  classical
  let φ : ∀ H : {H // H ∈ C}, pathGraph (2 * k + 1) ≃g H.1.coe := fun H =>
    (hC.iso H.1 H.2).some
  have h1 := chain_card hk C.attach (fun H => copyList (φ H))
    (fun H _ => copyList_pathList (φ H)) (by
      intro q hq
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨u, v, w⟩, hw, hn, -⟩ := ((pathList_deleteEdges
        (s := {e | ∃ H ∈ C, e ∈ H.edgeSet})).mpr ⟨hq, by
          rintro e he ⟨H, hH, heH⟩
          exact hcon ⟨H, hH⟩ (mem_attach _ _) e he (mem_copyList _ heH)⟩).exists_walk
      have := hw.isContained_pathGraph
      simp only at hn
      rw [hn] at this
      exact hC.maximal this)
  rw [card_attach] at h1
  have h2 : C.card ≤ leafCount C (firstHub hk hm) + leafCount C (lastHub hk hm) := by
    unfold leafCount
    rw [← Set.ncard_coe_finset C]
    refine le_trans (Set.ncard_le_ncard (fun H hH => ?_) ?_) (Set.ncard_union_le _ _)
    · have hH : H ∈ C := hH
      have hl := copyList_pathList (φ ⟨H, hH⟩)
      have h0 : 0 < (copyList (φ ⟨H, hH⟩)).length := by rw [hl.len]; omega
      have := chain_ends hk hl h0
      simp only [copyList, List.getElem_ofFn, List.length_ofFn] at this
      have l0 := copy_leaf (φ ⟨H, hH⟩) ⟨0, by omega⟩ ⟨1, by omega⟩ (by
        intro l; rw [Fin.ext_iff]; simp only; omega)
      have l1 := copy_leaf (φ ⟨H, hH⟩) ⟨2 * k + 1 - 1, by omega⟩ ⟨2 * k - 1, by omega⟩ (by
        intro l; rw [Fin.ext_iff]; simp only; omega)
      rcases this with ⟨h, -⟩ | ⟨h, -⟩
      · exact (h.eq hk hm).imp (fun h => ⟨hH, by rw [← h]; exact l0⟩) (fun h => ⟨hH, by rw [← h]; exact l0⟩)
      · exact (h.eq hk hm).imp (fun h => ⟨hH, by rw [← h]; exact l1⟩) (fun h => ⟨hH, by rw [← h]; exact l1⟩)
    · exact (C.finite_toSet.subset fun p hp => hp.1).union (C.finite_toSet.subset fun p hp => hp.1)
  by_contra hcon
  push Not at hcon
  have a := hcon (firstHub hk hm)
  have b := hcon (lastHub hk hm)
  omega

end EvenPathPackings
