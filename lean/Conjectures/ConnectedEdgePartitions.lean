import Conjectures.ConnectedEdgePartitions.Graph
import Mathlib.Data.Set.Card.Arithmetic

/-!
# The Jünger–Reinelt–Pulleyblank conjecture fails for all large part sizes

An `s`-partition of a graph is a partition of its edges into the edge sets of connected
subgraphs, all with exactly `s` edges except for a final one, which has between `1` and `s`
edges. The conjecture says that every 3-edge-connected graph has an `s`-partition for every
positive integer `s`.

`exists_cubic_graph_without_partition` proves that for every `s ≥ 53868` there is a simple
3-connected cubic graph with exactly `267 * s` edges that has no `s`-partition.
`conjecture_false` states that the conjecture is false for every such `s`.

The files in `ConnectedEdgePartitions/` contain the steps of the proof:

* `Horton`: the Ellingham–Horton graph with 54 vertices has no Hamiltonian cycle;
* `Skeleton`: the cubic bipartite graph with 268 vertices, and Lemma 2;
* `Blocks`: the counting argument of Section 4;
* `EdgeGraph`: cuts and connectivity, and Lemma 1;
* `Graph`: the construction of `G`.
-/

namespace ConnectedEdgePartitions

open Finset BEdge

/-- The subgraphs `P 0, …, P (k - 1)` form an `s`-partition of `G`: they are connected, their
edge sets are disjoint and cover all edges, all but the last have exactly `s` edges, and the
last has between `1` and `s` edges. -/
structure IsSPartition {V : Type*} (G : SimpleGraph V) (s : ℕ) {k : ℕ}
    (P : Fin k → G.Subgraph) : Prop where
  connected : ∀ i, (P i).Connected
  disjoint : Pairwise fun i j => Disjoint (P i).edgeSet (P j).edgeSet
  cover : ⋃ i, (P i).edgeSet = G.edgeSet
  full : ∀ i : Fin k, (i : ℕ) + 1 < k → (P i).edgeSet.ncard = s
  last : ∀ i : Fin k, (i : ℕ) + 1 = k → 1 ≤ (P i).edgeSet.ncard ∧ (P i).edgeSet.ncard ≤ s

/-- The graph `G` has an `s`-partition. -/
def HasSPartition {V : Type*} (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∃ (k : ℕ) (P : Fin k → G.Subgraph), IsSPartition G s P

/-- If the number of edges is `m * s`, then an `s`-partition has exactly `m` parts, and all of
them have exactly `s` edges. -/
theorem IsSPartition.exact {V : Type*} [Finite V] {G : SimpleGraph V} {s m k : ℕ}
    {P : Fin k → G.Subgraph} (h : IsSPartition G s P) (hs : 0 < s)
    (hm : G.edgeSet.ncard = m * s) : k = m ∧ ∀ i, (P i).edgeSet.ncard = s := by
  have hsum : ∑ i, (P i).edgeSet.ncard = m * s := by
    rw [← hm, ← h.cover, Set.ncard_iUnion_of_finite (fun i => Set.toFinite _) h.disjoint,
      finsum_eq_sum_of_fintype]
  rcases k with _ | k
  · simp only [univ_eq_empty, sum_empty] at hsum
    rcases Nat.mul_eq_zero.1 hsum.symm with h0 | h0
    · exact ⟨h0.symm, fun i => i.elim0⟩
    · omega
  · have hfull : ∀ i : Fin k, (P i.castSucc).edgeSet.ncard = s := fun i => h.full _ (by simp)
    rw [Fin.sum_univ_castSucc, sum_congr rfl fun i _ => hfull i, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    obtain ⟨h1, h2⟩ := h.last (Fin.last k) (by simp)
    have h3 : k * s < m * s := by omega
    have h4 : m * s < (k + 2) * s := by
      have : (k + 2) * s = k * s + 2 * s := by ring
      omega
    have h5 : k < m := lt_of_mul_lt_mul_right h3 (Nat.zero_le _)
    have h6 : m < k + 2 := lt_of_mul_lt_mul_right h4 (Nat.zero_le _)
    have h7 : m = k + 1 := by omega
    subst h7
    refine ⟨rfl, fun i => ?_⟩
    induction i using Fin.lastCases with
    | last =>
      have : (k + 1) * s = k * s + s := by ring
      omega
    | cast i => exact hfull i

/-! ### The numbers -/

/-- The common value of all deficits but one. -/
def dBase (s : ℕ) : ℕ := 403 + (2 * s - 403) % 3

/-- The deficits of Section 3. -/
def deficit (s : ℕ) (c : Fin 134) : ℕ :=
  if c = 0 then s + 402 - 133 * dBase s else dBase s

/-- The number of rungs of the two hubs of a block, minus one. -/
def rungs (s : ℕ) (c : Fin 134) (i : Fin 2) : ℕ :=
  if i = 0 then (2 * s - deficit s c - 6) / 3 / 2 - 1
  else (2 * s - deficit s c - 6) / 3 - (2 * s - deficit s c - 6) / 3 / 2 - 1

theorem deficit_spec {s : ℕ} (hs : 53868 ≤ s) (c : Fin 134) :
    403 ≤ deficit s c ∧ deficit s c < s ∧ (2 * s - deficit s c - 6) % 3 = 0 := by
  unfold deficit dBase
  split_ifs <;> omega

theorem deficit_sum {s : ℕ} (hs : 53868 ≤ s) : ∑ c, deficit s c = s + 402 := by
  rw [Fin.sum_univ_succ]
  have h : ∀ c : Fin 133, deficit s c.succ = dBase s := fun c => by
    simp [deficit, Fin.succ_ne_zero]
  simp only [h, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  simp only [deficit, dBase, ite_true]
  omega

theorem deficit_size {s : ℕ} (hs : 53868 ≤ s) (c : Fin 134) :
    deficit s c + size (rungs s) c = 2 * s := by
  obtain ⟨h1, h2, h3⟩ := deficit_spec hs c
  simp only [size, rungs, ite_true, one_ne_zero, ite_false]
  omega

theorem rungs_small {s : ℕ} (hs : 53868 ≤ s) (c : Fin 134) (i : Fin 2) :
    3 * (rungs s c i + 1) + 10 ≤ s := by
  obtain ⟨h1, h2, h3⟩ := deficit_spec hs c
  unfold rungs
  split_ifs <;> omega

/-! ### The main theorem -/

/-- The graph `G` for the part size `s`. -/
def bigGraph (s : ℕ) : SimpleGraph (Vtx (Fin 134) (Fin 134) (rungs s)) :=
  edgeGraph (fstV nb) sndV

theorem bigGraph_card {s : ℕ} (hs : 53868 ≤ s) : (bigGraph s).edgeSet.ncard = 267 * s := by
  rw [bigGraph, edgeGraph_edgeSet (fstV_ne_sndV nb), ← Set.image_univ,
    Set.ncard_image_of_injective _ (fun e e' h => ends_injective e e' h), Set.ncard_univ,
    Nat.card_eq_fintype_card, card_univ_eq, Fintype.card_fin]
  have h1 := sum_congr rfl fun c (_ : c ∈ (univ : Finset (Fin 134))) => deficit_size hs c
  rw [sum_add_distrib, deficit_sum hs, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
  omega

theorem skeleton_cubic (x : Fin 134) : #{q : Fin 134 × Fin 3 | nb q.1 q.2 = x} = 3 := by
  have : (univ.filter fun q : Fin 134 × Fin 3 => nb q.1 q.2 = x) = univ.image (incA x) := by
    ext ⟨c, k⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, incA_spec]
  rw [this, card_image_of_injective _ (incA_injective x), card_univ, Fintype.card_fin]

theorem bigGraph_no_partition {s : ℕ} (hs : 53868 ≤ s) : ¬ HasSPartition (bigGraph s) s := by
  classical
  rintro ⟨k, P, hP⟩
  obtain ⟨rfl, hsize⟩ := hP.exact (by omega) (bigGraph_card hs)
  let ε : BEdge (Fin 134) (rungs s) → Sym2 (Vtx (Fin 134) (Fin 134) (rungs s)) :=
    fun e => s(fstV nb e, sndV e)
  have hrange : (bigGraph s).edgeSet = Set.range ε := edgeGraph_edgeSet (fstV_ne_sndV nb)
  -- the part that contains an edge
  have hex : ∀ e, ∃ i, ε e ∈ (P i).edgeSet := by
    intro e
    have : ε e ∈ ⋃ i, (P i).edgeSet := by rw [hP.cover, hrange]; exact ⟨e, rfl⟩
    exact Set.mem_iUnion.1 this
  choose own hown using hex
  have howner : ∀ e i, own e = i ↔ ε e ∈ (P i).edgeSet := by
    intro e i
    constructor
    · rintro rfl
      exact hown e
    · intro h
      by_contra hne
      exact Set.disjoint_left.1 (hP.disjoint hne) (hown e) h
  have H : Setup nb own s 134 (deficit s) :=
    { cardA := Fintype.card_fin _
      cardC := Fintype.card_fin _
      cardQ := by rw [Fintype.card_fin]
      two_le := by omega
      cubic := skeleton_cubic
      size_eq := deficit_size hs
      low := fun c => (deficit_spec hs c).1
      sum_eq := deficit_sum hs
      small := rungs_small hs
      large := by omega
      part := by
        intro i
        have : (P i).edgeSet = ε '' ↑(univ.filter fun e => own e = i) := by
          ext x
          simp only [coe_filter, mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq, howner]
          constructor
          · intro hx
            have : x ∈ Set.range ε := hrange ▸ (P i).edgeSet_subset hx
            obtain ⟨e, rfl⟩ := this
            exact ⟨e, hx, rfl⟩
          · rintro ⟨e, he, rfl⟩
            exact he
        have h := hsize i
        rwa [this, Set.ncard_image_of_injective _ fun e e' h => ends_injective e e' h,
          Set.ncard_coe_finset] at h
      tool := by
        intro Z e e' hee hz hz'
        obtain ⟨f, f', v, h1, h2, h3, h4, h5, h6⟩ := exists_meeting (fstV_ne_sndV nb)
          (hP.connected (own e)) Z (hown e) ((howner e' (own e)).1 hee.symm) hz hz'
        exact ⟨f, f', (howner f _).2 h1, (howner f' _).2 h2, h3, h4, meet_of_common_end h5 h6⟩ }
  have h1 := H.exists_near_cycle
  have h2 := five_exceptions (F := Link nb own) fun TA TC h c c' hc => H.link_connected h hc
  omega

/-- **The Jünger–Reinelt–Pulleyblank conjecture fails for all large part sizes.** For every
`s ≥ 53868` there is a simple 3-connected cubic graph with exactly `267 * s` edges that has no
`s`-partition. The graph is also 3-edge-connected. -/
theorem exists_cubic_graph_without_partition (s : ℕ) (hs : 53868 ≤ s) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 3 ∧ IsVertexConnected 3 G ∧ G.IsEdgeConnected 3 ∧
        G.edgeSet.ncard = 267 * s ∧ ¬ HasSPartition G s := by
  classical
  have hcut : CutThree (fstV nb : BEdge (Fin 134) (rungs s) → Vtx _ _ _) sndV :=
    cutThree fun XA XC h1 h2 => three_crossing XA XC h1 h2
  refine ⟨Vtx (Fin 134) (Fin 134) (rungs s), inferInstance, bigGraph s, inferInstance, ?_, ?_, ?_,
    bigGraph_card hs, bigGraph_no_partition hs⟩
  · exact edgeGraph_regular (fstV_ne_sndV nb) ends_injective (incV incA)
      (incV_injective incA_injective) (incV_spec incA_spec)
  · refine isVertexConnected_three (fstV_ne_sndV nb) (incV incA)
      (fun v e h => (incV_spec incA_spec v e).1 h) ?_ hcut
    have := Fintype.card_le_of_injective (Vtx.a : Fin 134 → Vtx (Fin 134) (Fin 134) (rungs s))
      fun x y h => Vtx.a.inj h
    rw [Fintype.card_fin] at this
    omega
  · exact isEdgeConnected_three (fstV_ne_sndV nb) ends_injective hcut

/-- For every `s ≥ 53868` it is false that every finite 3-edge-connected graph has an
`s`-partition. -/
theorem conjecture_false (s : ℕ) (hs : 53868 ≤ s) :
    ¬ ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.IsEdgeConnected 3 → HasSPartition G s := by
  intro h
  obtain ⟨V, _, G, _, -, -, h1, -, h2⟩ := exists_cubic_graph_without_partition s hs
  exact h2 (h V G h1)

/-- A connected finite graph with between `1` and `s` edges has an `s`-partition with one part.
So `HasSPartition` is not always false. -/
theorem hasSPartition_of_connected {V : Type*} {G : SimpleGraph V} {s : ℕ} (h : G.Connected)
    (h1 : 1 ≤ G.edgeSet.ncard) (h2 : G.edgeSet.ncard ≤ s) : HasSPartition G s := by
  refine ⟨1, fun _ => ⊤, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    exact SimpleGraph.Subgraph.connected_iff'.2 (SimpleGraph.Subgraph.topIso.connected_iff.2 h)
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · rw [Set.iUnion_const, SimpleGraph.Subgraph.edgeSet_top]
  · intro i hi
    omega
  · intro i _
    simpa using ⟨h1, h2⟩

/-- For every `s ≥ 53868` there is a 3-connected cubic graph whose number of edges is divisible by
`s` and whose edges cannot be divided into connected subgraphs with exactly `s` edges each. -/
theorem exists_cubic_graph_without_exact_partition (s : ℕ) (hs : 53868 ≤ s) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 3 ∧ IsVertexConnected 3 G ∧ G.IsEdgeConnected 3 ∧
        s ∣ G.edgeSet.ncard ∧ ¬ ∃ (k : ℕ) (P : Fin k → G.Subgraph), (∀ i, (P i).Connected) ∧
          (Pairwise fun i j => Disjoint (P i).edgeSet (P j).edgeSet) ∧
          ⋃ i, (P i).edgeSet = G.edgeSet ∧ ∀ i, (P i).edgeSet.ncard = s := by
  obtain ⟨V, i1, G, i2, h1, h2, h3, h4, h5⟩ := exists_cubic_graph_without_partition s hs
  refine ⟨V, i1, G, i2, h1, h2, h3, ⟨267, by rw [h4, mul_comm]⟩, ?_⟩
  rintro ⟨k, P, p1, p2, p3, p4⟩
  exact h5 ⟨k, P, p1, p2, p3, fun i _ => p4 i, fun i _ => by rw [p4 i]; omega⟩

/-- **The Jünger–Reinelt–Pulleyblank conjecture is false.** It is not true that every finite
3-edge-connected graph has an `s`-partition for every positive integer `s`. -/
theorem conjecture_false_all :
    ¬ ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.IsEdgeConnected 3 →
      ∀ s : ℕ, 0 < s → HasSPartition G s :=
  fun h => conjecture_false 53868 le_rfl fun V _ G hG => h V G hG 53868 (by norm_num)

end ConnectedEdgePartitions
