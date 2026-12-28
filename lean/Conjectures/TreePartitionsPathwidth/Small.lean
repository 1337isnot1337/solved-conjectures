import Conjectures.TreePartitionsPathwidth.Defs
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Small pathwidth and small maximum degree

Graphs with pathwidth at most one are forests and have tree-partition-width at most one. Graphs with
maximum degree at most two have tree-partition-width at most two.
-/

namespace TreePartitionsPathwidth

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- A graph with pathwidth at most one is a forest. -/
lemma isAcyclic_of_pathwidthLE_one (h : PathwidthLE G 1) : G.IsAcyclic := by
  obtain ⟨lo, hi, -, h1, h2, h3⟩ := h.exists_intervals
  intro u p hp
  -- the vertex of the cycle whose interval ends first
  obtain ⟨v, hv, hmin⟩ := exists_min_image p.support.toFinset hi ⟨u, by simp⟩
  have hv : v ∈ p.support := by simpa using hv
  obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.1 (hp.ncard_neighborSet_toSubgraph_eq_two hv)
  have key : ∀ x ∈ p.toSubgraph.neighborSet v, G.Adj v x ∧ hi v ≤ hi x := fun x hx =>
    ⟨p.toSubgraph.adj_sub hx, hmin x (by
      simpa using (p.mem_verts_toSubgraph).1 (p.toSubgraph.edge_vert hx.symm))⟩
  obtain ⟨a1, a2⟩ := key a (by rw [hset]; simp)
  obtain ⟨b1, b2⟩ := key b (by rw [hset]; simp)
  have hsub : ({v, a, b} : Finset V) ⊆ univ.filter fun x => lo x ≤ hi v ∧ hi v ≤ hi x := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases hx with rfl | rfl | rfl
    · exact ⟨h1 _, le_rfl⟩
    · exact ⟨h2 _ _ a1.symm, a2⟩
    · exact ⟨h2 _ _ b1.symm, b2⟩
  have h4 := (card_le_card hsub).trans (h3 (hi v))
  rw [card_eq_three.2 ⟨v, a, b, a1.ne, b1.ne, hab, rfl⟩] at h4
  omega

lemma treePartitionWidth_le_one_aux (h : PathwidthLE G 1) : treePartitionWidth G ≤ 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · refine (treePartitionWidth_le (X := Unit) (T := ⊥) (f := fun _ => ())
      ⟨SimpleGraph.IsTree.of_subsingleton, fun u => (hV.false u).elim⟩ fun x => ?_).trans zero_le_one
    simp
  · obtain ⟨T, hT, hmax⟩ := SimpleGraph.exists_maximal_isAcyclic_of_le_isAcyclic
      (G := (⊤ : SimpleGraph V)) le_top (isAcyclic_of_pathwidthLE_one h)
    have hT' : T.IsTree := SimpleGraph.maximal_isAcyclic_iff_isTree.1 (by simpa using hmax)
    refine treePartitionWidth_le (T := T) (f := id) ⟨hT', fun u v huv => Or.inr (hT huv)⟩ fun x => ?_
    exact card_le_one.2 fun a ha b hb => (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm

/-- The tree-partition-width of a graph with at least one vertex is positive. -/
lemma one_le_treePartitionWidth [Nonempty V] (G : SimpleGraph V) : 1 ≤ treePartitionWidth G := by
  obtain ⟨q, T, f, -, h⟩ := exists_treePartition G
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (card_pos.2 ⟨v, by simp⟩).trans_le (h (f v))

/-- The chosen vertex in the component of `v`. -/
noncomputable def rep (G : SimpleGraph V) (v : V) : V := (G.connectedComponentMk v).out

omit [Fintype V] in
lemma reachable_rep (v : V) : G.Reachable v (rep G v) :=
  (SimpleGraph.ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))).symm

omit [Fintype V] in
lemma rep_eq {u v : V} (h : G.Adj u v) : rep G u = rep G v := by
  rw [rep, rep, SimpleGraph.ConnectedComponent.sound h.reachable]

/-- The distance from the chosen vertex. -/
noncomputable def level (G : SimpleGraph V) (v : V) : ℕ := G.dist v (rep G v)

omit [Fintype V] in
lemma level_le {u v : V} (h : G.Adj u v) : level G u ≤ level G v + 1 := by
  obtain ⟨w, hw⟩ := (reachable_rep (G := G) v).exists_walk_length_eq_dist
  have := SimpleGraph.dist_le (SimpleGraph.Walk.cons h w)
  rw [SimpleGraph.Walk.length_cons, hw] at this
  rwa [level, rep_eq h, level]

omit [Fintype V] in
lemma exists_parent {v : V} {n : ℕ} (h : level G v = n + 1) : ∃ u, G.Adj v u ∧ level G u = n := by
  obtain ⟨w, hw⟩ := (reachable_rep (G := G) v).exists_walk_length_eq_dist
  change w.length = level G v at hw
  rw [h] at hw
  generalize hr : rep G v = r at w
  cases w with
  | nil => simp at hw
  | cons h' w' =>
    rename_i u
    refine ⟨u, h', ?_⟩
    have h1 := level_le h'
    have h2 := SimpleGraph.dist_le w'
    have h3 : level G u = G.dist u r := by rw [level, ← rep_eq h', hr]
    rw [SimpleGraph.Walk.length_cons] at hw
    omega

lemma card_level_le (hdeg : ∀ v, (univ.filter fun u => G.Adj v u).card ≤ 2) (c : V) (n : ℕ) :
    (univ.filter fun v => rep G v = c ∧ level G v = n).card ≤ 2 := by
  have hroot : ∀ v, level G v = 0 → v = rep G v := fun v hv =>
    (reachable_rep v).dist_eq_zero_iff.1 hv
  induction n with
  | zero =>
    refine (card_le_card (t := {c}) fun v hv => ?_).trans (by simp)
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hv
    rw [mem_singleton, ← h1]
    exact hroot v h2
  | succ n ih =>
    choose! par hpar1 hpar2 using fun v (hv : level G v = n + 1) => exists_parent hv
    rcases n with _ | n
    · refine (card_le_card fun v hv => ?_).trans (hdeg c)
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hv
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have h3 := hroot _ (hpar2 v h2)
      rw [← rep_eq (hpar1 v h2), h1] at h3
      rw [← h3]
      exact (hpar1 v h2).symm
    · refine (card_le_card_of_injOn par ?_ ?_).trans ih
      · intro v hv
        obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 hv)
        exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, by rw [← rep_eq (hpar1 v h2), h1], hpar2 v h2⟩)
      · intro v hv v' hv' he
        obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 hv)
        obtain ⟨-, h1', h2'⟩ := mem_filter.1 (mem_coe.1 hv')
        by_contra hne
        obtain ⟨w, hw, hw'⟩ := exists_parent (hpar2 v h2)
        have hsub : ({v, v', w} : Finset V) ⊆ univ.filter fun x => G.Adj (par v) x := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          refine mem_filter.2 ⟨mem_univ _, ?_⟩
          rcases hx with rfl | rfl | rfl
          · exact (hpar1 _ h2).symm
          · rw [he]; exact (hpar1 _ h2').symm
          · exact hw
        have h4 := (card_le_card hsub).trans (hdeg _)
        rw [card_eq_three.2 ⟨v, v', w, hne, by rintro rfl; omega, by rintro rfl; omega, rfl⟩] at h4
        omega

lemma treePartitionWidth_le_two_aux (hdeg : ∀ v, (univ.filter fun u => G.Adj v u).card ≤ 2) :
    treePartitionWidth G ≤ 2 := by
  let L := univ.sup (level G) + 1
  have hL : ∀ v, level G v < L := fun v => Nat.lt_succ_of_le (le_sup (mem_univ v))
  let e := Fintype.equivFin V
  let N := Fintype.card V * L + 1
  have hN : ∀ v, e (rep G v) * L + level G v < N := fun v => by
    have h1 := Nat.mul_le_mul_right L (Nat.succ_le_of_lt (e (rep G v)).2)
    have h2 := hL v
    rw [Nat.succ_mul] at h1
    omega
  obtain ⟨f, hf⟩ : ∃ f : V → Fin N, ∀ v, (f v : ℕ) = e (rep G v) * L + level G v :=
    ⟨fun v => ⟨_, hN v⟩, fun _ => rfl⟩
  refine treePartitionWidth_le (T := SimpleGraph.pathGraph N) (f := f)
    ⟨SimpleGraph.isTree_pathGraph.2 (Nat.succ_ne_zero _), fun u v huv => ?_⟩ fun x => ?_
  · have h1 := level_le huv
    have h2 := level_le huv.symm
    rw [SimpleGraph.pathGraph_adj, Fin.ext_iff, hf, hf, rep_eq huv]
    omega
  · by_cases h0 : ∃ v₀, f v₀ = x
    · obtain ⟨v₀, rfl⟩ := h0
      refine le_trans (card_le_card ?_) (card_level_le hdeg (rep G v₀) (level G v₀))
      intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      have h1 := congrArg Fin.val hv
      rw [hf, hf] at h1
      have h2 := hL v
      have h3 := hL v₀
      have h4 : (e (rep G v) : ℕ) = e (rep G v₀) := by
        have h5 : (e (rep G v) * L + level G v) / L = (e (rep G v₀) * L + level G v₀) / L := by rw [h1]
        rwa [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, mul_comm,
          Nat.mul_add_div (by omega), Nat.div_eq_of_lt h3, add_zero, add_zero] at h5
      rw [h4] at h1
      exact mem_filter.2 ⟨mem_univ _, e.injective (Fin.ext h4), by omega⟩
    · refine (card_eq_zero.2 (eq_empty_of_forall_notMem fun v hv => ?_)).trans_le (Nat.zero_le _)
      simp only [mem_filter, mem_univ, true_and] at hv
      exact h0 ⟨v, hv⟩

end TreePartitionsPathwidth
