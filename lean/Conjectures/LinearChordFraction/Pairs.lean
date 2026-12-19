import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Chords of a cycle and counting edges (Section 4 of PROOF.md)
-/

namespace LinearChordFraction

open Finset

/-- The chords of a cycle `c`: edges of `G` joining two vertices of `c` that are not edges of
`c`. -/
def chords {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u : V} (c : G.Walk u u) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => (∀ v ∈ e, v ∈ c.support) ∧ e ∉ c.edges)

/-- Ordered adjacent pairs inside `W` are twice the edges inside `W`. -/
lemma card_pairs {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (W : Finset V) :
    ((W ×ˢ W).filter (fun p => H.Adj p.1 p.2)).card =
      2 * (H.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ W)).card := by
  set P := (W ×ˢ W).filter (fun p => H.Adj p.1 p.2) with hP
  set E := H.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ W) with hE
  have hmaps : ∀ p ∈ P, (fun p : V × V => s(p.1, p.2)) p ∈ E := by
    intro p hp
    simp only [hP, Finset.mem_filter, Finset.mem_product] at hp
    simp only [hE, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Sym2.mem_iff]
    refine ⟨hp.2, ?_⟩
    rintro v (rfl | rfl)
    · exact hp.1.1
    · exact hp.1.2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    simp only [hE, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Sym2.mem_iff] at he
    have hxy : x ≠ y := he.1.ne
    have e1 : P.filter (fun p => s(p.1, p.2) = s(x, y)) = {(x, y), (y, x)} := by
      ext p
      simp only [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton, Sym2.eq_iff]
      constructor
      · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact Or.inl (Prod.ext h1 h2)
        · exact Or.inr (Prod.ext h1 h2)
      · rintro (rfl | rfl)
        · exact ⟨⟨⟨he.2 x (Or.inl rfl), he.2 y (Or.inr rfl)⟩, he.1⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨⟨he.2 y (Or.inr rfl), he.2 x (Or.inl rfl)⟩, he.1.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [e1, Finset.card_pair]
    intro h
    exact hxy (Prod.ext_iff.mp h).1

/-- The edges inside the vertex set of a cycle are its `|c|` own edges and its chords. -/
lemma chords_count {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {u : V} (c : H.Walk u u) (hc : c.IsCycle) :
    (chords H c).card + c.length ≤
      (H.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ c.support.toFinset)).card := by
  have hdisj : Disjoint (chords H c) c.edges.toFinset := by
    rw [Finset.disjoint_left]
    intro e he he'
    simp only [chords, Finset.mem_filter] at he
    exact he.2.2 (List.mem_toFinset.mp he')
  have hlen : c.edges.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hc.edges_nodup, SimpleGraph.Walk.length_edges]
  have hsub : chords H c ∪ c.edges.toFinset ⊆
      H.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ c.support.toFinset) := by
    intro e he
    simp only [Finset.mem_filter, List.mem_toFinset]
    rcases Finset.mem_union.mp he with he | he
    · simp only [chords, Finset.mem_filter] at he
      exact ⟨he.1, he.2.1⟩
    · rw [List.mem_toFinset] at he
      refine ⟨SimpleGraph.mem_edgeFinset.mpr (c.edges_subset_edgeSet he), ?_⟩
      induction e using Sym2.ind with
      | h a b =>
        intro v hv
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact c.fst_mem_support_of_mem_edges he
        · exact c.snd_mem_support_of_mem_edges he
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hlen] at this
  exact this

end LinearChordFraction
