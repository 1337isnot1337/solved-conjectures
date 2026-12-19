import Conjectures.DaviesKangOccupancy.Final

/-!
# The Davies–Kang occupancy inequality

For a finite simple graph `G` and activities `x : V → ℝ` with `x ≥ 0`, give an independent
set `I` weight `∏ i ∈ I, x i`.  The expected size of `I` (the occupancy) is at least
`∑ v, x v / (1 + ∑_{u ∈ N[v]} x u)`, with equality exactly when the subgraph induced on the
positive-activity vertices is a disjoint union of cliques.  With a common activity `λ > 0`
this is `E|I| ≥ ∑ v, λ / (1 + (d(v) + 1) λ)`, with equality iff `G` is a disjoint union of
cliques.

The statements below use only Mathlib notions (`SimpleGraph.IsIndepSet`,
`SimpleGraph.neighborFinset`, `SimpleGraph.degree`, `SimpleGraph.Reachable`,
`SimpleGraph.induce`).  See `results/davies-kang-occupancy/` for the written proof.
-/

open Finset

noncomputable section

set_option linter.unusedSectionVars false

namespace DaviesKangOccupancy

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- "every connected component is a clique" is the cluster condition. -/
theorem cluster_iff_reachable (G : SimpleGraph V) :
    Cluster G ↔ ∀ u v, G.Reachable u v → u ≠ v → G.Adj u v := by
  constructor
  · intro hC u v ⟨p⟩
    induction p with
    | nil => intro h; exact (h rfl).elim
    | @cons u a v hadj p ih =>
      intro huv
      by_cases hav : a = v
      · subst hav; exact hadj
      · exact hC u a v hadj (ih hav) huv
  · intro h u v w huv hvw huw
    exact h u w (huv.reachable.trans hvw.reachable) huw

theorem occ_eq_explicit (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    occ G x =
      (∑ I ∈ univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)),
          (I.card : ℝ) * ∏ i ∈ I, x i) /
        ∑ I ∈ univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)), ∏ i ∈ I, x i := by
  rw [occ, Y, Z, S_def, S_def, sum_filter, sum_filter]
  congr 1 <;> apply sum_congr rfl <;> intro I _ <;>
    by_cases h : Indep G I <;> simp [h, (indep_iff_isIndepSet G I).symm, wt, mul_comm]

theorem sN_eq_explicit (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (v : V) :
    sN G x v = x v + ∑ u ∈ G.neighborFinset v, x u := by
  have : nb G v = insert v (G.neighborFinset v) := by
    ext u; simp [mem_nb, SimpleGraph.mem_neighborFinset]
  rw [sN, this, sum_insert (by simp)]

theorem bnd_eq_explicit (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    bnd G x = ∑ v, x v / (1 + (x v + ∑ u ∈ G.neighborFinset v, x u)) := by
  rw [bnd]; simp_rw [sN_eq_explicit G x]

/-- **Weighted Davies–Kang occupancy theorem.**  For nonnegative activities, the hard-core
occupancy is at least `∑ v, x v / (1 + ∑_{u ∈ N[v]} x u)`, with equality iff every connected
component of the subgraph induced on the positive-activity vertices is a clique. -/
theorem davies_kang_weighted (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) :
    ∑ v, x v / (1 + (x v + ∑ u ∈ G.neighborFinset v, x u)) ≤
        (∑ I ∈ univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)),
            (I.card : ℝ) * ∏ i ∈ I, x i) /
          ∑ I ∈ univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)), ∏ i ∈ I, x i ∧
      ((∑ I ∈ univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)),
            (I.card : ℝ) * ∏ i ∈ I, x i) /
          ∑ I ∈ univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)), ∏ i ∈ I, x i =
        ∑ v, x v / (1 + (x v + ∑ u ∈ G.neighborFinset v, x u)) ↔
        ∀ u v : ({v | 0 < x v} : Set V), (G.induce {v | 0 < x v}).Reachable u v → u ≠ v →
          (G.induce {v | 0 < x v}).Adj u v) := by
  rw [← occ_eq_explicit, ← bnd_eq_explicit, ← cluster_iff_reachable]
  exact occ_ge_bnd G x hx

/-- **Davies–Kang occupancy theorem (common activity).**  For every finite simple graph `G` and
every activity `λ > 0`, the expected size of a hard-core random independent set satisfies
`E|I| ≥ ∑ v, λ / (1 + (d(v) + 1) λ)`, with equality iff `G` is a disjoint union of cliques
(every connected component is complete). -/
theorem davies_kang_occupancy (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ}
    (hlam : 0 < lam) :
    ∑ v, lam / (1 + ((G.degree v : ℝ) + 1) * lam) ≤
        (∑ I ∈ univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)),
            (I.card : ℝ) * lam ^ I.card) /
          ∑ I ∈ univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)), lam ^ I.card ∧
      ((∑ I ∈ univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)),
            (I.card : ℝ) * lam ^ I.card) /
          ∑ I ∈ univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)), lam ^ I.card =
        ∑ v, lam / (1 + ((G.degree v : ℝ) + 1) * lam) ↔
        ∀ u v, G.Reachable u v → u ≠ v → G.Adj u v) := by
  have ho := occ_eq_explicit G (fun _ => lam)
  have hb := bnd_eq_explicit G (fun _ => lam)
  simp only [prod_const, sum_const, SimpleGraph.card_neighborFinset_eq_degree,
    nsmul_eq_mul] at ho hb
  have e : ∀ v, lam / (1 + (lam + (G.degree v : ℝ) * lam)) =
      lam / (1 + ((G.degree v : ℝ) + 1) * lam) := fun v => by ring_nf
  simp_rw [e] at hb
  rw [← ho, ← hb, ← cluster_iff_reachable]
  obtain ⟨h1, h2⟩ := occ_ge_bnd_pos G (fun _ => lam) (fun _ => hlam)
  exact ⟨h1, h2, fun h => cluster_occ_eq h (fun _ => hlam.le)⟩

end DaviesKangOccupancy

#print axioms DaviesKangOccupancy.davies_kang_occupancy
#print axioms DaviesKangOccupancy.davies_kang_weighted
