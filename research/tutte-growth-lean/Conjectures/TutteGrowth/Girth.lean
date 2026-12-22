import Conjectures.TutteGrowth.Limit
import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# From ordinary graph girth to the local hypotheses

A detour avoiding the given edge can be shortened to a path without adding
edges. Restoring the edge would then give a circuit of forbidden length.
The use of extended girth includes forests without a separate convention.
-/

namespace TutteGrowth

open SimpleGraph Finset

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {x y : V} {n L d : ℕ} {E : Finset (Sym2 V)}

theorem Within.walk (h : Within E n x y) (hs : E ⊆ G.edgeFinset) :
    ∃ p : G.Walk x y, p.length ≤ n ∧ ∀ e ∈ p.edges, e ∈ E := by
  induction h with
  | refl => exact ⟨.nil, by simp, by simp⟩
  | @step n a b c e _ ih =>
    obtain ⟨p, hp, he⟩ := ih
    have he' : G.Adj a b := G.mem_edgeSet.mp (mem_edgeFinset.mp (hs e))
    refine ⟨.cons he' p, by simpa using hp, ?_⟩
    intro f hf
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hf
    exact hf.elim (fun h => h ▸ e) (he f)

theorem walk_within (p : G.Walk x y) : Within G.edgeFinset p.length x y := by
  induction p with
  | nil => exact .refl
  | cons h _ ih => exact .step (mem_edgeFinset.mpr (G.mem_edgeSet.mpr h)) ih

variable [DecidableEq V]

theorem no_detour (hg : (↑(L + 1) : ℕ∞) < G.egirth) (e : s(x, y) ∈ G.edgeFinset) :
    ¬ Within (G.edgeFinset.erase s(x, y)) L x y := by
  intro h
  obtain ⟨p, hp, he⟩ := h.walk (erase_subset _ _)
  have adj : G.Adj y x := (show G.Adj x y from G.mem_edgeSet.mp (mem_edgeFinset.mp e)).symm
  have hm : s(y, x) ∉ p.bypass.edges := by
    intro hm
    rw [Sym2.eq_swap] at hm
    exact notMem_erase _ _ (he _ (p.edges_bypass_subset_edges hm))
  have hc : (p.bypass.cons adj).IsCircuit :=
    ⟨p.bypass_isPath.isTrail.cons adj hm, by simp⟩
  apply hg.not_ge
  refine hc.egirth_le_length.trans ?_
  have hb := p.length_bypass_le_length.trans hp
  exact_mod_cast (show (p.bypass.cons adj).length ≤ L + 1 by simpa using hb)


theorem geometry_of_girth (hr : G.IsRegularOfDegree d) (hg : (↑(L + 1) : ℕ∞) < G.egirth)
    (v : V) : Geometry G.edgeFinset v d d L := by
  have hn (u : V) : (nbr G.edgeFinset u).card = d := by
    have he : nbr G.edgeFinset u = G.neighborFinset u := by
      ext t
      rw [mem_nbr, mem_edgeFinset, mem_neighborFinset]
      rfl
    rw [he]
    exact hr u
  exact ⟨hn v, fun x _ _ => hn x, fun _ _ _ e => no_detour hg e⟩

theorem Regime.regular_limit {w c z K : ℝ} (p : Regime w c z K) (hc : c ≤ 1)
    (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.Connected → G.IsRegularOfDegree d → (↑N : ℕ∞) < G.egirth →
      ∀ v, 0 < W₀ w c ⊥ G.edgeFinset (fun _ => z) v ∧
      |rho w c ⊥ G.edgeFinset (fun _ => z) v - treeValue w c z d d| < ε := by
  obtain ⟨L, hL⟩ := (p.ordinary_limit.{u} hc d d hε).exists
  refine ⟨L + 1, ?_⟩
  intro V _ _ G _ conn reg hg v
  apply hL (geometry_of_girth reg hg v)
  intro x
  obtain ⟨q⟩ := conn.preconnected v x
  exact (walk_within q).join

end TutteGrowth
