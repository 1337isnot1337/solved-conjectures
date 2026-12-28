import Conjectures.GirthCliqueFreeTargets.GirthSix
import Conjectures.GirthCliqueFreeTargets.TriangleFree

/-!
# Girth and homomorphisms into graphs without an infinite clique

Problem 10.1 of D. T. Soukup's list *Open problems around uncountable graphs* (L. Soukup) asks
whether for every non-bipartite graph `H` without an infinite clique and every `l` there is a graph
`G` of girth bigger than `l` with no homomorphism to `H`. The answer is yes for `l ≤ 5` and no for
`l ≥ 6` (`problem_10_1`).

* `theorem_1`: one countable graph without an infinite clique receives every graph of girth at least
  `7`. It is not bipartite (`target_not_isBipartite`).
* `theorem_2`: for every `H` without an infinite clique there is a graph of girth at least `6` with
  no homomorphism to `H`.
* `theorem_3`: every graph of girth at least `13` maps to Henson's universal triangle-free graph,
  and for every triangle-free `H` there is a graph of girth `12` with no homomorphism to `H`.
* `nonempty_hom_of_clique`: a graph with an infinite clique receives every graph without a
  four-cycle, so the clique condition is needed for `l ≥ 4` (`clique_condition_necessary`).

The girth is `SimpleGraph.egirth`, which is infinite for forests. A graph `H` has no infinite clique
if `(⊤ : SimpleGraph ℕ).Free H`. Graphs have vertices in an arbitrary universe, so they may have any
cardinality. No published theorem is assumed.
-/

namespace GirthCliqueFreeTargets

universe u v

open scoped SimpleGraph

/-- **Theorem 1.** The countable graph `target` has no infinite clique, and every graph of girth at
least `7`, of any cardinality, has a homomorphism to it. The graph `target` does not depend on the
universe of the vertices. -/
theorem theorem_1 : Countable Label ∧ (⊤ : SimpleGraph ℕ).Free target ∧
    ∀ (V : Type u) (G : SimpleGraph V), 7 ≤ G.egirth → Nonempty (G →g target) :=
  ⟨inferInstance, target_free, fun _ G hG => nonempty_hom_target G hG⟩

/-- **Theorem 2.** For every graph `H` without an infinite clique there is a graph of girth at least
`6` with no homomorphism to `H`. -/
theorem theorem_2 {W : Type u} (H : SimpleGraph W) (hH : (⊤ : SimpleGraph ℕ).Free H) :
    ∃ (V : Type u) (G : SimpleGraph V), 6 ≤ G.egirth ∧ IsEmpty (G →g H) :=
  exists_girth_six H hH

/-- **Theorem 3.** Henson's graph `hensonGraph` is countable, triangle-free and has the extension
property. Every graph of girth at least `13`, of any cardinality, has a homomorphism to it. For
every triangle-free graph `H` there is a graph of girth `12` with no homomorphism to `H`. -/
theorem theorem_3 : IsHenson hensonGraph ∧
    (∀ (V : Type u) (G : SimpleGraph V), 13 ≤ G.egirth → Nonempty (G →g hensonGraph)) ∧
    ∀ (W : Type v) (H : SimpleGraph W), H.CliqueFree 3 →
      ∃ (V : Type v) (G : SimpleGraph V), G.egirth = 12 ∧ IsEmpty (G →g H) :=
  ⟨isHenson_hensonGraph, fun _ G hG => nonempty_hom_henson isHenson_hensonGraph G hG,
    fun _ H hH => exists_girth_twelve H hH⟩

/-- The graph `target` is not bipartite, because it receives graphs of girth `12` that have no
homomorphism to the complete graph on two vertices. -/
theorem target_not_isBipartite : ¬ target.IsBipartite := by
  rintro ⟨c⟩
  obtain ⟨V, G, hG, hno⟩ := exists_girth_twelve (⊤ : SimpleGraph (Fin 2))
    (SimpleGraph.cliqueFree_of_card_lt (by simp))
  obtain ⟨f⟩ := nonempty_hom_target G (by rw [hG]; decide)
  exact hno.false (c.comp f)

/-- If `H` contains the infinite complete graph, then every graph without a four-cycle has a
homomorphism to `H`. -/
theorem nonempty_hom_of_clique {W : Type v} {H : SimpleGraph W} (hH : (⊤ : SimpleGraph ℕ) ⊑ H)
    {V : Type u} (G : SimpleGraph V) (hG : NoFourCycle G) : Nonempty (G →g H) := by
  obtain ⟨c⟩ := exists_nat_coloring hG
  obtain ⟨f⟩ := hH
  exact ⟨f.toHom.comp c⟩

/-- For `l ≥ 4` the condition that `H` has no infinite clique cannot be dropped in the problem: if
for some graph of girth bigger than `l` there is no homomorphism to `H`, then `H` has no infinite
clique. -/
theorem clique_condition_necessary {l : ℕ} (hl : 4 ≤ l) {W : Type v} {H : SimpleGraph W}
    (h : ∃ (V : Type u) (G : SimpleGraph V), (l : ℕ∞) < G.egirth ∧ IsEmpty (G →g H)) :
    (⊤ : SimpleGraph ℕ).Free H := by
  intro hH
  obtain ⟨V, G, hG, hno⟩ := h
  refine hno.elim (nonempty_hom_of_clique hH G (noFourCycle_of_egirth ?_)).some
  exact le_trans (by exact_mod_cast Nat.succ_le_succ hl) (Order.add_one_le_of_lt hG)

/-- **Answer to Problem 10.1.** The statement "for every non-bipartite graph `H` without an infinite
clique there is a graph `G` of girth bigger than `l` with no homomorphism to `H`" is true exactly
for `l ≤ 5`. -/
theorem problem_10_1 (l : ℕ) :
    (∀ (W : Type u) (H : SimpleGraph W), ¬ H.IsBipartite → (⊤ : SimpleGraph ℕ).Free H →
      ∃ (V : Type u) (G : SimpleGraph V), (l : ℕ∞) < G.egirth ∧ IsEmpty (G →g H)) ↔ l ≤ 5 := by
  constructor
  · intro h
    by_contra hl
    let H : SimpleGraph (ULift.{u} Label) := target.comap ULift.down
    let up : target →g H := ⟨ULift.up, fun h => h⟩
    let down : H →g target := ⟨ULift.down, fun h => h⟩
    obtain ⟨V, G, hG, hno⟩ := h _ H
      (fun ⟨c⟩ => target_not_isBipartite ⟨c.comp up⟩)
      (fun ⟨f⟩ => target_free ⟨⟨down.comp f.toHom, ULift.down_injective.comp f.injective⟩⟩)
    refine hno.elim (up.comp (nonempty_hom_target G ?_).some)
    exact le_trans (by exact_mod_cast (show 7 ≤ l + 1 by omega)) (Order.add_one_le_of_lt hG)
  · intro hl W H _ hH
    obtain ⟨V, G, hG, hno⟩ := theorem_2 H hH
    exact ⟨V, G, lt_of_lt_of_le (by exact_mod_cast (show l < 6 by omega)) hG, hno⟩

/-- One graph refutes the statement of Problem 10.1 for every `l ≥ 6`, with graphs `G` in every
universe: `target` is countable, not bipartite and has no infinite clique, and every graph of girth
bigger than `l` has a homomorphism to it. -/
theorem target_counterexample : Countable Label ∧ ¬ target.IsBipartite ∧
    (⊤ : SimpleGraph ℕ).Free target ∧ ∀ l : ℕ, 6 ≤ l → ∀ (V : Type u) (G : SimpleGraph V),
      (l : ℕ∞) < G.egirth → Nonempty (G →g target) :=
  ⟨inferInstance, target_not_isBipartite, target_free, fun l hl _ G hG => nonempty_hom_target G
    (le_trans (by exact_mod_cast (show 7 ≤ l + 1 by omega)) (Order.add_one_le_of_lt hG))⟩

/-- The inclusion of one graph into the disjoint union. -/
def disjUnionCopy {ι : Type u} {V : ι → Type u} (G : ∀ i, SimpleGraph (V i)) (i : ι) :
    SimpleGraph.Copy (G i) (disjUnion G) :=
  ⟨⟨fun v => ⟨i, v⟩, fun h => DisjAdj.mk h⟩, sigma_mk_injective⟩

/-- Theorem 2 with girth exactly `6`: for every graph `H` without an infinite clique there is a
graph of girth `6` with no homomorphism to `H`. -/
theorem exists_girth_eq_six {W : Type u} (H : SimpleGraph W) (hH : (⊤ : SimpleGraph ℕ).Free H) :
    ∃ (V : Type u) (G : SimpleGraph V), G.egirth = 6 ∧ IsEmpty (G →g H) := by
  obtain ⟨V, G, hG, hno⟩ := theorem_2 H hH
  let K : SimpleGraph (ULift.{u} Label) := target.comap ULift.down
  let down : K →g target := ⟨ULift.down, fun h => h⟩
  let up : target →g K := ⟨ULift.up, fun h => h⟩
  obtain ⟨V', G', hG', hno'⟩ := theorem_2 K
    (fun ⟨f⟩ => target_free ⟨⟨down.comp f.toHom, ULift.down_injective.comp f.injective⟩⟩)
  -- a graph of girth at least `7` has a homomorphism to `target`, so `G'` has girth `6`
  have h6 : G'.egirth ≤ 6 := by
    by_contra h
    exact hno'.elim (up.comp (nonempty_hom_target G' (Order.add_one_le_of_lt (not_le.1 h))).some)
  let F : ULift.{u} Bool → Σ V : Type u, SimpleGraph V :=
    fun b => if b.down then ⟨V, G⟩ else ⟨V', G'⟩
  have hF : ∀ i, 6 ≤ (F i).2.egirth := by
    rintro ⟨_ | _⟩
    exacts [hG', hG]
  refine ⟨_, disjUnion fun i => (F i).2, le_antisymm ?_ (six_le_egirth_disjUnion hF), ⟨fun f => ?_⟩⟩
  · exact (SimpleGraph.IsContained.egirth_le
      ⟨disjUnionCopy (fun i => (F i).2) ⟨false⟩⟩).trans h6
  · exact hno.false (f.comp (disjUnionCopy (fun i => (F i).2) ⟨true⟩).toHom)

end GirthCliqueFreeTargets
