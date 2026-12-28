import Conjectures.ListColourUniversal.Negative
import Conjectures.ListColourUniversal.Two
import Conjectures.ListColourUniversal.Larger

/-!
# Universal graphs for list-colourable graphs

Huynh, Mohar, Šámal, Thomassen and Wood asked whether for given `d` there is a universal graph for
the class of `d`-list-colourable graphs. All graphs are finite or countably infinite, a universal
graph belongs to the class, and it contains every member as a subgraph that need not be induced.

The answer is yes for `d ≤ 2` and no for `d ≥ 3` (`hasUniversalGraph_iff`). For `d ≥ 3` no countable
`d`-choosable graph contains even all `d`-choosable graphs of maximum degree at most `d + 2`
(`not_contains_bounded_degree`). For every `d` there are a number `k` and a countable
`k`-choosable graph that contains all countable `d`-choosable graphs (`exists_larger_lists`).

No published theorem is assumed. Alon's theorem on the choice number of graphs of large minimum
degree is proved in the form that is needed (`exists_degenerate`, `alon_choice_number`). The
classification of the 2-choosable graphs by Erdős, Rubin and Taylor is not used.
-/

namespace ListColourUniversal

open Finset
open scoped SimpleGraph

/-- Alon's theorem as cited in the written proof: for every `d` there is a `D` such that no nonempty
finite graph in which all degrees are larger than `D` is `d`-choosable. -/
theorem alon_choice_number (d : ℕ) : ∃ D, ∀ (V : Type*) [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, D < G.degree v) → ¬ Choosable G d := by
  obtain ⟨D, hD⟩ := exists_degenerate d
  refine ⟨D, fun V _ _ G _ hdeg hG => ?_⟩
  obtain ⟨v, -, hv⟩ := hD hG univ univ_nonempty
  have : {u ∈ ((univ : Finset V) : Set V) | G.Adj v u} = (G.neighborFinset v : Set V) := by
    ext u; simp
  rw [this, Set.ncard_coe_finset, SimpleGraph.card_neighborFinset_eq_degree] at hv
  exact absurd (hdeg v) (not_lt.2 hv)

/-- **The remark on small degrees.** For `d ≥ 3` and every countable `d`-choosable graph `U` there
is a countable `d`-choosable graph of maximum degree at most `d + 2` that is not contained
in `U`. -/
theorem not_contains_bounded_degree {d : ℕ} (hd : 3 ≤ d) {V : Type} [Countable V]
    (U : SimpleGraph V) (hU : Choosable U d) :
    ∃ (W : Type) (_ : Countable W) (G : SimpleGraph W), Choosable G d ∧
      (∀ v, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ d + 2) ∧ ¬ G ⊑ U := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨r, hr⟩ := exists_roundGraph_not_isContained.{0} e
  obtain ⟨y, hy⟩ := hr U hU
  exact ⟨_, inferInstance, roundGraph y, roundGraph_choosable y, roundGraph_degree y, hy⟩

/-- There is no universal graph for lists of size at least three. -/
theorem not_hasUniversalGraph {d : ℕ} (hd : 3 ≤ d) : ¬ HasUniversalGraph d := by
  rintro ⟨V, _, U, hU, hcon⟩
  obtain ⟨W, _, G, hG, -, hGU⟩ := not_contains_bounded_degree hd U hU
  exact hGU (hcon W G hG)

/-- The graph with countably many vertices and no edges is universal for `d = 1`. -/
theorem bot_isUniversal : IsUniversal (⊥ : SimpleGraph ℕ) 1 := by
  refine ⟨Degenerate.choosable (D := 0) fun S hS => ⟨hS.choose, hS.choose_spec, by simp⟩,
    fun W _ G hG => ?_⟩
  obtain ⟨e, he⟩ := Countable.exists_injective_nat W
  obtain ⟨f, hf⟩ := hG (fun _ => {0}) fun _ => rfl
  refine ⟨⟨⟨e, fun {u v} huv => ?_⟩, he⟩⟩
  exact absurd ((mem_singleton.1 (hf u)).trans (mem_singleton.1 (hf v)).symm) (f.valid huv)

/-- For lists of size at most two there is a universal graph. For `d = 0` it has no vertices. -/
theorem hasUniversalGraph_of_le_two {d : ℕ} (hd : d ≤ 2) : HasUniversalGraph d := by
  obtain rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  · refine ⟨Empty, inferInstance, ⊥, fun _ _ => ⟨SimpleGraph.Coloring.mk Empty.elim
      fun {u} => u.elim, fun v => v.elim⟩, fun W _ G hG => ?_⟩
    obtain ⟨f, hf⟩ := hG (fun _ => ∅) fun _ => rfl
    have hW : W → False := fun w => by simpa using hf w
    exact ⟨⟨⟨fun w => (hW w).elim, fun {u} => (hW u).elim⟩, fun u => (hW u).elim⟩⟩
  · exact ⟨ℕ, inferInstance, ⊥, bot_isUniversal⟩
  · exact ⟨_, inferInstance, twoGraph, twoGraph_isUniversal⟩

/-- **Theorem.** The class of finite or countably infinite `d`-list-colourable graphs has a
universal graph if and only if `d ≤ 2`. -/
theorem hasUniversalGraph_iff (d : ℕ) : HasUniversalGraph d ↔ d ≤ 2 :=
  ⟨fun h => by
    by_contra hd
    exact not_hasUniversalGraph (by omega) h, hasUniversalGraph_of_le_two⟩

/-- Longer lists are easier. -/
theorem Choosable.mono {V : Type*} {G : SimpleGraph V} {d k : ℕ} (h : Choosable G d)
    (hdk : d ≤ k) : Choosable G k :=
  fun L hL => h.of_le_card L fun v => by rw [hL v]; exact hdk

/-- The complete graph on `d + 1` vertices is not `d`-choosable. -/
theorem not_choosable_top (d : ℕ) : ¬ Choosable (⊤ : SimpleGraph (Fin (d + 1))) d := by
  intro h
  obtain ⟨f, hf⟩ := h (fun _ => range d) fun _ => card_range d
  have hinj : Function.Injective f := fun u v huv => by
    by_contra hne
    exact f.valid ((SimpleGraph.top_adj u v).2 hne) huv
  have := card_le_card_of_injOn (s := univ) (t := range d) f (fun v _ => hf v) hinj.injOn
  simp at this

lemma backGraph_degenerate (k : ℕ) : Degenerate (backGraph k) k := by
  refine fun S hS => ⟨S.max' hS, S.max'_mem hS, ?_⟩
  refine le_trans ?_ (card_back_le k (S.max' hS))
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (finite_toSet _)
  rintro u ⟨hu, h | h⟩
  · exact absurd (lt_of_mem_back h) (not_lt.2 (S.le_max' u hu))
  · exact h

/-- The remark on larger lists with the number of the written text: for every `d` there is a `D`
such that all `d`-choosable graphs are `D`-degenerate, and some countable `D`-degenerate graph,
which is therefore `(D + 1)`-choosable, contains all countable `d`-choosable graphs. -/
theorem exists_degenerate_larger_lists (d : ℕ) : ∃ (D : ℕ) (U : SimpleGraph ℕ),
    Degenerate U D ∧ Choosable U (D + 1) ∧ ∀ (W : Type*) (G : SimpleGraph W), Choosable G d →
      Degenerate G D ∧ (Countable W → G ⊑ U) := by
  obtain ⟨D, hD⟩ := exists_degenerate d
  refine ⟨(D + 1) ^ 2 + D, _, backGraph_degenerate _, backGraph_choosable _, fun W G hG =>
    ⟨fun S hS => ?_, fun _ => (hD hG).isContained⟩⟩
  obtain ⟨v, hv, h⟩ := hD hG S hS
  exact ⟨v, hv, h.trans (Nat.le_add_left _ _)⟩

/-- The list size in the remark on larger lists can be taken larger than `d`. -/
theorem exists_larger_lists_lt (d : ℕ) : ∃ (k : ℕ) (U : SimpleGraph ℕ), d < k ∧ Choosable U k ∧
    ∀ (W : Type*) [Countable W] (G : SimpleGraph W), Choosable G d → G ⊑ U := by
  obtain ⟨k, U, hU, h⟩ := exists_larger_lists d
  exact ⟨max k (d + 1), U, lt_max_of_lt_right (Nat.lt_succ_self d), hU.mono (le_max_left _ _), h⟩

/-- For `d ≥ 3` the list size in the remark on larger lists has to be larger than `d`. -/
theorem lt_of_contains_choosable {d k : ℕ} (hd : 3 ≤ d) {V : Type} [Countable V]
    {U : SimpleGraph V} (hU : Choosable U k)
    (h : ∀ (W : Type) [Countable W] (G : SimpleGraph W), Choosable G d → G ⊑ U) : d < k := by
  by_contra! hk
  exact not_hasUniversalGraph hd ⟨V, inferInstance, U, hU.mono hk, h⟩

/-- Universality does not depend on the universe of the vertex types. -/
theorem IsUniversal.contains {V : Type} {U : SimpleGraph V} {d : ℕ} (hU : IsUniversal U d)
    {W : Type*} [Countable W] (G : SimpleGraph W) (hG : Choosable G d) : G ⊑ U := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat W
  let i : W ≃ Set.range e := Equiv.ofInjective e he
  let H : SimpleGraph (Set.range e) := G.comap i.symm
  obtain ⟨φ⟩ := hU.2 _ H (hG.of_hom (⟨i.symm, fun h => h⟩ : H →g G) i.symm.injective)
  refine ⟨⟨⟨fun w => φ (i w), fun {u v} huv => φ.toHom.map_adj ?_⟩,
    φ.injective.comp i.injective⟩⟩
  change G.Adj (i.symm (i u)) (i.symm (i v))
  simpa using huv

end ListColourUniversal
