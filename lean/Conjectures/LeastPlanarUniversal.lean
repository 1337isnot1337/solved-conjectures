import Conjectures.LeastPlanarUniversal.Faces
import Conjectures.LeastPlanarUniversal.Removal
import Conjectures.LeastPlanarUniversal.Words

/-!
# There is no least graph containing every planar graph

Huynh, Mohar, Šámal, Thomassen and Wood asked whether there is a graph that contains every planar graph
and is a subgraph of every graph that contains every planar graph. Graphs are finite or countably
infinite, and subgraphs need not be induced. The answer is no.

* `Planar`, `Universal`: the definitions, in the files `Drawing` and `Removal`.
* `exists_two_universal`: there are two universal graphs such that no universal graph is contained in both.
* `no_least_universal`: the answer to the question.
* `exists_partner`: one of the two graphs can be any countable universal graph in which every three
  vertices have only finitely many common neighbours. `exists_universal_fewCommon` is Lemma 2.
* `exists_two_graphs`: the version for graphs without `K₅` and `K₃,₃` minors, which does not depend on
  the definition of planar graphs by drawings.
* `Universal.induce_compl`, `Universal.deleteEdges`: no universal graph is minimal, in the file `Removal`.

The other files contain the lemmas: `Edges` (Lemma 1), `GraphV` (Lemma 2), `Tube`, `TubePlanar`,
`Structure` and `Faces` (Lemma 3), `Continue` (Lemma 4), `Split` (Lemma 5), `UniversalU` (Lemma 6),
`GraphU` (Lemmas 7 and 8) and `Words` (the end of the proof).
-/

namespace LeastPlanarUniversal

open SimpleGraph

lemma FewCommon.of_iso {V V' : Type*} {H : SimpleGraph V} {H' : SimpleGraph V'} (h : FewCommon H)
    (e : H' ≃g H) : FewCommon H' := by
  intro u v w huv huw hvw
  have h1 := h (e u) (e v) (e w) (e.injective.ne huv) (e.injective.ne huw) (e.injective.ne hvw)
  exact (h1.preimage e.injective.injOn).subset fun x hx =>
    ⟨e.map_adj_iff.2 hx.1, e.map_adj_iff.2 hx.2.1, e.map_adj_iff.2 hx.2.2⟩

/-- A countable graph that contains a graph on `ℕ` is isomorphic to a graph on `ℕ`. -/
lemma exists_iso_nat {V : Type*} [Countable V] (H : SimpleGraph V) {G : SimpleGraph ℕ} (h : G ⊑ H) :
    ∃ H' : SimpleGraph ℕ, Nonempty (H' ≃g H) := by
  obtain ⟨f⟩ := h
  have : Infinite V := Infinite.of_injective f f.injective
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := V)
  exact ⟨H.comap e, ⟨Iso.comap e H⟩⟩

/-- Every graph `G_w` is planar. -/
theorem planar_wordGraph (w : ℕ → Bool) : Planar (wordGraph w) := planar_tube _

/-- **Lemma 2.** There is a universal graph in which every three vertices have only finitely many common
neighbours. It contains all countable graphs without `K₅` and `K₃,₃` minors. -/
theorem exists_universal_fewCommon : ∃ V : SimpleGraph ℕ, Universal V ∧ FewCommon V ∧
    ∀ {β : Type} [Countable β] (G : SimpleGraph β), MinorFree G → G ⊑ V := by
  obtain ⟨V, ⟨e⟩⟩ := exists_iso_nat capGraph (isContained_capGraph (planar_tube fun _ => 0).minorFree)
  have h : ∀ {β : Type} [Countable β] (G : SimpleGraph β), MinorFree G → G ⊑ V := fun G hG =>
    (isContained_capGraph hG).trans e.symm.isContained
  exact ⟨V, fun β _ G hG => h G hG.minorFree, capGraph_fewCommon.of_iso e, h⟩

/-- For every countable graph `V` in which every three vertices have only finitely many common neighbours
there is a graph `U` that contains all countable graphs without `K₅` and `K₃,₃` minors, such that no graph
that contains all graphs `G_w` is contained in both `U` and `V`. -/
theorem exists_partner_minorFree {β : Type*} [Countable β] {V : SimpleGraph β} (hV : FewCommon V) :
    ∃ U : SimpleGraph ℕ, (∀ {γ : Type} [Countable γ] (G : SimpleGraph γ), MinorFree G → G ⊑ U) ∧
      ∀ {α : Type*} (W : SimpleGraph α), (∀ w, wordGraph w ⊑ W) → ¬ (W ⊑ U ∧ W ⊑ V) := by
  obtain ⟨g, hg⟩ := not_contained_in_both hV
  obtain ⟨U, ⟨e⟩⟩ := exists_iso_nat (chainGraph g)
    (isContained_chainGraph g (planar_tube fun _ => 0).minorFree)
  exact ⟨U, fun G hG => (isContained_chainGraph g hG).trans e.symm.isContained,
    fun W hW h => hg W hW ⟨h.1.trans e.isContained, h.2⟩⟩

/-- Let `V` be a countable graph in which every three vertices have only finitely many common neighbours.
Then there is a universal graph `U` such that no universal graph is contained in both `U` and `V`. -/
theorem exists_partner {β : Type*} [Countable β] {V : SimpleGraph β} (hV : FewCommon V) :
    ∃ U : SimpleGraph ℕ, Universal U ∧
      ∀ {α : Type*} (W : SimpleGraph α), Universal W → ¬ (W ⊑ U ∧ W ⊑ V) := by
  obtain ⟨U, h1, h2⟩ := exists_partner_minorFree hV
  exact ⟨U, fun _ _ G hG => h1 G hG.minorFree, fun W hW => h2 W fun w => hW _ _ (planar_wordGraph w)⟩

/-- **Main theorem.** There are two universal graphs `U` and `V` such that no universal graph is contained
in both. -/
theorem exists_two_universal : ∃ U V : SimpleGraph ℕ, Universal U ∧ Universal V ∧
    ∀ {α : Type*} (W : SimpleGraph α), Universal W → ¬ (W ⊑ U ∧ W ⊑ V) := by
  obtain ⟨V, hV, hV', -⟩ := exists_universal_fewCommon
  obtain ⟨U, hU, h⟩ := exists_partner hV'
  exact ⟨U, V, hU, hV, h⟩

/-- **The answer to the question.** No graph contains every planar graph and is a subgraph of every
countable graph that contains every planar graph. -/
theorem no_least_universal : ¬ ∃ (α : Type*) (U₀ : SimpleGraph α), Universal U₀ ∧
    ∀ U : SimpleGraph ℕ, Universal U → U₀ ⊑ U := by
  rintro ⟨α, U₀, h0, h⟩
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_two_universal
  exact hUV U₀ h0 ⟨h U hU, h V hV⟩

/-- **The version with excluded minors.** There are two graphs `U` and `V` that contain every countable
graph without `K₅` and `K₃,₃` minors, such that no graph that contains the graph `G_w` for every infinite
word `w` is contained in both. -/
theorem exists_two_graphs : ∃ U V : SimpleGraph ℕ,
    (∀ {β : Type} [Countable β] (G : SimpleGraph β), MinorFree G → G ⊑ U ∧ G ⊑ V) ∧
      ∀ {α : Type*} (W : SimpleGraph α), (∀ w, wordGraph w ⊑ W) → ¬ (W ⊑ U ∧ W ⊑ V) := by
  obtain ⟨V, -, hV, hV'⟩ := exists_universal_fewCommon
  obtain ⟨U, hU, h⟩ := exists_partner_minorFree hV
  exact ⟨U, V, fun G hG => ⟨hU G hG, hV' G hG⟩, h⟩

end LeastPlanarUniversal
