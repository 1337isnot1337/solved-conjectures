import Conjectures.AcyclicGenusUniversal.Bound
import Conjectures.AcyclicGenusUniversal.Product
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A universal graph for Euler genus `g` with small acyclic chromatic number

This file proves the theorem of `results/acyclic-genus-universal/PROOF.md`. Let `a(g)` be the largest
acyclic chromatic number of a finite graph of Euler genus at most `g`.

* `exists_universal`: for every `g` there is a countable graph with acyclic chromatic number at most
  `a(g) + 21` that contains every finite or countable graph of Euler genus at most `g` as an induced
  subgraph.
* `maxAcyclic_le_of_contains`: a graph that contains all finite graphs of Euler genus at most `g` has acyclic
  chromatic number at least `a(g)`.
* `exists_universal_planar`: for planar graphs 21 colours suffice.
* `question_answer`: there are universal graphs with `O(g ^ (4 / 7))` colours, and this is `o(g)`.

The lemmas are `lemma_one` (gluing), `lemma_two` (planar graphs), `lemma_three` and `lemma_four`. The bound
`a(g) = O(g ^ (4 / 7))` of Alon, Mohar and Sanders is proved in `maxAcyclic_le_rpow`. No published theorem
is assumed.

Euler genus is defined with cellular embeddings in
`Conjectures.TreeAlphaFragileIndependenceDegeneracy.Surface`. A countable graph has Euler genus at most `g`
here if all its finite subgraphs have.
-/

namespace AcyclicGenusUniversal

open SimpleGraph TreeAlphaFragileIndependenceDegeneracy Filter Asymptotics

universe u

/-- **Theorem.** For every `g` there is a countable graph with acyclic chromatic number at most `a(g) + 21`
that contains every finite or countable graph of Euler genus at most `g` as an induced subgraph. -/
theorem exists_universal (g : ℕ) :
    ∃ (U : Type) (_ : Countable U) (Γ : SimpleGraph U),
      acyclicChromaticNumber Γ ≤ (maxAcyclic g + 21 : ℕ) ∧
      ∀ (V : Type u) [Countable V] (G : SimpleGraph V), GenusAtMost G g → Nonempty (G ↪g Γ) :=
  lemma_one _ (fun _ G => GenusAtMost G g) fun _ _ _ hG => lemma_four hG

/-- Every graph that contains all finite graphs of Euler genus at most `g` has acyclic chromatic number at
least `a(g)`. -/
theorem maxAcyclic_le_of_contains {U : Type*} (Γ : SimpleGraph U) (g : ℕ)
    (h : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), EulerGenusAtMost G g → G ⊑ Γ) :
    (maxAcyclic g : ℕ∞) ≤ acyclicChromaticNumber Γ := by
  obtain ⟨n, G, hG, hk⟩ := (isGreatest_maxAcyclic g).1
  rw [← hk]
  exact le_iInf₂ fun l hl => acyclicChromaticNumber_le_iff.2 (hl.of_isContained (h n G hG))

/-- There is a countable graph with acyclic chromatic number at most 21 that contains every finite or
countable planar graph as an induced subgraph. -/
theorem exists_universal_planar :
    ∃ (U : Type) (_ : Countable U) (Γ : SimpleGraph U), acyclicChromaticNumber Γ ≤ (21 : ℕ) ∧
      ∀ (V : Type u) [Countable V] (G : SimpleGraph V), IsPlanar G → Nonempty (G ↪g Γ) :=
  lemma_one _ (fun _ G => IsPlanar G) fun _ _ _ hG => lemma_two hG

/-- `a(g) + 21 = O(g ^ (4 / 7))`. -/
theorem isBigO_maxAcyclic :
    (fun g : ℕ => ((maxAcyclic g + 21 : ℕ) : ℝ)) =O[atTop] fun g : ℕ => (g : ℝ) ^ (4 / 7 : ℝ) := by
  refine IsBigO.of_bound 2133 ((eventually_ge_atTop 1).mono fun g hg => ?_)
  have h1 := maxAcyclic_le_rpow hg
  have h2 : (1 : ℝ) ≤ (g : ℝ) ^ (4 / 7 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hg) (by norm_num)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast
  linarith

/-- **Answer to the question.** There is a function `f` with `f(g) = O(g ^ (4 / 7))`, and so
`f(g) = o(g)`, such that for every `g` some countable graph with acyclic chromatic number at most `f(g)`
contains every finite or countable graph of Euler genus at most `g` as an induced subgraph. -/
theorem question_answer :
    ∃ f : ℕ → ℕ, ((fun g => (f g : ℝ)) =O[atTop] fun g : ℕ => (g : ℝ) ^ (4 / 7 : ℝ)) ∧
      ((fun g => (f g : ℝ)) =o[atTop] fun g : ℕ => (g : ℝ)) ∧
      ∀ g, ∃ (U : Type) (_ : Countable U) (Γ : SimpleGraph U), acyclicChromaticNumber Γ ≤ f g ∧
        ∀ (V : Type u) [Countable V] (G : SimpleGraph V), GenusAtMost G g → Nonempty (G ↪g Γ) := by
  refine ⟨fun g => maxAcyclic g + 21, isBigO_maxAcyclic, isBigO_maxAcyclic.trans_isLittleO ?_,
    exists_universal⟩
  refine (isLittleO_iff_tendsto' ((eventually_ge_atTop 1).mono fun g hg h => ?_)).2 ?_
  · rw [Nat.cast_eq_zero.1 h] at hg
    exact absurd hg (by norm_num)
  · refine ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 / 7 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ((eventually_ge_atTop 1).mono fun g hg => ?_)
    have hg' : (0 : ℝ) < g := by exact_mod_cast hg
    show (g : ℝ) ^ (-(3 / 7) : ℝ) = (g : ℝ) ^ (4 / 7 : ℝ) / g
    rw [show (-(3 / 7) : ℝ) = 4 / 7 - 1 by norm_num, Real.rpow_sub_one hg'.ne']

/-- A graph has Euler genus at most `g` exactly if this holds for all finite graphs that it contains, induced
or not. -/
theorem genusAtMost_iff_contained {V : Type*} {G : SimpleGraph V} {g : ℕ} :
    GenusAtMost G g ↔ ∀ (n : ℕ) (H : SimpleGraph (Fin n)), H ⊑ G → EulerGenusAtMost H g := by
  classical
  constructor
  · rintro h n H ⟨f⟩
    refine (h (Finset.univ.image f)).mono ⟨⟨⟨fun x => ⟨f x, by simp⟩, fun h => f.toHom.map_adj h⟩,
      fun x y h => f.injective (congrArg Subtype.val h)⟩⟩
  · intro h s
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (s : Set V)
    let i := Iso.map e (G.induce (s : Set V))
    exact (h n _ (i.symm.toEmbedding.isContained.trans (Embedding.induce _).isContained)).mono
      i.toEmbedding.isContained

/-- The complete graph on eight vertices has Euler genus at least two. So the genus condition is a genuine
restriction, and `IsPlanar` does not hold for all graphs. -/
theorem two_le_genus_eight {g : ℕ} (h : EulerGenusAtMost (⊤ : SimpleGraph (Fin 8)) g) : 2 ≤ g := by
  classical
  have h1 := card_edgeSet_le h
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two,
    Nat.card_eq_fintype_card, Fintype.card_fin, show Nat.choose 8 2 = 28 from rfl] at h1
  omega

/-- The intermediate claim in the written proof of Lemma 3: a graph of Euler genus at most `g` has at most
`g` pairwise disjoint finite nonplanar subgraphs. -/
theorem card_disjoint_nonplanar_le {V ι : Type*} {G : SimpleGraph V} {g : ℕ} (hG : GenusAtMost G g)
    (I : Finset ι) (T : ι → Finset V) (hT : ∀ i ∈ I, ¬ EulerGenusAtMost (G.induce (T i : Set V)) 0)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (T i) (T j)) : I.card ≤ g := by
  classical
  -- the subgraph on the union
  have key : ∀ (g : ℕ) (I : Finset ι) (U : Finset V), EulerGenusAtMost (G.induce (U : Set V)) g →
      (∀ i ∈ I, T i ⊆ U ∧ ¬ EulerGenusAtMost (G.induce (T i : Set V)) 0) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (T i) (T j)) → I.card ≤ g := by
    intro g
    induction g with
    | zero =>
      intro I U hU h _
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      obtain ⟨h1, h2⟩ := h i hi
      exact h2 (hU.mono ⟨⟨⟨fun x => ⟨x.1, h1 x.2⟩, fun h => h⟩, fun x y h =>
        Subtype.ext (congrArg (fun x => x.1) h)⟩⟩)
    | succ g ih =>
      intro I U hU h hd
      rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · simp
      obtain ⟨h1, h2⟩ := h i hi
      let T' : Set (U : Set V) := {x | x.1 ∈ T i}
      have h3 : ¬ EulerGenusAtMost ((G.induce (U : Set V)).induce T') 0 := fun h => h2 (h.mono
        ⟨⟨⟨fun x => ⟨⟨x.1, h1 x.2⟩, x.2⟩, fun h => h⟩, fun x y h =>
          Subtype.ext (congrArg (fun x => x.1.1) h)⟩⟩)
      have h4 : EulerGenusAtMost (G.induce ((U \ T i : Finset V) : Set V)) g :=
        (genus_cut hU h3).mono ⟨⟨⟨fun x => ⟨⟨x.1, (Finset.mem_sdiff.1 x.2).1⟩,
          (Finset.mem_sdiff.1 x.2).2⟩, fun h => h⟩, fun x y h =>
            Subtype.ext (congrArg (fun x => x.1.1) h)⟩⟩
      have h5 := ih (I.erase i) _ h4 (fun j hj => by
        obtain ⟨h6, h7⟩ := Finset.mem_erase.1 hj
        exact ⟨Finset.subset_sdiff.2 ⟨(h j h7).1, hd j h7 i hi h6⟩, (h j h7).2⟩)
        fun a ha b hb => hd a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
      have := Finset.card_erase_add_one hi
      omega
  exact key g I (I.biUnion T) (hG _) (fun i hi => ⟨Finset.subset_biUnion_of_mem T hi, hT i hi⟩) hd

/-- The theorem and the lower bound together: some countable graph contains all finite and countable graphs of
Euler genus at most `g` as induced subgraphs and has acyclic chromatic number between `a(g)` and
`a(g) + 21`. -/
theorem universal_bounds (g : ℕ) :
    ∃ (U : Type) (_ : Countable U) (Γ : SimpleGraph U),
      (maxAcyclic g : ℕ∞) ≤ acyclicChromaticNumber Γ ∧
      acyclicChromaticNumber Γ ≤ (maxAcyclic g + 21 : ℕ) ∧
      ∀ (V : Type u) [Countable V] (G : SimpleGraph V), GenusAtMost G g → Nonempty (G ↪g Γ) := by
  obtain ⟨U, hU, Γ, h1, h2⟩ := exists_universal.{u} g
  refine ⟨U, hU, Γ, maxAcyclic_le_of_contains Γ g fun n G hG => ?_, h1, h2⟩
  let i := Iso.map (Equiv.ulift.{u} (α := Fin n)).symm G
  obtain ⟨f⟩ := h2 _ (G.map (Equiv.ulift.{u} (α := Fin n)).symm.toEmbedding)
    (GenusAtMost.of_finite (hG.mono i.symm.toEmbedding.isContained))
  exact i.toEmbedding.isContained.trans f.isContained

end AcyclicGenusUniversal
