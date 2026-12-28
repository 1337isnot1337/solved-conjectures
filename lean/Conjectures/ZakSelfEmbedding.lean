import Conjectures.ZakSelfEmbedding.Levels

/-!
# Self-embedding of sparse graphs with few edges and small maximum degree

A graph `F` of order `n` with `e(F) + Δ(F) ≤ 2n - 7` need not embed in its complement:
`2K₄ ∪ 3K₁` and `3K₄ ∪ 2K₁` are counterexamples.  Here `SelfPacks F` says that some permutation of
the vertices maps every edge of `F` to a non-edge of `F`, `k4s r n` is the graph
`rK₄ ∪ (n - 4r)K₁`, and `IsException F` says that `F` is isomorphic to `k4s 2 11` or `k4s 3 14`.

* `counterexamples`: both graphs attain equality in the bound and do not embed.
* `bound_not_sufficient`: the bound does not imply that a graph embeds in its complement.
* `cliqueUnion_classification`, in `ZakSelfEmbedding.CliqueUnion`: among the graphs satisfying the
  bound whose components are complete, exactly the exceptions fail to embed.
* `classification`: the same holds for all graphs of order at most fourteen and for all graphs of
  maximum degree at most three.
* `selfPacks_of_card_le_ten`: eleven is the smallest order of a counterexample.

The proof of `classification` includes a finite search.  The searches are the theorems in the
modules `Cert01`, `Cert02`, ..., each evaluated by the kernel.
-/

namespace ZakSelfEmbedding

open SimpleGraph

/-- `2K₄ ∪ 3K₁` and `3K₄ ∪ 2K₁` satisfy `e + Δ = 2n - 7` and do not embed in their complements. -/
theorem counterexamples :
    ((k4s 2 11).edgeFinset.card + (k4s 2 11).maxDegree + 7 = 2 * 11 ∧ ¬ SelfPacks (k4s 2 11)) ∧
    ((k4s 3 14).edgeFinset.card + (k4s 3 14).maxDegree + 7 = 2 * 14 ∧ ¬ SelfPacks (k4s 3 14)) := by
  refine ⟨⟨?_, not_selfPacks_of_isException (Or.inl ⟨Iso.refl⟩)⟩,
    ⟨?_, not_selfPacks_of_isException (Or.inr ⟨Iso.refl⟩)⟩⟩
  · rw [k4s_two.1, k4s_two.2]
  · rw [k4s_three.1, k4s_three.2]

/-- The bound `e(F) + Δ(F) ≤ 2n - 7` does not imply that `F` embeds in its complement. -/
theorem bound_not_sufficient :
    ¬ ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
      F.edgeFinset.card + F.maxDegree + 7 ≤ 2 * n → SelfPacks F := fun h =>
  counterexamples.1.2 (h 11 (k4s 2 11) counterexamples.1.1.le)

variable {V : Type*} [Fintype V]

/-- Among the graphs with `e(F) + Δ(F) ≤ 2n - 7` which have order at most fourteen or maximum degree
at most three, exactly `2K₄ ∪ 3K₁` and `3K₄ ∪ 2K₁` do not embed in their complements. -/
theorem classification (F : SimpleGraph V) [DecidableRel F.Adj] [Fintype F.edgeSet]
    (h : F.edgeFinset.card + F.maxDegree + 7 ≤ 2 * Fintype.card V)
    (hn : Fintype.card V ≤ 14 ∨ F.maxDegree ≤ 3) : SelfPacks F ↔ ¬ IsException F := by
  classical
  refine ⟨fun hp he => not_selfPacks_of_isException he hp, fun he => ?_⟩
  by_contra hF
  have hb : ∀ x, esz F + F.degree x + 7 ≤ 2 * Fintype.card V := fun x => by
    have := F.degree_le_maxDegree x
    rw [esz_eq]
    omega
  by_cases h4 : ∃ x, 4 ≤ F.degree x
  · refine he (small_main (hn.resolve_right fun h3 => ?_) (fun x => ?_) ?_ hF)
    · obtain ⟨x, hx⟩ := h4
      have := F.degree_le_maxDegree x
      omega
    · convert hb x
    · obtain ⟨x, hx⟩ := h4
      exact ⟨x, by convert hx⟩
  · push Not at h4
    exact he (subcubic_main (fun x => by convert Nat.lt_succ_iff.mp (h4 x)) (by omega)
      (fun x => by convert hb x) hF)

/-- Every graph of order at most ten with `e(F) + Δ(F) ≤ 2n - 7` embeds in its complement. -/
theorem selfPacks_of_card_le_ten (F : SimpleGraph V) [DecidableRel F.Adj] [Fintype F.edgeSet]
    (h : F.edgeFinset.card + F.maxDegree + 7 ≤ 2 * Fintype.card V)
    (hn : Fintype.card V ≤ 10) : SelfPacks F := by
  refine (classification F h (Or.inl (by omega))).mpr ?_
  rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩) <;>
  · have := Fintype.card_congr e.toEquiv
    rw [Fintype.card_fin] at this
    omega

/-- Eleven is the least order of a counterexample to the bound `e(F) + Δ(F) ≤ 2n - 7`. -/
theorem isLeast_counterexample_order :
    IsLeast {n : ℕ | ∃ (F : SimpleGraph (Fin n)) (_ : DecidableRel F.Adj),
      F.edgeFinset.card + F.maxDegree + 7 ≤ 2 * n ∧ ¬ SelfPacks F} 11 := by
  refine ⟨⟨k4s 2 11, inferInstance, counterexamples.1.1.le, counterexamples.1.2⟩, ?_⟩
  rintro n ⟨F, _, h, hF⟩
  by_contra hn
  exact hF (selfPacks_of_card_le_ten F (by simpa using h) (by simp; omega))

/-- Every graph of maximum degree at most three embeds in its complement if its order is fifteen,
seventeen or at least nineteen.  No bound on the number of edges is needed. -/
theorem selfPacks_of_subcubic (F : SimpleGraph V) [DecidableRel F.Adj] (h : F.maxDegree ≤ 3)
    (hn : Fintype.card V = 15 ∨ Fintype.card V = 17 ∨ 19 ≤ Fintype.card V) : SelfPacks F := by
  classical
  have hD : ∀ x, F.degree x ≤ 3 := fun x => (F.degree_le_maxDegree x).trans h
  rcases hn with hn | hn | hn
  · exact t15 hn fun x => by convert hD x
  · exact t17 hn fun x => by convert hD x
  · exact selfPacks_of_degree (D := 3) (fun x => by convert hD x) (by omega)

end ZakSelfEmbedding
