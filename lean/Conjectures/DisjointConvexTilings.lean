module

public import Conjectures.DisjointConvexTilings.EllOneRotund

/-!
# No Hilbert space has a disjoint tiling by convex bodies

This is the main module of the formalization of `results/disjoint-convex-tilings`. All results are
unconditional.

* `Basic`: convex bodies, tilings, regular points, rotund bodies, weakly compactly generated spaces.
* `Smooth`: Lemma 6 (`exists_smooth_point`, `exists_smoothPair`).
* `Directions`: Lemma 7 (`exists_representative`) and the variant used in the proof.
* `Main`, `TheoremOne`: Theorem 1 (`regularPoints_dense`).
* `Corollaries`: Corollaries 2, 3 and 4 (`flatPoints_dense`, `no_disjointTiling`,
  `no_rotundTiling`) and Remark 2 (`no_disjoint_seminorm_balls`).
* `Examples`: reflexive spaces, separable spaces and `c₀(Γ)` are weakly compactly generated; the
  Hilbert space case (`hilbert_no_disjointTiling`, `l2_no_disjointTiling`) and Corollary 5
  (`chebyshev_isolated`).
* `EllOne`, `EllOneRotund`: Remark 1 (`ell1_disjointTiling_balls`, `ell1_disjointTiling_rotund`,
  `ell1_conclusions_fail`).
-/

@[expose] public section

namespace DisjointConvexTilings

/-- Problem 6.2 of De Bernardi, Russo and Somaglia for an index set of cardinality continuum: the
Hilbert space `ℓ₂(ℝ)` has no disjoint tiling by convex bodies, bounded or not. -/
theorem l2_continuum_no_disjointTiling (T : Set (Set (lp (fun _ : ℝ => ℝ) 2))) :
    ¬ IsDisjointTiling T :=
  l2_no_disjointTiling ℝ T

open Set Metric Topology
open scoped Cardinal

/-- The second part of Question 3.4 of Klee has a negative answer: no Hilbert space is covered by
pairwise disjoint closed convex proper subsets with nonempty interior. -/
theorem hilbert_no_simple_covering (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : Set (Set E))
    (hT : ∀ C ∈ T, Convex ℝ C ∧ IsClosed C ∧ (interior C).Nonempty ∧ C ≠ univ)
    (hcov : ⋃₀ T = univ) : ¬ T.PairwiseDisjoint id := by
  intro hd
  have hnt : T.Nontrivial := by
    obtain ⟨C, hC, -⟩ := mem_sUnion.1 (hcov ▸ mem_univ (0 : E))
    obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem C).1 (hT C hC).2.2.2
    obtain ⟨C', hC', hx'⟩ := mem_sUnion.1 (hcov ▸ mem_univ x)
    exact ⟨C, hC, C', hC', fun h => hx (h ▸ hx')⟩
  exact hilbert_no_disjointTiling E T ⟨⟨hnt, fun C hC => ⟨(hT C hC).1, (hT C hC).2.1,
    (hT C hC).2.2.1⟩, hcov, fun C hC C' hC' hne => (hd hC hC' hne).mono interior_subset
    interior_subset⟩, hd⟩

/-- Every dense subset of `ℓ₂(Γ)` has at least `|Γ|` elements. For `Γ = ℝ` this shows that
`ℓ₂(ℝ)` has density at least the continuum, as Question 3.4 of Klee requires. -/
theorem l2_card_le_of_dense {Γ : Type*} {D : Set (lp (fun _ : Γ => ℝ) 2)} (hD : Dense D) :
    #Γ ≤ #D := by
  classical
  let e : Γ → lp (fun _ : Γ => ℝ) 2 := fun γ => lp.single 2 γ 1
  choose d hdD hd using fun γ => Metric.dense_iff.1 hD (e γ) (1 / 2) (by norm_num)
  refine Cardinal.mk_le_of_injective (f := fun γ => (⟨d γ, hd γ⟩ : D)) fun γ δ h => ?_
  have h' : d γ = d δ := congrArg Subtype.val h
  by_contra hne
  have h1 : dist (e γ) (e δ) < 1 := by
    have a := mem_ball.1 (hdD γ)
    have b := mem_ball.1 (hdD δ)
    rw [← h'] at b
    linarith [dist_triangle_left (e γ) (e δ) (d γ)]
  have h2 := lp.norm_apply_le_norm two_ne_zero (e γ - e δ) γ
  have h3 : (e γ - e δ) γ = 1 := by simp [e, hne]
  rw [h3, norm_one, ← dist_eq_norm] at h2
  linarith

end DisjointConvexTilings
