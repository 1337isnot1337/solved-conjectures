module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Tilings by convex bodies: definitions and weakly compact sets

All spaces are real. A convex body is a closed convex set with nonempty interior, possibly
unbounded. A tiling is a covering by at least two convex bodies with pairwise disjoint interiors.
-/

@[expose] public section

namespace DisjointConvexTilings

open Set Metric Topology Pointwise

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A closed convex set with nonempty interior. It may be unbounded. -/
structure IsConvexBody (C : Set X) : Prop where
  convex : Convex ℝ C
  isClosed : IsClosed C
  nonempty_interior : (interior C).Nonempty

/-- A covering by at least two convex bodies with pairwise disjoint interiors. -/
structure IsTiling (T : Set (Set X)) : Prop where
  nontrivial : T.Nontrivial
  body : ∀ C ∈ T, IsConvexBody C
  cover : ⋃₀ T = univ
  interiors_disjoint : T.PairwiseDisjoint interior

/-- A tiling whose tiles themselves are pairwise disjoint. -/
structure IsDisjointTiling (T : Set (Set X)) : Prop extends IsTiling T where
  tiles_disjoint : T.PairwiseDisjoint id

/-- The union of the boundaries of all tiles. -/
def boundarySet (T : Set (Set X)) : Set X := ⋃ C ∈ T, frontier C

/-- A point of the boundary set with a neighbourhood that meets only finitely many tiles. -/
def IsRegularPoint (T : Set (Set X)) (x : X) : Prop :=
  x ∈ boundarySet T ∧ ∃ W ∈ 𝓝 x, {C ∈ T | (C ∩ W).Nonempty}.Finite

/-- A convex body whose boundary contains no segment of positive length. -/
def IsRotund (C : Set X) : Prop :=
  IsConvexBody C ∧ ∀ x y : X, segment ℝ x y ⊆ frontier C → x = y

/-- Compactness in the weak topology. -/
def IsWeaklyCompact (K : Set X) : Prop := IsCompact (toWeakSpace ℝ X '' K)

variable (X) in
/-- `X` is weakly compactly generated: the closed linear span of some weakly compact set. -/
def IsWCG : Prop :=
  ∃ K : Set X, IsWeaklyCompact K ∧ closure (Submodule.span ℝ K : Set X) = univ

lemma continuous_weak_apply (φ : X →L[ℝ] ℝ) :
    Continuous fun x : WeakSpace ℝ X => φ ((toWeakSpace ℝ X).symm x) :=
  WeakBilin.eval_continuous (topDualPairing ℝ X).flip φ

lemma IsWeaklyCompact.exists_bound {K : Set X} (hK : IsWeaklyCompact K) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ K, ‖x‖ ≤ M := by
  obtain ⟨M, hM⟩ := banach_steinhaus
    (g := fun x : K => NormedSpace.inclusionInDoubleDual ℝ X (x : X)) (fun φ => by
      obtain ⟨M, hM⟩ := (hK.image (continuous_weak_apply φ)).isBounded.exists_norm_le
      exact ⟨M, fun x => hM _ ⟨_, ⟨x, x.2, rfl⟩, by simp⟩⟩)
  refine ⟨max M 1, by positivity, fun x hx => ?_⟩
  have h := hM ⟨x, hx⟩
  rw [show ‖NormedSpace.inclusionInDoubleDual ℝ X x‖ = ‖x‖ from
    (NormedSpace.inclusionInDoubleDualLi (E := X) ℝ).norm_map x] at h
  exact h.trans (le_max_left _ _)

lemma isClosed_weak_image {S : Set X} (hS : Convex ℝ S) (hc : IsClosed S) :
    IsClosed (toWeakSpace ℝ X '' S) := by
  rw [← hc.closure_eq, hS.toWeakSpace_closure ℝ]
  exact isClosed_closure

lemma IsWeaklyCompact.inter_convex {K S : Set X} (hK : IsWeaklyCompact K) (hS : Convex ℝ S)
    (hc : IsClosed S) : IsWeaklyCompact (K ∩ S) := by
  rw [IsWeaklyCompact, image_inter (toWeakSpace ℝ X).injective]
  exact hK.inter_right (isClosed_weak_image hS hc)

end DisjointConvexTilings
