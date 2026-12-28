import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.Convex.Topology

/-!
# Convex tilings, supporting cones and flats

The objects of the Klee-Tricot conjecture: tilings of a real topological vector space by closed
convex sets with nonempty interior, the cone of linear functionals that attain their maximum over a
tile at a given point, and flats (translates of linear subspaces) with their codimension.
Dimensions are cardinals (`Module.rank`), so infinite dimensions are not confused with zero.
-/

namespace KleeTricotFlats

open Set Topology

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The cone of all linear functionals on `X` whose maximum on `C` is attained at `p`
(it is used for `p ∈ C`). -/
def suppCone (C : Set X) (p : X) : Set (X →ₗ[ℝ] ℝ) :=
  {g | ∀ x ∈ C, g x ≤ g p}

/-- The dimension of the supporting cone: the dimension of its linear span. -/
noncomputable def suppDim (C : Set X) (p : X) : Cardinal :=
  Module.rank ℝ (Submodule.span ℝ (suppCone C p))

/-- `C` contains a translate `x + M` of the linear subspace `M`. -/
def ContainsTranslate (C : Set X) (M : Submodule ℝ X) : Prop :=
  ∃ x : X, ∀ v ∈ M, x + v ∈ C

/-- The codimension of a linear subspace, as a cardinal. -/
noncomputable def codim (M : Submodule ℝ X) : Cardinal :=
  Module.rank ℝ (X ⧸ M)

/-- Every supporting cone of every tile has dimension at most `s`. -/
def HasOrderAtMost (𝒯 : Set (Set X)) (s : ℕ) : Prop :=
  ∀ C ∈ 𝒯, ∀ p ∈ C, suppDim C p ≤ s

variable [TopologicalSpace X]

/-- A body is a closed convex set with nonempty interior. -/
structure IsBody (C : Set X) : Prop where
  isClosed : IsClosed C
  convex : Convex ℝ C
  interior_nonempty : (interior C).Nonempty

/-- A tiling is a family of bodies that covers the space and has pairwise disjoint interiors. -/
structure IsTiling (𝒯 : Set (Set X)) : Prop where
  isBody : ∀ C ∈ 𝒯, IsBody C
  covers : ⋃₀ 𝒯 = univ
  disjoint : ∀ C ∈ 𝒯, ∀ D ∈ 𝒯, C ≠ D → Disjoint (interior C) (interior D)

variable (X) in
/-- The "at most" reading of the Klee-Tricot conjecture for the number `s` and the space `X`: in
every countable tiling of order at most `s`, every tile contains a flat of codimension at most
`s`. -/
def AtMostConjecture (s : ℕ) : Prop :=
  ∀ 𝒯 : Set (Set X), 𝒯.Countable → IsTiling 𝒯 → HasOrderAtMost 𝒯 s →
    ∀ C ∈ 𝒯, ∃ M : Submodule ℝ X, codim M ≤ s ∧ ContainsTranslate C M

variable [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]

/-- A point of a tile is not an interior point of another tile. -/
theorem IsTiling.notMem_interior {𝒯 : Set (Set X)} (h : IsTiling 𝒯) {C D : Set X} (hC : C ∈ 𝒯)
    (hD : D ∈ 𝒯) (hne : C ≠ D) {x : X} (hx : x ∈ C) : x ∉ interior D := by
  intro hxD
  have hb := h.isBody C hC
  have hcl : x ∈ closure (interior C) := by
    rw [hb.convex.closure_interior_eq_closure_of_nonempty_interior hb.interior_nonempty]
    exact subset_closure hx
  obtain ⟨y, hyD, hyC⟩ := mem_closure_iff.1 hcl _ isOpen_interior hxD
  exact Set.disjoint_left.1 (h.disjoint C hC D hD hne) hyC hyD

omit [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] in
theorem IsTiling.exists_mem {𝒯 : Set (Set X)} (h : IsTiling 𝒯) (x : X) : ∃ C ∈ 𝒯, x ∈ C := by
  have : x ∈ ⋃₀ 𝒯 := h.covers ▸ mem_univ x
  simpa using this

end KleeTricotFlats
