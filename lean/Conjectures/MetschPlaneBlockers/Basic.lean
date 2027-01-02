import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Metsch's conjecture on lines blocking the planes of `PG(5,q)`: definitions

The projective space `PG(n,q)` is modelled by the lattice of subspaces of an
`(n+1)`-dimensional vector space over a finite field `K` with `q` elements:
points, lines, planes and solids are the subspaces of vector-space dimension
`1`, `2`, `3` and `4`.  A family of lines *blocks the planes* if every plane
contains one of its lines.
-/

namespace MetschPlaneBlockers

open Module

/-- Metsch's number `F(q) = q^6 + 2q^4 + 2q^3 + 2q^2 + q`. -/
def metschF (q : ℕ) : ℕ := q ^ 6 + 2 * q ^ 4 + 2 * q ^ 3 + 2 * q ^ 2 + q

section Defs

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Every member of `S` is a projective line, i.e. a subspace of vector-space
dimension `2`. -/
def IsLineFamily (S : Finset (Submodule K V)) : Prop :=
  ∀ ℓ ∈ S, finrank K ℓ = 2

/-- Every projective plane (subspace of vector-space dimension `3`) contains a
member of `S`. -/
def BlocksPlanes (S : Finset (Submodule K V)) : Prop :=
  ∀ π : Submodule K V, finrank K π = 3 → ∃ ℓ ∈ S, ℓ ≤ π

end Defs

/-- **Metsch's conjecture** for the field `K`: every family of lines of
`PG(5,q) = ℙ(K⁶)` that blocks all planes has at least `F(q)` members, where
`q = |K|`. -/
def MetschConjecture (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ S : Finset (Submodule K (Fin 6 → K)), IsLineFamily S → BlocksPlanes S →
    metschF (Fintype.card K) ≤ S.card

section General

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Transport of blocking line families along a linear equivalence. -/
theorem transfer {V' : Type*} [AddCommGroup V'] [Module K V'] (e : V ≃ₗ[K] V')
    (S : Finset (Submodule K V)) (hS : IsLineFamily S) (hB : BlocksPlanes S) :
    IsLineFamily (S.image (Submodule.map (e : V →ₗ[K] V'))) ∧
      BlocksPlanes (S.image (Submodule.map (e : V →ₗ[K] V'))) ∧
      (S.image (Submodule.map (e : V →ₗ[K] V'))).card = S.card := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hℓ
    rw [LinearEquiv.finrank_map_eq]
    exact hS m hm
  · intro π hπ
    obtain ⟨m, hm, hmπ⟩ := hB (π.map (e.symm : V' →ₗ[K] V)) (by
      rw [LinearEquiv.finrank_map_eq]; exact hπ)
    refine ⟨m.map (e : V →ₗ[K] V'), Finset.mem_image_of_mem _ hm, ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.mp (hmπ hy)
    have : e y = z := by rw [← hzy]; simp
    rw [LinearEquiv.coe_coe, this]; exact hz
  · exact Finset.card_image_of_injective _
      (Submodule.map_injective_of_injective e.injective)

/-- Number of vectors of a subspace, as a `Finset` count. -/
theorem card_filter_mem [Fintype K] [Fintype V] [FiniteDimensional K V]
    (U : Submodule K V) [DecidablePred (· ∈ U)] :
    (Finset.univ.filter (· ∈ U)).card = Fintype.card K ^ finrank K U := by
  rw [← Nat.card_eq_fintype_card, ← Module.natCard_eq_pow_finrank]
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight (by simp))

end General

end MetschPlaneBlockers
