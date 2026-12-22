import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Projections and isotropic subspaces

For a signed permutation `J` of coordinates and a subspace `W` with `W ⟂ J W`, we record the
entries of the difference of the orthogonal projections onto `W` and `J W`.
-/

set_option linter.unusedSectionVars false

namespace HolroydTalbotDoublePartitions

open Finset InnerProductSpace

section Hodge

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Coordinate space with its Euclidean inner product. -/
abbrev Eu (κ : Type*) [Fintype κ] := EuclideanSpace ℝ κ

/-- The linear isometry permuting coordinates and changing signs. -/
noncomputable def sp (ε : κ → ℤˣ) (τ : Equiv.Perm κ) : Eu κ ≃ₗᵢ[ℝ] Eu κ where
  toFun v := WithLp.toLp 2 fun i => ((ε i : ℤ) : ℝ) * v (τ i)
  invFun v := WithLp.toLp 2 fun i => ((ε (τ.symm i) : ℤ) : ℝ) * v (τ.symm i)
  map_add' v w := by ext i; simp [mul_add]
  map_smul' c v := by ext i; simp; ring
  left_inv v := by
    ext i
    rcases Int.units_eq_one_or (ε (τ.symm i)) with h | h <;> simp [h]
  right_inv v := by
    ext i
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  norm_map' v := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    change ∑ i, ‖((ε i : ℤ) : ℝ) * v (τ i)‖ ^ 2 = _
    rw [← Equiv.sum_comp τ (fun i => ‖v i‖ ^ 2)]
    refine sum_congr rfl fun i _ => ?_
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]

@[simp] theorem sp_apply (ε : κ → ℤˣ) (τ : Equiv.Perm κ) (v : Eu κ) (i : κ) :
    sp ε τ v i = ((ε i : ℤ) : ℝ) * v (τ i) := rfl

theorem unit_mul_self_real (e : ℤˣ) : ((e : ℤ) : ℝ) * ((e : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or e with h | h <;> simp [h]

/-- Entries of the orthogonal projection onto a subspace. -/
noncomputable def entry (U : Submodule ℝ (Eu κ)) (i k : κ) : ℝ :=
  U.starProjection (EuclideanSpace.single k 1) i

theorem sp_symm_single (ε : κ → ℤˣ) (τ : Equiv.Perm κ) (k : κ) :
    (sp ε τ).symm (EuclideanSpace.single k 1) =
      ((ε k : ℤ) : ℝ) • EuclideanSpace.single (τ k) (1 : ℝ) := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext i
  rw [sp_apply]
  by_cases h : i = k
  · subst h; simp [unit_mul_self_real]
  · have : τ i ≠ τ k := fun h' => h (τ.injective h')
    simp [h]

theorem entry_map_sp (U : Submodule ℝ (Eu κ)) (ε : κ → ℤˣ) (τ : Equiv.Perm κ) (i k : κ) :
    entry (U.map ((sp ε τ).toLinearEquiv : Eu κ →ₗ[ℝ] Eu κ)) i k =
      ((ε i : ℤ) : ℝ) * ((ε k : ℤ) : ℝ) * entry U (τ i) (τ k) := by
  unfold entry
  rw [Submodule.starProjection_map_apply, sp_symm_single, sp_apply, map_smul]
  simp; ring

/-- The Hilbert–Schmidt pairing of two projections. -/
noncomputable def hs (U U' : Submodule ℝ (Eu κ)) : ℝ := ∑ i, ∑ k, entry U i k * entry U' i k

theorem hs_eq (U U' : Submodule ℝ (Eu κ)) :
    hs U U' = ∑ k, ⟪U.starProjection (EuclideanSpace.single k 1),
      U'.starProjection (EuclideanSpace.single k 1)⟫_ℝ := by
  unfold hs entry
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun i _ => by simp [mul_comm]

theorem hs_comm (U U' : Submodule ℝ (Eu κ)) : hs U U' = hs U' U := by
  unfold hs; simp only [mul_comm]

theorem hs_of_le {U U' : Submodule ℝ (Eu κ)} (h : U' ≤ U) :
    hs U U' = Module.finrank ℝ U' := by
  have hp : LinearMap.IsProj U' (U'.starProjection : Eu κ →ₗ[ℝ] Eu κ) :=
    ⟨fun x => U'.starProjection_apply_mem x, fun x hx => U'.starProjection_eq_self_iff.2 hx⟩
  rw [← hp.trace, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun κ ℝ), hs_eq]
  refine sum_congr rfl fun k _ => ?_
  rw [Submodule.inner_starProjection_left_eq_right,
    U.starProjection_eq_self_iff.2 (h (U'.starProjection_apply_mem _))]
  simp

theorem hs_of_ortho {U U' : Submodule ℝ (Eu κ)} (h : ∀ a ∈ U, ∀ b ∈ U', ⟪a, b⟫_ℝ = 0) :
    hs U U' = 0 := by
  rw [hs_eq]
  exact sum_eq_zero fun k _ => h _ (U.starProjection_apply_mem _) _ (U'.starProjection_apply_mem _)

/-- Entries of the difference of the projections onto `U` and its image under a signed
permutation. -/
noncomputable def zent (ε : κ → ℤˣ) (τ : Equiv.Perm κ) (U : Submodule ℝ (Eu κ))
    (q : κ × κ) : ℝ :=
  entry U q.1 q.2 - ((ε q.1 : ℤ) : ℝ) * ((ε q.2 : ℤ) : ℝ) * entry U (τ q.1) (τ q.2)

theorem sum_zent_mul {ε : κ → ℤˣ} {τ : Equiv.Perm κ} {U U' : Submodule ℝ (Eu κ)}
    (hle : U' ≤ U) (hiso : ∀ a ∈ U, ∀ b ∈ U, ⟪a, sp ε τ b⟫_ℝ = 0) :
    ∑ q, zent ε τ U q * zent ε τ U' q = 2 * Module.finrank ℝ U' := by
  set f := ((sp ε τ).toLinearEquiv : Eu κ →ₗ[ℝ] Eu κ) with hf
  have e1 : ∑ q, zent ε τ U q * zent ε τ U' q =
      hs U U' - hs U (U'.map f) - hs (U.map f) U' + hs (U.map f) (U'.map f) := by
    unfold hs zent
    rw [Fintype.sum_prod_type]
    simp only [← sum_sub_distrib, ← sum_add_distrib, hf, entry_map_sp]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    ring
  have h1 : hs U (U'.map f) = 0 := hs_of_ortho fun a ha b hb => by
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hb
    exact hiso a ha c (hle hc)
  have h2 : hs (U.map f) U' = 0 := hs_of_ortho fun a ha b hb => by
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 ha
    rw [real_inner_comm]
    exact hiso b (hle hb) c hc
  rw [e1, h1, h2, hs_of_le hle, hs_of_le (Submodule.map_mono hle),
    LinearEquiv.finrank_map_eq (sp ε τ).toLinearEquiv U']
  ring

theorem two_finrank_le {ε : κ → ℤˣ} {τ : Equiv.Perm κ} {U : Submodule ℝ (Eu κ)}
    (hiso : ∀ a ∈ U, ∀ b ∈ U, ⟪a, sp ε τ b⟫_ℝ = 0) :
    2 * Module.finrank ℝ U ≤ Fintype.card κ := by
  set f := ((sp ε τ).toLinearEquiv : Eu κ →ₗ[ℝ] Eu κ) with hf
  have hd : Disjoint U (U.map f) := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hx'
    exact inner_self_eq_zero.1 (hiso _ hx c hc)
  have := Submodule.finrank_add_finrank_le_of_disjoint hd
  rw [LinearEquiv.finrank_map_eq (sp ε τ).toLinearEquiv U, finrank_euclideanSpace] at this
  omega

end Hodge

end HolroydTalbotDoublePartitions
