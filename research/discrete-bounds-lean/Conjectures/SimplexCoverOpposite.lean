import Conjectures.SimplexCoverReflect
import Conjectures.SimplexCoverAxis

/-!
# The opposite signs case and the eight sets

The midpoint reflection attains equality for the two full generators.
The same reflection works for the partial corners by their projection bounds.
-/
open Finset
open scoped RealInnerProductSpace
namespace SimplexSphereCover
noncomputable section

variable {i : Fin 4} {s r : Fin 4 → Bool}

lemma OppositeExcept.expansion (h : OppositeExcept i s r) (x y : Euc 4) :
    ⟪x,y⟫ + cubeC * ⟪x, reflectAxis (axis s r) y⟫ =
    (1-cubeC)*⟪x,y⟫ + (2*cubeC/(67/64)) * (⟪axis s r,x⟫ * ⟪axis s r,y⟫) := by
  rw [reflectAxis, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right, inner_smul_right,
    h.norm_sq, real_inner_comm x (axis s r)]
  ring

lemma OppositeExcept.mixed (h : OppositeExcept i s r) {M : Finset (Fin 4)}
    (hi : i ∈ M) (hp : M ≠ univ) :
    0 ≤ (1-cubeC)*⟪cubeCorner s, partialCorner r M⟫ +
      (2*cubeC/(67/64)) * (⟪axis s r,cubeCorner s⟫ * ⟪axis s r,partialCorner r M⟫) := by
  rw [h.proj_full, axis_swap s r, cubeC]
  linarith only [corner_partial_lower h.1 hi hp, h.symm.proj_partial hi hp]

theorem cube_bilinear_case2 (h : OppositeExcept i s r)
    (g₁ g₂ : {M : Finset (Fin 4) // i ∈ M}) :
    0 ≤ ⟪coneGen i s g₁, coneGen i r g₂⟫ +
      cubeC * ⟪coneGen i s g₁, reflectAxis (axis s r) (coneGen i r g₂)⟫ := by
  obtain ⟨M, hM⟩ := g₁
  obtain ⟨N, hN⟩ := g₂
  rw [h.expansion]
  simp only [coneGen]
  split_ifs with hm hn hn
  · rw [h.cross, h.proj_full, axis_swap s r, h.symm.proj_full, cubeC]
    norm_num
  · exact h.mixed hN hn
  · rw [real_inner_comm (cubeCorner r) (partialCorner s M), mul_comm (⟪axis s r, partialCorner s M⟫), axis_swap s r]
    exact h.symm.mixed hM hm
  · have bx := h.proj_partial hM hm
    have by' := h.symm.proj_partial hN hn
    rw [axis_swap r s] at by'
    have prod := mul_le_mul bx by' (by norm_num) ((by norm_num : (0:ℝ) ≤ 3/4).trans bx)
    unfold cubeC
    linarith only [prod, two_partial_lower h.1 hM hN hm]

theorem orthantCone_angle (h : s i = r i) {x y : Euc 4}
    (hx : x ∈ orthantCone i s) (hy : y ∈ orthantCone i r) :
    -cubeC * ‖x‖ * ‖y‖ ≤ ⟪x,y⟫ := by
  by_cases agree : ∃ j : Fin 4, j ≠ i ∧ s j = r j
  · exact inner_ge_neg_cubeC_of_isometry (reflectCase1_norm i)
      (cube_bilinear_case1 i s r h agree) hx hy
  · have ho : OppositeExcept i s r := ⟨h, fun j hj he ↦ agree ⟨j,hj,he⟩⟩
    exact inner_ge_neg_cubeC_of_isometry (reflectAxis_norm ho.nonzero)
      (cube_bilinear_case2 ho) hx hy

theorem cubeSphereSet_inner (i : Fin 4) (σ : Bool) {x y : Euc 4}
    (hx : x ∈ cubeSphereSet i σ) (hy : y ∈ cubeSphereSet i σ) :
    -(63/130) ≤ ⟪x,y⟫ := by
  obtain ⟨hx1, s, hs, ux⟩ := hx
  obtain ⟨hy1, r, hr, uy⟩ := hy
  simpa only [cubeC, hx1, hy1, mul_one] using orthantCone_angle (hs.trans hr.symm) ux uy

theorem cubeSphereSet_separation (i : Fin 4) (σ : Bool) {x y : Euc 4}
    (hx : x ∈ cubeSphereSet i σ) (hy : y ∈ cubeSphereSet i σ) :
    4 * (67 / 260 : ℝ) ≤ ‖x + y‖^2 := by
  rw [norm_add_sq_real, hx.1, hy.1]
  linarith only [cubeSphereSet_inner i σ hx hy]

theorem cubeSphereSet_diameter (i : Fin 4) (σ : Bool) {x y : Euc 4}
    (hx : x ∈ cubeSphereSet i σ) (hy : y ∈ cubeSphereSet i σ) :
    dist x y ≤ 2 * Real.sqrt (1-67/260) := by
  rw [dist_eq_norm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_sq_real, hx.1, hy.1, mul_pow, Real.sq_sqrt (by norm_num)]
  linarith only [cubeSphereSet_inner i σ hx hy]

end
end SimplexSphereCover
