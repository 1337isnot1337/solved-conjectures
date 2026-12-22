import Conjectures.SimplexCoverSigns

/-!
# Two sign vectors with a second common coordinate

Reflection in the distinguished coordinate gives the required inequality.
A second agreement is needed only for a pair of full corners.
-/
open Finset
open scoped RealInnerProductSpace
namespace SimplexSphereCover
noncomputable section
variable {i : Fin 4} {s r : Fin 4 → Bool}

lemma coordinate_reflection (i : Fin 4) (x y : Euc 4) :
    ⟪x,y⟫ + cubeC * ⟪x, reflectCase1 i y⟫ =
    2*cubeC*(x i*y i) + (1-cubeC)*⟪x,y⟫ := by
  have pointwise (j : Fin 4) : x j * (reflectCase1 i y) j =
      (if j = i then 2*(x i*y i) else 0) - x j*y j := by
    change x j * (if j = i then y j else -y j) = _
    split
    · subst j; ring
    · ring
  have formula (z : Euc 4) : ⟪x,z⟫ = ∑ j, x j*z j := by
    rw [inner_fin4, Fin.sum_univ_four]
  rw [formula, formula]
  simp_rw [pointwise]
  rw [sum_sub_distrib]
  simp
  ring

lemma corner_shared_lower (hi : s i = r i) :
    49/64 ≤ cubeCorner s i * cubeCorner r i := by
  rw [signed_product hi]
  have h1 := (corner_coord s i).1
  have h2 := (corner_coord r i).1
  linarith only [mul_le_mul h1 h2 (by norm_num) ((by norm_num : (0:ℝ) ≤ 7/8).trans h1)]

lemma full_coordinate_reflection (hi : s i = r i)
    (agree : ∃ j, j ≠ i ∧ s j = r j) :
    0 ≤ 2*cubeC*(cubeCorner s i * cubeCorner r i) +
      (1-cubeC)*⟪cubeCorner s,cubeCorner r⟫ := by
  obtain ⟨j,hj,e⟩ := agree
  have bound := inner_four_lower (cubeCorner s) (cubeCorner r) hj (-(9/8*(9/8)))
    (fun z _ _ ↦ mul_lower_abs (corner_abs _ _) (corner_abs _ _))
  unfold cubeC
  linarith only [bound, corner_shared_lower hi, corner_shared_lower e]

lemma partial_coordinate_reflection (hi : s i = r i) {M : Finset (Fin 4)}
    (hM : i ∈ M) (hp : M ≠ univ) :
    0 ≤ 2*cubeC*(cubeCorner s i * partialCorner r M i) +
      (1-cubeC)*⟪cubeCorner s,partialCorner r M⟫ := by
  rw [signed_product hi, partial_anchor r hM, mul_one]
  unfold cubeC
  linarith only [corner_partial_lower hi hM hp, (corner_coord s i).1]

theorem cube_bilinear_case1 (i : Fin 4) (s r : Fin 4 → Bool)
    (hi : s i = r i) (agree : ∃ j, j ≠ i ∧ s j = r j)
    (g₁ g₂ : {M : Finset (Fin 4) // i ∈ M}) :
    0 ≤ ⟪coneGen i s g₁, coneGen i r g₂⟫ + cubeC * ⟪coneGen i s g₁, reflectCase1 i (coneGen i r g₂)⟫ := by
  obtain ⟨M, hM⟩ := g₁
  obtain ⟨N, hN⟩ := g₂
  rw [coordinate_reflection]
  simp only [coneGen]
  split_ifs with hm hn hn
  · exact full_coordinate_reflection hi agree
  · exact partial_coordinate_reflection hi hN hn
  · rw [mul_comm (partialCorner s M i), real_inner_comm]
    exact partial_coordinate_reflection hi.symm hM hm
  · rw [signed_product hi, partial_anchor s hM, partial_anchor r hN]
    unfold cubeC
    linarith only [two_partial_lower hi hM hN hm]

end
end SimplexSphereCover
