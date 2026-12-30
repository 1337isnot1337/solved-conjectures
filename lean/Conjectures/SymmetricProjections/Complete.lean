import Conjectures.SymmetricProjections.Scalar
import Mathlib.Analysis.Convex.Body

/-!
# Complete groups and complete symmetries

The definitions of the paper. A group `G` of isometries of a Euclidean space `P` is `Complete` if
all ellipsoids centred at the origin that are invariant under `G` are balls. A set has a
`CompleteSymmetry` if a complete group preserves it up to translations. The lemma `complete_iff`
shows that a group is complete if and only if it acts irreducibly.
-/

open Set
open scoped RealInnerProductSpace

namespace SymmetricProjections

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- A centred ellipsoid is the image of the closed unit ball under an invertible linear map. -/
def IsEllipsoid (S : Set P) : Prop := ∃ T : P ≃L[ℝ] P, S = T '' Metric.closedBall 0 1

/-- A group of linear isometries is complete if every invariant centred ellipsoid is a ball. -/
def Complete (G : Subgroup (P ≃ₗᵢ[ℝ] P)) : Prop :=
  ∀ S : Set P, IsEllipsoid S → (∀ φ ∈ G, φ '' S = S) → ∃ ρ : ℝ, 0 < ρ ∧ S = Metric.closedBall 0 ρ

/-- A set `L` has a complete symmetry if there is a complete group `G` such that for every `φ` in
`G` some translate of `φ L` is `L`. -/
def CompleteSymmetry (L : Set P) : Prop :=
  ∃ G : Subgroup (P ≃ₗᵢ[ℝ] P), Complete G ∧ ∀ φ ∈ G, ∃ a : P, (fun x => φ x + a) '' L = L

/-- A set `L` is completely symmetric if a complete group preserves it. -/
def CompletelySymmetric (L : Set P) : Prop :=
  ∃ G : Subgroup (P ≃ₗᵢ[ℝ] P), Complete G ∧ ∀ φ ∈ G, φ '' L = L

/-- A translate of a completely symmetric set has a complete symmetry. -/
lemma CompletelySymmetric.completeSymmetry {L : Set P} {s : P}
    (h : CompletelySymmetric ((fun x => x + s) '' L)) : CompleteSymmetry L := by
  obtain ⟨G, hG, hL⟩ := h
  refine ⟨G, hG, fun φ hφ => ⟨φ s - s, ?_⟩⟩
  have h1 := congrArg (fun S => (fun x => x - s) '' S) (hL φ hφ)
  simp only [image_image, add_sub_cancel_right, image_id', map_add] at h1
  convert h1 using 3
  abel

/-- The orthogonal projection of a set to a subspace. -/
noncomputable def proj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (W : Submodule ℝ E) (K : Set E) : Set W :=
  W.orthogonalProjectionOnto '' K

/-- A group of linear isometries is irreducible if it has no invariant subspace other than the zero
space and the whole space. -/
def Irreducible (G : Subgroup (P ≃ₗᵢ[ℝ] P)) : Prop :=
  ∀ W : Submodule ℝ P, (∀ φ ∈ G, ∀ x ∈ W, φ x ∈ W) → W = ⊥ ∨ W = ⊤

variable [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ P] in
lemma mem_ellipsoid (T : P ≃L[ℝ] P) (x : P) :
    x ∈ T '' Metric.closedBall 0 1 ↔ ‖T.symm x‖ ≤ 1 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [T.symm_apply_apply]; simpa using hy
  · intro h
    exact ⟨T.symm x, by simpa using h, T.apply_symm_apply x⟩

/-- A complete group is irreducible. -/
lemma Complete.irreducible {G : Subgroup (P ≃ₗᵢ[ℝ] P)} (hG : Complete G) : Irreducible G := by
  intro W hW
  by_contra! hcon
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcon.1
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h => hcon.2 (Submodule.orthogonal_eq_bot_iff.1 h))
  set p := W.starProjection
  have hpp : ∀ x, p (p x) = p x := fun x =>
    Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem W x)
  have hpφ : ∀ φ ∈ G, ∀ x, p (φ x) = φ (p x) := by
    intro φ hφ x
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hW φ hφ _ (Submodule.starProjection_apply_mem W x)) fun y hy => ?_
    have h1 : y = φ (φ.symm y) := (φ.apply_symm_apply y).symm
    rw [← map_sub, h1, φ.inner_map_map]
    exact Submodule.starProjection_inner_eq_zero x _ (hW _ (G.inv_mem hφ) y hy)
  -- the linear map that is the identity on `W` and multiplies its orthogonal complement by 2
  let T : P ≃L[ℝ] P := ContinuousLinearEquiv.equivOfInverse
    ((2 : ℝ) • ContinuousLinearMap.id ℝ P - p) ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ P + p))
    (fun x => by
      simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.id_apply, map_sub, map_smul,
        hpp]; module)
    (fun x => by
      simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
        hpp]; module)
  have hT : ∀ x, T x = (2 : ℝ) • x - p x := fun _ => rfl
  obtain ⟨ρ, hρ, hS⟩ := hG _ ⟨T, rfl⟩ fun φ hφ => by
    have h1 : ∀ x, φ (T x) = T (φ x) := fun x => by rw [hT, hT, map_sub, map_smul, hpφ φ hφ]
    rw [image_image]
    simp_rw [h1]
    rw [← image_image (g := T) (f := φ), φ.image_closedBall, map_zero]
  have mem : ∀ x, x ∈ T '' Metric.closedBall 0 1 ↔ ‖x‖ ≤ ρ := fun x => by rw [hS]; simp
  have hTv : T.symm v = v := by
    rw [T.symm_apply_eq, hT, Submodule.starProjection_eq_self_iff.2 hv]; module
  have hTw : T.symm w = (1 / 2 : ℝ) • w := by
    rw [T.symm_apply_eq, hT, map_smul, (Submodule.starProjection_apply_eq_zero_iff W).2 hw]
    module
  have h1 : ∀ c : ℝ, 0 < c → (c * ‖v‖ ≤ 1 ↔ c * ‖v‖ ≤ ρ) := fun c hc => by
    have := mem (c • v)
    rwa [mem_ellipsoid, map_smul, hTv, norm_smul, Real.norm_of_nonneg hc.le] at this
  have h2 : ∀ c : ℝ, 0 < c → (c * (1 / 2 * ‖w‖) ≤ 1 ↔ c * ‖w‖ ≤ ρ) := fun c hc => by
    have := mem (c • w)
    rwa [mem_ellipsoid, map_smul, hTw, norm_smul, norm_smul, norm_smul,
      Real.norm_of_nonneg hc.le, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at this
  have hv' := norm_pos_iff.2 hv0
  have hw' := norm_pos_iff.2 hw0
  have h3 := (h2 (2 / ‖w‖) (by positivity)).1 (by field_simp; rfl)
  have h4 := (h1 (2 / ‖v‖) (by positivity)).2 (by
    have e1 : 2 / ‖w‖ * ‖w‖ = 2 := by field_simp
    have e2 : 2 / ‖v‖ * ‖v‖ = 2 := by field_simp
    rw [e2]; rwa [e1] at h3)
  have e2 : 2 / ‖v‖ * ‖v‖ = 2 := by field_simp
  rw [e2] at h4
  norm_num at h4

/-- An irreducible group is complete. -/
lemma Irreducible.complete [Nontrivial P] {G : Subgroup (P ≃ₗᵢ[ℝ] P)} (hG : Irreducible G) :
    Complete G := by
  rintro _ ⟨T, rfl⟩ hinv
  have hle : ∀ φ ∈ G, ∀ x, ‖T.symm (φ x)‖ ≤ ‖T.symm x‖ := by
    intro φ hφ x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have h0 : 0 < ‖T.symm x‖ := norm_pos_iff.2 fun h => hx (by simpa using h)
    have h1 : φ (‖T.symm x‖⁻¹ • x) ∈ T '' Metric.closedBall 0 1 := by
      rw [← hinv φ hφ]
      refine mem_image_of_mem _ ((mem_ellipsoid T _).2 ?_)
      rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
    rw [mem_ellipsoid, map_smul, map_smul, norm_smul, norm_inv, norm_norm,
      inv_mul_le_iff₀ h0, mul_one] at h1
    exact h1
  have heq : ∀ φ ∈ G, ∀ x, ‖T.symm (φ x)‖ = ‖T.symm x‖ := by
    intro φ hφ x
    refine le_antisymm (hle φ hφ x) ?_
    have := hle φ⁻¹ (G.inv_mem hφ) (φ x)
    rwa [show φ⁻¹ (φ x) = x from φ.symm_apply_apply x] at this
  -- the operator of the quadratic form
  let S : P →L[ℝ] P := T.symm
  let A : P →ₗ[ℝ] P := (S.adjoint ∘L S).toLinearMap
  have hA : ∀ x y, ⟪A x, y⟫ = ⟪T.symm x, T.symm y⟫ := fun x y =>
    ContinuousLinearMap.adjoint_inner_left S y (S x)
  have hinner : ∀ φ ∈ G, ∀ x y, ⟪T.symm (φ x), T.symm (φ y)⟫ = ⟪T.symm x, T.symm y⟫ := by
    intro φ hφ x y
    have h1 := heq φ hφ (x + y)
    have h2 := norm_add_sq_real (T.symm (φ x)) (T.symm (φ y))
    have h3 := norm_add_sq_real (T.symm x) (T.symm y)
    rw [← map_add, ← map_add, h1, heq φ hφ, heq φ hφ, map_add, h3] at h2
    linarith
  obtain ⟨l, hl⟩ := scalar_of_irreducible (A := A) (T := {f | ∃ φ ∈ G, f = φ})
    (fun x y => by rw [hA, real_inner_comm (A y), hA, real_inner_comm]) (by
      rintro _ ⟨φ, hφ, rfl⟩ x
      refine ext_inner_right ℝ fun y => ?_
      rw [← φ.apply_symm_apply y, φ.inner_map_map, hA, hA, hinner φ hφ])
    (by rintro _ ⟨φ, hφ, rfl⟩ c x; exact map_smul φ c x)
    fun W hW => hG W fun φ hφ x hx => hW _ ⟨φ, hφ, rfl⟩ x hx
  have hq : ∀ x, ‖T.symm x‖ ^ 2 = l * ‖x‖ ^ 2 := fun x => by
    rw [← real_inner_self_eq_norm_sq, ← hA, hl, inner_smul_left, real_inner_self_eq_norm_sq]
    simp
  obtain ⟨e, he⟩ := exists_norm_eq P zero_le_one
  have hl0 : 0 < l := by
    have h1 := hq e
    rw [he, one_pow, mul_one] at h1
    rw [← h1]
    have : T.symm e ≠ 0 := fun h => by
      have : e = 0 := by simpa using h
      rw [this, norm_zero] at he; norm_num at he
    positivity
  refine ⟨(Real.sqrt l)⁻¹, by positivity, ?_⟩
  ext x
  have hs := Real.sqrt_pos.2 hl0
  rw [mem_ellipsoid, mem_closedBall_zero_iff, ← one_div, le_div_iff₀ hs,
    ← sq_le_sq₀ (norm_nonneg _) zero_le_one, hq, one_pow,
    ← sq_le_sq₀ (by positivity : 0 ≤ ‖x‖ * Real.sqrt l) zero_le_one, mul_pow, Real.sq_sqrt hl0.le,
    one_pow, mul_comm]

/-- A group is complete if and only if it is irreducible. -/
theorem complete_iff [Nontrivial P] (G : Subgroup (P ≃ₗᵢ[ℝ] P)) : Complete G ↔ Irreducible G :=
  ⟨Complete.irreducible, Irreducible.complete⟩

end SymmetricProjections
