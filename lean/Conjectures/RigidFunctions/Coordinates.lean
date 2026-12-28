import Conjectures.RigidFunctions.Vertical
import Conjectures.RigidFunctions.Sufficiency

/-!
# From the intrinsic normal form to coordinates
-/

open NormedSpace
open scoped RealInnerProductSpace

namespace RigidFunctions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The isometric embedding `(s, v) ↦ s u + ι v` for a unit vector `u` orthogonal to the range of
`ι`. -/
noncomputable def consIsometry {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u : E)
    (hu : ‖u‖ = 1) (ι : V →ₗᵢ[ℝ] E) (h : ∀ v, ⟪u, ι v⟫ = 0) : WithLp 2 (ℝ × V) →ₗᵢ[ℝ] E where
  toFun q := q.fst • u + ι q.snd
  map_add' q r := by
    change (q.fst + r.fst) • u + ι (q.snd + r.snd) = _
    rw [map_add]; module
  map_smul' s q := by
    change (s * q.fst) • u + ι (s • q.snd) = s • (q.fst • u + ι q.snd)
    rw [map_smul]; module
  norm_map' q := by
    change ‖q.fst • u + ι q.snd‖ = ‖q‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2, norm_add_sq_real,
      real_inner_smul_left, h, norm_smul, hu, ι.norm_map]
    ring

lemma consIsometry_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u : E)
    (hu : ‖u‖ = 1) (ι : V →ₗᵢ[ℝ] E) (h : ∀ v, ⟪u, ι v⟫ = 0) (q : WithLp 2 (ℝ × V)) :
    consIsometry u hu ι h q = q.fst • u + ι q.snd := rfl

/-- A surjective linear isometry followed by a translation. -/
noncomputable def affineEquiv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V →ₗᵢ[ℝ] E) (hA : Function.Surjective A) (x₀ : E) : V ≃ᵢ E :=
  (LinearIsometryEquiv.ofSurjective A hA).toIsometryEquiv.trans (IsometryEquiv.addLeft x₀)

lemma affineEquiv_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V →ₗᵢ[ℝ] E) (hA : Function.Surjective A) (x₀ : E) (v : V) :
    affineEquiv A hA x₀ v = x₀ + A v := rfl

variable [FiniteDimensional ℝ E]

/-- Orthonormal coordinates on a subspace. -/
lemma exists_frame (S : Submodule ℝ E) {m : ℕ} (hm : Module.finrank ℝ S = m) :
    ∃ ι : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] E, (∀ v, ι v ∈ S) ∧ ∀ x ∈ S, ∃ v, ι v = x := by
  let e := ((stdOrthonormalBasis ℝ S).reindex (finCongr hm)).repr.symm
  exact ⟨S.subtypeₗᵢ.comp e.toLinearIsometry, fun v => (e v).2,
    fun x hx => ⟨e.symm ⟨x, hx⟩, by
      change ((e (e.symm ⟨x, hx⟩) : S) : E) = x
      rw [e.apply_symm_apply]⟩⟩

/-- The matrix of a skew map on an invariant subspace, and its exponential. -/
lemma exists_skew_matrix {Ω : E →L[ℝ] E} (hΩ : ∀ x y, ⟪Ω x, y⟫ = -⟪x, Ω y⟫) {m : ℕ}
    (ι : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] E) (hι : ∀ v, ∃ w, ι w = Ω (ι v)) :
    ∃ B : Matrix (Fin m) (Fin m) ℝ, B.transpose = -B ∧ ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin m)),
      ι (WithLp.toLp 2 (Matrix.mulVec (exp (t • B)) v.ofLp)) = exp ((-t) • Ω) (ι v) := by
  let J : EuclideanSpace ℝ (Fin m) →L[ℝ] E := ι.toContinuousLinearMap
  let B' : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    -(J.adjoint.comp (Ω.comp J))
  have hB' : ∀ v, ι (B' v) = -Ω (ι v) := fun v => by
    obtain ⟨w, hw⟩ := hι v
    have h1 : J.adjoint (ι w) = w := ext_inner_right ℝ fun y => by
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact ι.inner_map_map w y
    change ι (-(J.adjoint (Ω (ι v)))) = _
    rw [map_neg, ← hw, h1]
  have hskew : ∀ x y, ⟪B' x, y⟫ = -⟪x, B' y⟫ := fun x y => by
    rw [← ι.inner_map_map, ← ι.inner_map_map x, hB', hB', inner_neg_left, inner_neg_right, hΩ]
  let B : Matrix (Fin m) (Fin m) ℝ := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm B'
  have hB : Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) B = B' :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).apply_symm_apply B'
  refine ⟨B, ?_, fun t v => ?_⟩
  · refine EquivLike.injective (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)) ?_
    have h1 : B.transpose = star B := by
      rw [Matrix.star_eq_conjTranspose]; ext; simp
    rw [h1, map_star, map_neg, hB, ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪x, B' y⟫ = ⟪-(B' x), y⟫
    rw [inner_neg_left, hskew, neg_neg]
  · rw [← exp_toEuclideanCLM, hB, neg_smul, ← smul_neg]
    exact (exp_intertwine (-Ω) B' J (fun v => (hB' v).symm) t v).symm

namespace NormalForm

variable {f : E → ℝ} {x₀ u b : E} {κ k : ℝ} {Ω : E →L[ℝ] E}

lemma inner_exp (h : NormalForm f x₀ u b κ k Ω) {a : E} (ha : Ω a = 0) (t : ℝ) (x : E) :
    ⟪a, exp (t • Ω) x⟫ = ⟪a, x⟫ := by
  have h1 := exp_intertwine (0 : ℝ →L[ℝ] ℝ) Ω (innerSL ℝ a) (fun v => by
    change (0 : ℝ) = ⟪a, Ω v⟫
    have := h.skew a v
    rw [ha, inner_zero_left] at this
    linarith) t x
  simpa using h1.symm

/-- The functional equation solved for the value of `f`. -/
lemma value (h : NormalForm f x₀ u b κ k Ω) (s : ℝ) (x : E) :
    f (x₀ + (s • u + x)) =
      κ + ⟪b, x⟫ + Real.exp (k * s) * (f (x₀ + exp ((-s) • Ω) x) - κ - ⟪b, x⟫) := by
  have h1 := h.flow s (exp ((-s) • Ω) x)
  have h2 : exp (s • Ω) (exp ((-s) • Ω) x) = x := DFunLike.congr_fun (exp_smul_mul_neg Ω s) x
  rw [h2, h.inner_exp h.map_b] at h1
  rw [← add_assoc, h1]

/-- Form 1: the normal form with `b = 0`. -/
theorem to_form_one (h : NormalForm f x₀ u 0 κ k Ω) (hf : Continuous f) {n : ℕ}
    (hn : Module.finrank ℝ E = n) :
    ∃ (U : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) ≃ᵢ E)
      (B : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) (G : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
      B.transpose = -B ∧ Continuous G ∧ ∀ (s : ℝ) (v : EuclideanSpace ℝ (Fin (n - 1))),
        f (U (WithLp.toLp 2 (s, v))) =
          κ + Real.exp (k * s) * G (WithLp.toLp 2 (Matrix.mulVec (exp (s • B)) v.ofLp)) := by
  let S : Submodule ℝ E := (ℝ ∙ u)ᗮ
  have hu0 : u ≠ 0 := fun h0 => by have := h.norm_u; rw [h0, norm_zero] at this; norm_num at this
  have hS : ∀ x, x ∈ S ↔ ⟪u, x⟫ = 0 := fun x => Submodule.mem_orthogonal_singleton_iff_inner_right
  have hdim : Module.finrank ℝ S = n - 1 := by
    have h1 := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu0, hn] at h1
    change Module.finrank ℝ (ℝ ∙ u)ᗮ = n - 1
    omega
  obtain ⟨ι, hι1, hι2⟩ := exists_frame S hdim
  obtain ⟨B, hB, hexp⟩ := exists_skew_matrix h.skew ι (fun v => hι2 _ ((hS _).2 (by
    have := h.skew u (ι v)
    rw [h.map_u, inner_zero_left] at this
    linarith)))
  let A := consIsometry u h.norm_u ι (fun v => (hS _).1 (hι1 v))
  have hA : Function.Surjective A := fun x => by
    obtain ⟨v, hv⟩ := hι2 (x - ⟪u, x⟫ • u) ((hS _).2 (by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h.norm_u]; ring))
    refine ⟨WithLp.toLp 2 (⟪u, x⟫, v), ?_⟩
    change ⟪u, x⟫ • u + ι v = x
    rw [hv, add_sub_cancel]
  refine ⟨affineEquiv A hA x₀, B, fun v => f (x₀ + ι v) - κ, hB,
    (hf.comp (by fun_prop)).sub continuous_const, fun s v => ?_⟩
  change f (x₀ + (s • u + ι v)) = κ + Real.exp (k * s) * (f (x₀ + ι _) - κ)
  rw [h.value, hexp, inner_zero_left, add_zero, sub_zero]

/-- Form 2: the normal form with `b ≠ 0`. -/
theorem to_form_two (h : NormalForm f x₀ u b κ k Ω) (hb : b ≠ 0) (hf : Continuous f) {n : ℕ}
    (hn : Module.finrank ℝ E = n) :
    2 ≤ n ∧ ∃ (U : WithLp 2 (ℝ × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 2)))) ≃ᵢ E)
      (B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (G : EuclideanSpace ℝ (Fin (n - 2)) → ℝ),
      B.transpose = -B ∧ Continuous G ∧ ∀ (y s : ℝ) (v : EuclideanSpace ℝ (Fin (n - 2))),
        f (U (WithLp.toLp 2 (y, WithLp.toLp 2 (s, v)))) = κ + ‖b‖ * y +
          Real.exp (k * s) * G (WithLp.toLp 2 (Matrix.mulVec (exp (s • B)) v.ofLp)) := by
  set w := ‖b‖⁻¹ • b with hw
  have hbn : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb
  have hwn : ‖w‖ = 1 := norm_smul_inv_norm hb
  have hwu : ⟪w, u⟫ = 0 := by rw [hw, real_inner_smul_left, h.inner_b_u, mul_zero]
  have hΩw : Ω w = 0 := by rw [hw, map_smul, h.map_b, smul_zero]
  have hbw : b = ‖b‖ • w := by rw [hw, smul_smul, mul_inv_cancel₀ hbn, one_smul]
  have horth : Orthonormal ℝ ![w, u] := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i
      · exact hwn
      · exact h.norm_u
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hwu
      · exact (real_inner_comm _ _).trans hwu
      · exact absurd rfl hij
  let T : Submodule ℝ E := Submodule.span ℝ (Set.range ![w, u])
  let S : Submodule ℝ E := Tᗮ
  have hS : ∀ x, x ∈ S ↔ ⟪w, x⟫ = 0 ∧ ⟪u, x⟫ = 0 := fun x => by
    constructor
    · intro hx
      exact ⟨(Submodule.mem_orthogonal _ _).1 hx w (Submodule.subset_span ⟨0, rfl⟩),
        (Submodule.mem_orthogonal _ _).1 hx u (Submodule.subset_span ⟨1, rfl⟩)⟩
    · rintro ⟨h1, h2⟩
      rw [Submodule.mem_orthogonal]
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        fin_cases i
        · exact h1
        · exact h2
      | zero => exact inner_zero_left _
      | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
      | smul a y _ hy => rw [real_inner_smul_left, hy, mul_zero]
  have hT : Module.finrank ℝ T = 2 := by
    rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin]
  have hsum := T.finrank_add_finrank_orthogonal
  rw [hT, hn] at hsum
  have hdim : Module.finrank ℝ S = n - 2 := by
    change Module.finrank ℝ Tᗮ = n - 2
    omega
  refine ⟨by omega, ?_⟩
  obtain ⟨ι, hι1, hι2⟩ := exists_frame S hdim
  have hz : ∀ {a : E}, Ω a = 0 → ∀ x, ⟪a, Ω x⟫ = 0 := fun {a} ha x => by
    have := h.skew a x
    rw [ha, inner_zero_left] at this
    linarith
  obtain ⟨B, hB, hexp⟩ := exists_skew_matrix h.skew ι
    (fun v => hι2 _ ((hS _).2 ⟨hz hΩw _, hz h.map_u _⟩))
  let A₁ := consIsometry u h.norm_u ι (fun v => ((hS _).1 (hι1 v)).2)
  let A := consIsometry w hwn A₁ (fun q => by
    change ⟪w, q.fst • u + ι q.snd⟫ = 0
    rw [inner_add_right, real_inner_smul_right, hwu, ((hS _).1 (hι1 _)).1, mul_zero, add_zero])
  have hA : Function.Surjective A := fun x => by
    obtain ⟨v, hv⟩ := hι2 (x - ⟪w, x⟫ • w - ⟪u, x⟫ • u) ((hS _).2 ⟨by
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right w w, real_inner_smul_right w u,
        real_inner_self_eq_norm_sq, hwn, hwu]; ring, by
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right u w, real_inner_smul_right u u,
        real_inner_self_eq_norm_sq, h.norm_u, real_inner_comm w u, hwu]; ring⟩)
    refine ⟨WithLp.toLp 2 (⟪w, x⟫, WithLp.toLp 2 (⟪u, x⟫, v)), ?_⟩
    change ⟪w, x⟫ • w + (⟪u, x⟫ • u + ι v) = x
    rw [hv]; abel
  refine ⟨affineEquiv A hA x₀, B, fun v => f (x₀ + ι v) - κ, hB,
    (hf.comp (by fun_prop)).sub continuous_const, fun y s v => ?_⟩
  change f (x₀ + (y • w + (s • u + ι v))) = κ + ‖b‖ * y + Real.exp (k * s) * (f (x₀ + ι _) - κ)
  have h1 : x₀ + (y • w + (s • u + ι v)) = x₀ + (s • u + ι v) + (y * ‖b‖⁻¹) • b := by
    rw [hw, smul_smul]; abel
  have h2 : ⟪b, ι v⟫ = 0 := by
    rw [hbw, real_inner_smul_left, ((hS _).1 (hι1 v)).1, mul_zero]
  rw [h1, h.along_b, h.value, hexp, h2]
  field_simp
  ring

end NormalForm

end RigidFunctions
