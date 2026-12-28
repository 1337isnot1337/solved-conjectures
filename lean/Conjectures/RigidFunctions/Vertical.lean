import Conjectures.RigidFunctions.Flow
import Conjectures.RigidFunctions.Reduction

/-!
# Vertically rigid functions: the one-parameter normal form
-/

open Filter Topology NormedSpace
open scoped RealInnerProductSpace

namespace RigidFunctions

/-- `exists_oneParameter` for continuous linear maps. -/
lemma exists_oneParameter_clm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [Nontrivial W]
    [FiniteDimensional ℝ W] (Q : Submonoid (W →L[ℝ] W)) (hQ : IsClosed (Q : Set (W →L[ℝ] W)))
    (χ : (W →L[ℝ] W) → ℝ) (hχ : Continuous χ) (hmul : ∀ a ∈ Q, ∀ b ∈ Q, χ (a * b) = χ a * χ b)
    (hone : χ 1 = 1) (hunc : ¬ (χ '' {a | IsUnitIn Q a}).Countable) :
    ∃ X : W →L[ℝ] W, (∀ t : ℝ, exp (t • X) ∈ Q) ∧ ∃ t : ℝ, χ (exp (t • X)) ≠ 1 :=
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  exists_oneParameter Q hQ χ hχ hmul hone hunc

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

omit [FiniteDimensional ℝ Z] in
lemma skew_of_inner_self {Ω : Z →L[ℝ] Z} (h : ∀ x, ⟪Ω x, x⟫ = 0) (x y : Z) :
    ⟪Ω x, y⟫ = -⟪x, Ω y⟫ := by
  have h1 := h (x + y)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, h, h, zero_add, add_zero] at h1
  rw [real_inner_comm (Ω y) x]
  linarith

/-- For a skew map `Ω`, every vector is `q - Ω x₀` with `Ω q = 0`. -/
lemma exists_kernel_decomposition {Ω : Z →L[ℝ] Z} (h : ∀ x y, ⟪Ω x, y⟫ = -⟪x, Ω y⟫) (p : Z) :
    ∃ x₀ q, Ω x₀ + p = q ∧ Ω q = 0 := by
  let R := LinearMap.range (Ω : Z →ₗ[ℝ] Z)
  obtain ⟨x₁, hx₁⟩ : R.starProjection p ∈ R := R.starProjection_apply_mem p
  refine ⟨-x₁, p - R.starProjection p, ?_, ?_⟩
  · rw [map_neg, ← hx₁]; change -Ω x₁ + p = p - Ω x₁; abel
  · have h1 := R.sub_starProjection_mem_orthogonal p
    set q := p - R.starProjection p
    have h2 := (Submodule.mem_orthogonal _ _).1 h1 (Ω (Ω q)) ⟨Ω q, rfl⟩
    rw [h, neg_eq_zero] at h2
    exact inner_self_eq_zero.1 h2

/-- **Section 5**, for the restriction `g` to `Yᗮ`. A continuous non-constant function whose graph
is preserved by isometries of `Z` combined with uncountably many vertical factors has the
one-parameter normal form. -/
theorem vertical_normal_form {g : Z → ℝ} (hg : Continuous g) (hnc : ¬ ∃ κ, ∀ x, g x = κ)
    {C : Set ℝ} (hC : ¬ C.Countable) (hCpos : ∀ a ∈ C, 0 < a)
    (h : ∀ a ∈ C, ∃ (ρ : Z ≃ₗᵢ[ℝ] Z) (p : Z) (τ : ℝ), ∀ x, g (ρ x + p) = a * g x + τ) :
    ∃ (x₀ u : Z) (κ k : ℝ) (Ω : Z →L[ℝ] Z), ‖u‖ = 1 ∧ k ≠ 0 ∧ (∀ x y, ⟪Ω x, y⟫ = -⟪x, Ω y⟫) ∧
      Ω u = 0 ∧
      ∀ (t : ℝ) x, g (x₀ + t • u + exp (t • Ω) x) = κ + Real.exp (k * t) * (g (x₀ + x) - κ) := by
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : Z, z₁ ≠ 0 := by
    by_contra! h0
    exact hnc ⟨g 0, fun x => by rw [h0 x]⟩
  set z₀ := ‖z₁‖⁻¹ • z₁
  have hz : ‖z₀‖ = 1 := norm_smul_inv_norm hz₁
  let χ : ((Z × ℝ × ℝ) →L[ℝ] (Z × ℝ × ℝ)) → ℝ := fun T => (T (0, 0, 1)).2.2
  have hvert : ∀ T ∈ graphMonoid g z₀ hz True, T (0, 0, 1) = χ T • ((0, 0, 1) : Z × ℝ × ℝ) := by
    rintro T ⟨t1, t2, -⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [t2]
    · simp [t1]
    · simp [χ]
  obtain ⟨X, hX, t₁, ht₁⟩ := exists_oneParameter_clm (graphMonoid g z₀ hz True)
    (isClosed_graphMonoid hg z₀ hz True) χ
    ((ContinuousLinearMap.apply ℝ _ ((0, 0, 1) : Z × ℝ × ℝ)).continuous.snd.snd)
    (fun S hS T hT => by
      change (S (T (0, 0, 1))).2.2 = _
      rw [hvert T hT, map_smul]
      simp only [Prod.smul_snd, smul_eq_mul]
      exact mul_comm _ _) rfl
    (fun hcount => hC (hcount.mono fun a ha => by
      obtain ⟨ρ, p, τ, hρ⟩ := h a ha
      refine ⟨_, isUnitIn_lift hz (iso := True) ρ one_pos (hCpos a ha).ne' (fun _ => rfl) p τ
        (by simpa using hρ), ?_⟩
      simp [χ]))
  obtain ⟨Ω, p, α, τ, hΩ, hΩ0, hXf⟩ := generator_shape hX
  have hskew : ∀ x y, ⟪Ω x, y⟫ = -⟪x, Ω y⟫ :=
    skew_of_inner_self fun x => by rw [hΩ, hΩ0 trivial, zero_mul]
  have hα : α ≠ 0 := by
    rintro rfl
    apply ht₁
    have h1 := exp_smul_apply_eq X (fun _ => ((0, 0, 1) : Z × ℝ × ℝ)) (fun s => by
      have h2 : X ((0, 0, 1) : Z × ℝ × ℝ) = 0 := by rw [hXf]; simp
      rw [h2]; exact hasDerivAt_const _ _) t₁
    change (exp (t₁ • X) ((0, 0, 1) : Z × ℝ × ℝ)).2.2 = 1
    rw [h1]
  obtain ⟨x₀, q, hq, hΩq⟩ := exists_kernel_decomposition hskew p
  have hflow : ∀ (t : ℝ) x, g (x₀ + t • q + exp (t • Ω) x) =
      -τ / α + Real.exp (α * t) * (g (x₀ + x) - -τ / α) := fun t x => by
    have := flow_graph hX hXf (x₀ := x₀) (q := q) (κ := -τ / α) (σ := 0) hq hΩq
      (by field_simp; ring) (mul_zero _) t x
    rwa [mul_zero, add_zero] at this
  set κ := -τ / α
  have hq0 : q ≠ 0 := by
    rintro rfl
    refine hnc ⟨κ, fun y => ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, y = x₀ + x := ⟨y - x₀, by abel⟩
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Z) ‖x‖).exists_bound_of_continuousOn
      (f := fun z => g (x₀ + z) - κ) (by fun_prop)
    have hb : ∀ s : ℝ, Real.exp s * |g (x₀ + x) - κ| ≤ M := fun s => by
      have h1 := hflow (s / α) x
      rw [smul_zero, add_zero, mul_div_cancel₀ _ hα] at h1
      have h2 := hM (exp ((s / α) • Ω) x) (by
        rw [mem_closedBall_zero_iff, norm_exp_apply (ρ := 0) (fun x => by
          rw [hΩ, hΩ0 trivial]), zero_mul, Real.exp_zero, one_mul])
      rw [h1, add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] at h2
      exact h2
    by_contra hne
    have hpos : 0 < |g (x₀ + x) - κ| := abs_pos.2 (sub_ne_zero.2 hne)
    have h1 := hb (M / |g (x₀ + x) - κ|)
    have h2 := Real.add_one_le_exp (M / |g (x₀ + x) - κ|)
    have h3 := mul_le_mul_of_nonneg_right h2 hpos.le
    rw [add_mul, div_mul_cancel₀ _ hpos.ne'] at h3
    linarith
  have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq0
  refine ⟨x₀, ‖q‖⁻¹ • q, κ, α / ‖q‖, ‖q‖⁻¹ • Ω, norm_smul_inv_norm hq0,
    div_ne_zero hα hqn.ne', fun x y => ?_, ?_, fun t x => ?_⟩
  · simp only [smul_apply, real_inner_smul_left, real_inner_smul_right, hskew x y]
    ring
  · simp [hΩq]
  · have := hflow (t * ‖q‖⁻¹) x
    rw [smul_smul, smul_smul, this]
    congr 3
    ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The intrinsic normal form of a vertically rigid function that is not affine: along `t ↦ x₀ + t u`
the function `f - κ - ⟨b, ·⟩` is multiplied by `e^{k t}` and turned by `exp (t Ω)`, and `f` is linear
along `b`. -/
structure NormalForm (f : E → ℝ) (x₀ u b : E) (κ k : ℝ) (Ω : E →L[ℝ] E) : Prop where
  norm_u : ‖u‖ = 1
  k_ne : k ≠ 0
  skew : ∀ x y, ⟪Ω x, y⟫ = -⟪x, Ω y⟫
  map_u : Ω u = 0
  map_b : Ω b = 0
  inner_b_u : ⟪b, u⟫ = 0
  along_b : ∀ (s : ℝ) x, f (x + s • b) = f x + s * ‖b‖ ^ 2
  flow : ∀ (t : ℝ) x, f (x₀ + t • u + exp (t • Ω) x) =
    κ + ⟪b, x⟫ + Real.exp (k * t) * (f (x₀ + x) - κ - ⟪b, x⟫)

/-- **Theorem A, necessity**, in intrinsic form. -/
theorem vertical_necessity {f : E → ℝ} (hf : Continuous f) {C : Set ℝ} (hCpos : ∀ c ∈ C, 0 < c)
    (hC : ¬ C.Countable) (h : VerticallyRigidFor C f) :
    (∃ (w : E) (κ : ℝ), ∀ x, f x = ⟪w, x⟫ + κ) ∨
      ∃ (x₀ u b : E) (κ k : ℝ) (Ω : E →L[ℝ] E), NormalForm f x₀ u b κ k Ω := by
  obtain ⟨Y, b, hb, hadd, C₁, hC₁C, hC₁, hiso⟩ := reduction hf hC (a := fun c => c)
    (r := fun _ => 1) hCpos (fun _ _ => one_pos) (fun c _ => mul_one c)
    (fun c hc => by simpa using h c hc)
  have hν := nu_pos b 1
  let g : Yᗮ → ℝ := fun x => f x / nu b 1
  have hg : Continuous g := by fun_prop
  let P : E →L[ℝ] Yᗮ := Yᗮ.orthogonalProjectionOnto
  have hdec : ∀ x : E, x - P x ∈ Y := fun x => by
    have := Yᗮ.sub_starProjection_mem_orthogonal x
    rwa [Submodule.orthogonal_orthogonal] at this
  have hbZ : ∀ z : Yᗮ, ⟪b, (z : E)⟫ = 0 := fun z => (Submodule.mem_orthogonal _ _).1 z.2 b hb
  have hfg : ∀ x : E, f x = nu b 1 * g (P x) + ⟪b, x⟫ := fun x => by
    have h1 := hadd (P x : E) _ (hdec x)
    rw [add_sub_cancel, inner_sub_right, hbZ, sub_zero] at h1
    rw [h1]
    change _ = nu b 1 * (f (P x : E) / nu b 1) + _
    rw [mul_div_cancel₀ _ hν.ne']
  by_cases hconst : ∃ κ, ∀ x, g x = κ
  · obtain ⟨κ, hκ⟩ := hconst
    exact Or.inl ⟨b, nu b 1 * κ, fun x => by rw [hfg, hκ, add_comm]⟩
  right
  obtain ⟨c₀, hc₀⟩ : C₁.Nonempty := Set.nonempty_iff_ne_empty.2 fun h0 => hC₁ (h0 ▸ Set.countable_empty)
  let lam : ℝ → ℝ := fun c => c * nu b 1 / nu b c
  have hlam : ∀ c ∈ C₁, 0 < lam c := fun c hc =>
    div_pos (mul_pos (hCpos c (hC₁C hc)) hν) (nu_pos b c)
  have hinj : Set.InjOn (fun c => lam c₀ / lam c) C₁ := fun c hc d hd hcd => by
    refine factor_injOn b (hCpos c (hC₁C hc)) (hCpos d (hC₁C hd)) ?_
    simp only at hcd
    rw [div_eq_div_iff (hlam c hc).ne' (hlam d hd).ne'] at hcd
    exact (mul_left_cancel₀ (hlam c₀ hc₀).ne' hcd).symm
  obtain ⟨x₀, u, κ, k, Ω, hu, hk, hskew, hΩu, hflow⟩ := vertical_normal_form hg hconst
    (C := (fun c => lam c₀ / lam c) '' C₁)
    (fun hcount => hC₁ (Set.countable_of_injective_of_countable_image hinj hcount))
    (by rintro _ ⟨c, hc, rfl⟩; exact div_pos (hlam _ hc₀) (hlam c hc))
    (by
      rintro _ ⟨c, hc, rfl⟩
      obtain ⟨ρ, p, τ, hρ⟩ := hiso c hc c₀ hc₀
      refine ⟨ρ, p, τ / lam c, fun x => ?_⟩
      have h1 := hρ x
      rw [one_smul, one_smul] at h1
      have h2 : ∀ (d : ℝ) (z : Yᗮ), d * f (z : E) / nu b d = lam d * g z := fun d z => by
        change _ = d * nu b 1 / nu b d * (f (z : E) / nu b 1)
        field_simp
      rw [h2, h2] at h1
      have h3 := (hlam c hc).ne'
      field_simp
      linarith)
  let Ω' : E →L[ℝ] E := Yᗮ.subtypeL.comp (Ω.comp P)
  have hPz : ∀ z : Yᗮ, P (z : E) = z := fun z =>
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z
  have hPY : ∀ y ∈ Y, P y = 0 := fun y hy =>
    Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hy
  have hPinner : ∀ (z : Yᗮ) (y : E), ⟪(z : E), y⟫ = ⟪z, P y⟫ := fun z y => by
    have h1 := (Submodule.mem_orthogonal' _ _).1 z.2 _ (hdec y)
    rw [inner_sub_right, sub_eq_zero] at h1
    exact h1
  have hexpP : ∀ (t : ℝ) x, P (exp (t • Ω') x) = exp (t • Ω) (P x) := fun t x =>
    (exp_intertwine Ω Ω' P (fun v => by
      change Ω (P v) = P ((Ω (P v) : Yᗮ) : E)
      rw [hPz]) t x).symm
  have hexpb : ∀ (t : ℝ) x, ⟪b, exp (t • Ω') x⟫ = ⟪b, x⟫ := fun t x => by
    have h1 := exp_intertwine (0 : ℝ →L[ℝ] ℝ) Ω' (innerSL ℝ b) (fun v => by
      change (0 : ℝ) = ⟪b, ((Ω (P v) : Yᗮ) : E)⟫
      rw [hbZ]) t x
    simpa using h1.symm
  refine ⟨x₀, u, b, nu b 1 * κ, k, Ω', ?_⟩
  refine ⟨hu, hk, fun x y => ?_, ?_, ?_, hbZ u, fun s x => ?_, fun t x => ?_⟩
  · change ⟪((Ω (P x) : Yᗮ) : E), y⟫ = -⟪x, ((Ω (P y) : Yᗮ) : E)⟫
    have h1 : ⟪x, ((Ω (P y) : Yᗮ) : E)⟫ = ⟪P x, Ω (P y)⟫ := by
      rw [real_inner_comm, hPinner, real_inner_comm]
    rw [hPinner, hskew, h1]
  · change ((Ω (P u) : Yᗮ) : E) = 0
    rw [hPz, hΩu]; rfl
  · change ((Ω (P b) : Yᗮ) : E) = 0
    rw [hPY b hb, map_zero]; rfl
  · rw [hadd x _ (Y.smul_mem s hb), real_inner_smul_right, real_inner_self_eq_norm_sq]
  · have h1 : P ((x₀ : E) + t • (u : E) + exp (t • Ω') x) = x₀ + t • u + exp (t • Ω) (P x) := by
      rw [map_add, map_add, map_smul, hPz, hPz, hexpP]
    have h2 : P ((x₀ : E) + x) = x₀ + P x := by rw [map_add, hPz]
    rw [hfg, h1, hflow, hfg ((x₀ : E) + x), h2]
    simp only [inner_add_right, real_inner_smul_right, hbZ, hexpb]
    ring

end RigidFunctions
