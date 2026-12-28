import Conjectures.RigidFunctions.Vertical
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Horizontally rigid functions are affine
-/

open Filter Topology NormedSpace
open scoped RealInnerProductSpace

namespace RigidFunctions

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

omit [FiniteDimensional ℝ Z] in
/-- If a similarity of ratio `r` multiplies `g - κ` by `a`, up to a constant, and `|g - κ|` has the
exact growth `m R ^ δ` around `x₀`, then `a ≤ r ^ δ`. -/
lemma factor_le {g : Z → ℝ} {x₀ : Z} {κ m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hle : ∀ x, |g x - κ| ≤ m * ‖x - x₀‖ ^ δ)
    (hat : ∀ R : ℝ, 0 < R → ∃ x, ‖x - x₀‖ = R ∧ |g x - κ| = m * R ^ δ)
    (ρ : Z ≃ₗᵢ[ℝ] Z) {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (p : Z) (τ : ℝ)
    (h : ∀ x, g (r • ρ x + p) = a * g x + τ) : a ≤ r ^ δ := by
  set d := ‖r • ρ x₀ + p - x₀‖
  set c := |a * κ + τ - κ|
  have key : ∀ R : ℝ, 0 < R → a ≤ (r + d * R⁻¹) ^ δ + c / m * R⁻¹ ^ δ := by
    intro R hR
    obtain ⟨x, hx, hxg⟩ := hat R hR
    have h1 := hle (r • ρ x + p)
    have h2 : ‖r • ρ x + p - x₀‖ ≤ r * R + d := by
      have : r • ρ x + p - x₀ = r • ρ (x - x₀) + (r • ρ x₀ + p - x₀) := by
        rw [map_sub, smul_sub]; abel
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ρ.norm_map, hx, Real.norm_of_nonneg hr.le]
    have h3 : a * (m * R ^ δ) - c ≤ |g (r • ρ x + p) - κ| := by
      rw [h, ← hxg]
      have h4 : a * g x + τ - κ = a * (g x - κ) + (a * κ + τ - κ) := by ring
      rw [h4]
      have h5 := abs_sub_abs_le_abs_sub (a * (g x - κ)) (-(a * κ + τ - κ))
      rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_pos ha] at h5
      exact h5
    have hd : 0 ≤ d := norm_nonneg _
    have h6 : ‖r • ρ x + p - x₀‖ ^ δ ≤ (r * R + d) ^ δ :=
      Real.rpow_le_rpow (norm_nonneg _) h2 hδ.le
    have h7 : (r * R + d) ^ δ = (r + d * R⁻¹) ^ δ * R ^ δ := by
      rw [← Real.mul_rpow (by positivity) hR.le]
      congr 1; field_simp
    have h8 : a * (m * R ^ δ) - c ≤ m * ((r + d * R⁻¹) ^ δ * R ^ δ) := by
      rw [← h7]
      exact h3.trans (h1.trans (mul_le_mul_of_nonneg_left h6 hm.le))
    have hRδ : 0 < R ^ δ := Real.rpow_pos_of_pos hR δ
    rw [Real.inv_rpow hR.le]
    have h9 : a * (m * R ^ δ) ≤ ((r + d * R⁻¹) ^ δ + c / m * (R ^ δ)⁻¹) * (m * R ^ δ) := by
      have : ((r + d * R⁻¹) ^ δ + c / m * (R ^ δ)⁻¹) * (m * R ^ δ) =
          m * ((r + d * R⁻¹) ^ δ * R ^ δ) + c := by field_simp
      rw [this]; linarith
    exact le_of_mul_le_mul_right h9 (by positivity)
  have hlim : Tendsto (fun R : ℝ => (r + d * R⁻¹) ^ δ + c / m * R⁻¹ ^ δ) atTop
      (𝓝 ((r + d * 0) ^ δ + c / m * 0 ^ δ)) := by
    have h1 : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    exact (((h1.const_mul d).const_add r).rpow_const (Or.inr hδ.le)).add
      ((h1.rpow_const (Or.inr hδ.le)).const_mul _)
  rw [mul_zero, add_zero, Real.zero_rpow hδ.ne', mul_zero, add_zero] at hlim
  exact ge_of_tendsto hlim ((eventually_gt_atTop 0).mono key)

/-- **Section 6**, for the restriction `g` to `Yᗮ`. If the graph of a continuous non-constant
function is preserved by similarities of `Z` with uncountably many ratios, then the vertical factor
is a fixed non-zero power of the ratio. -/
theorem horizontal_exponent {g : Z → ℝ} (hg : Continuous g) (hnc : ¬ ∃ κ, ∀ x, g x = κ)
    {C : Set ℝ} (hC : ¬ C.Countable) (hCpos : ∀ r ∈ C, 0 < r) {a : ℝ → ℝ} (ha : ∀ r ∈ C, 0 < a r)
    (h : ∀ r ∈ C, ∃ (ρ : Z ≃ₗᵢ[ℝ] Z) (p : Z) (τ : ℝ), ∀ x, g (r • ρ x + p) = a r * g x + τ) :
    ∃ δ : ℝ, δ ≠ 0 ∧ ∀ r ∈ C, a r = r ^ δ := by
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : Z, z₁ ≠ 0 := by
    by_contra! h0
    exact hnc ⟨g 0, fun x => by rw [h0 x]⟩
  set z₀ := ‖z₁‖⁻¹ • z₁
  have hz : ‖z₀‖ = 1 := norm_smul_inv_norm hz₁
  let χ : ((Z × ℝ × ℝ) →L[ℝ] (Z × ℝ × ℝ)) → ℝ := fun T => ‖(T (z₀, 0, 0)).1‖
  obtain ⟨X, hX, t₁, ht₁⟩ := exists_oneParameter_clm (graphMonoid g z₀ hz False)
    (isClosed_graphMonoid hg z₀ hz False) χ
    ((ContinuousLinearMap.apply ℝ _ ((z₀, 0, 0) : Z × ℝ × ℝ)).continuous.fst.norm)
    (fun S hS T hT => by
      change ‖(S (T (z₀, 0, 0))).1‖ = _
      have h1 : T (z₀, 0, 0) = ((T (z₀, 0, 0)).1, 0, 0) :=
        Prod.ext rfl (Prod.ext (hT.1 _) (hT.2.2.1 z₀))
      rw [h1, hS.2.2.2.1]) hz
    (fun hcount => hC (hcount.mono fun r hr => by
      obtain ⟨ρ, p, τ, hρ⟩ := h r hr
      refine ⟨_, isUnitIn_lift hz (iso := False) ρ (hCpos r hr) (ha r hr).ne' False.elim p τ hρ, ?_⟩
      simp [χ, norm_smul, hz, abs_of_pos (hCpos r hr)]))
  obtain ⟨Ω, p, α, τ, hΩ, -, hXf⟩ := generator_shape hX
  set s := ⟪Ω z₀, z₀⟫
  have hnorm := norm_exp_apply hΩ
  have hs : s ≠ 0 := by
    intro hs
    apply ht₁
    have h1 := exp_intertwine X Ω (ContinuousLinearMap.inl ℝ Z (ℝ × ℝ)) (fun v => by
      change X (v, 0, 0) = (Ω v, 0, 0)
      rw [hXf]; simp) t₁ z₀
    change ‖(exp (t₁ • X) (ContinuousLinearMap.inl ℝ Z (ℝ × ℝ) z₀)).1‖ = 1
    rw [h1]
    change ‖exp (t₁ • Ω) z₀‖ = 1
    rw [hnorm, hs, zero_mul, Real.exp_zero, one_mul, hz]
  -- the common fixed point
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, Ω x₀ + p = 0 := by
    have hinj : Function.Injective (Ω : Z →ₗ[ℝ] Z) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have h1 := hΩ x
      have hx' : Ω x = 0 := hx
      rw [hx', inner_zero_left] at h1
      have h2 := (mul_eq_zero.1 h1.symm).resolve_left hs
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
    obtain ⟨x₀, hx⟩ := LinearMap.injective_iff_surjective.1 hinj (-p)
    exact ⟨x₀, by rw [show Ω x₀ = -p from hx, neg_add_cancel]⟩
  have hexp0 : ∀ t : ℝ, exp (t • Ω) (0 : Z) = 0 := fun t => map_zero _
  -- contraction to the fixed point
  have hcontr : ∀ x, Tendsto (fun t : ℝ => g (x₀ + exp ((t / s) • Ω) x)) atBot (𝓝 (g x₀)) := by
    intro x
    have h1 : Tendsto (fun t : ℝ => exp ((t / s) • Ω) x) atBot (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h2 : (fun t : ℝ => ‖exp ((t / s) • Ω) x‖) = fun t => Real.exp t * ‖x‖ := funext fun t => by
        rw [hnorm, mul_div_cancel₀ _ hs]
      rw [h2]
      simpa using Real.tendsto_exp_atBot.mul_const ‖x‖
    have h3 := (hg.tendsto (x₀ + 0)).comp (h1.const_add x₀)
    simpa [Function.comp_def] using h3
  have hα : α ≠ 0 := by
    rintro rfl
    have hflow : ∀ (t : ℝ) x, g (x₀ + exp (t • Ω) x) = t * τ + g (x₀ + x) := fun t x => by
      have := flow_graph hX hXf (x₀ := x₀) (q := 0) (κ := 0) (σ := τ) hx₀ (map_zero _)
        (by ring) (zero_mul _) t x
      simpa using this
    have hτ : τ = 0 := by
      have := hflow 1 0
      rw [hexp0] at this
      linarith
    refine hnc ⟨g x₀, fun y => ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, y = x₀ + x := ⟨y - x₀, by abel⟩
    refine tendsto_nhds_unique ?_ (hcontr x)
    refine tendsto_const_nhds.congr fun t => ?_
    rw [hflow, hτ, mul_zero, zero_add]
  set κ := -τ / α
  have hflow : ∀ (t : ℝ) x, g (x₀ + exp (t • Ω) x) - κ = Real.exp (α * t) * (g (x₀ + x) - κ) :=
    fun t x => by
      have := flow_graph hX hXf (x₀ := x₀) (q := 0) (κ := κ) (σ := 0) hx₀ (map_zero _)
        (by simp only [κ]; field_simp; ring) (mul_zero _) t x
      rw [smul_zero, add_zero, mul_zero, add_zero] at this
      rw [this]; ring
  -- the exponent
  set δ := α / s
  have hflow' : ∀ (R : ℝ) (_ : 0 < R) x, |g (x₀ + exp ((Real.log R / s) • Ω) x) - κ| =
      R ^ δ * |g (x₀ + x) - κ| := fun R hR x => by
    rw [hflow, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_def_of_pos hR]
    congr 2
    simp only [δ]; ring
  have hnormR : ∀ (R : ℝ) (_ : 0 < R) x, ‖exp ((Real.log R / s) • Ω) x‖ = R * ‖x‖ := fun R hR x => by
    rw [hnorm, mul_div_cancel₀ _ hs, Real.exp_log hR]
  have hδ : 0 < δ := by
    by_contra! hδ
    have hδ0 : δ ≠ 0 := div_ne_zero hα hs
    refine hnc ⟨κ, fun y => ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, y = x₀ + x := ⟨y - x₀, by abel⟩
    have h1 : Tendsto (fun t : ℝ => Real.exp (-δ * t) * (g (x₀ + exp ((t / s) • Ω) x) - κ)) atBot
        (𝓝 (0 * (g x₀ - κ))) := by
      refine Tendsto.mul ?_ ((hcontr x).sub_const κ)
      exact Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atBot (neg_pos.2 (lt_of_le_of_ne hδ hδ0)))
    rw [zero_mul] at h1
    refine sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr fun t => ?_) h1)
    rw [hflow, ← mul_assoc, ← Real.exp_add]
    have : -δ * t + α * (t / s) = 0 := by simp only [δ]; ring
    rw [this, Real.exp_zero, one_mul]
  -- the maximum on the unit sphere
  obtain ⟨v, hv, hmax⟩ := (isCompact_sphere (0 : Z) 1).exists_isMaxOn ⟨z₀, by simpa using hz⟩
    (f := fun x => |g (x₀ + x) - κ|) (by fun_prop)
  have hvn : ‖v‖ = 1 := by simpa using hv
  set m := |g (x₀ + v) - κ|
  have hx0κ : g x₀ - κ = 0 := by
    have h1 := hflow (Real.log 2 / α) 0
    rw [hexp0, add_zero, mul_div_cancel₀ _ hα, Real.exp_log two_pos] at h1
    linarith
  have hle : ∀ x, |g x - κ| ≤ m * ‖x - x₀‖ ^ δ := by
    intro y
    obtain ⟨x, rfl⟩ : ∃ x, y = x₀ + x := ⟨y - x₀, by abel⟩
    rw [add_sub_cancel_left]
    rcases eq_or_ne x 0 with rfl | hx
    · rw [add_zero, hx0κ, abs_zero]; positivity
    have hxn := norm_pos_iff.2 hx
    have h1 := hflow' ‖x‖⁻¹ (inv_pos.2 hxn) x
    have h2 : |g (x₀ + exp ((Real.log ‖x‖⁻¹ / s) • Ω) x) - κ| ≤ m := hmax (by
      rw [mem_sphere_zero_iff_norm, hnormR _ (inv_pos.2 hxn), inv_mul_cancel₀ hxn.ne'])
    rw [h1, Real.inv_rpow hxn.le, ← div_eq_inv_mul, div_le_iff₀ (Real.rpow_pos_of_pos hxn δ)] at h2
    exact h2
  have hat : ∀ R : ℝ, 0 < R → ∃ x, ‖x - x₀‖ = R ∧ |g x - κ| = m * R ^ δ := by
    intro R hR
    refine ⟨x₀ + exp ((Real.log R / s) • Ω) v, ?_, ?_⟩
    · rw [add_sub_cancel_left, hnormR R hR, hvn, mul_one]
    · rw [hflow' R hR, mul_comm]
  have hm : 0 < m := by
    refine lt_of_le_of_ne (abs_nonneg _) fun hm0 => hnc ⟨κ, fun y => ?_⟩
    have := hle y
    rw [← hm0, zero_mul] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  refine ⟨δ, hδ.ne', fun r hr => le_antisymm ?_ ?_⟩
  · obtain ⟨ρ, p', τ', hρ⟩ := h r hr
    exact factor_le hm hδ hle hat ρ (hCpos r hr) (ha r hr) p' τ' hρ
  · obtain ⟨ρ, p', τ', hρ⟩ := h r hr
    have hr0 := hCpos r hr
    have ha0 := ha r hr
    have h1 := factor_le hm hδ hle hat ρ.symm (inv_pos.2 hr0) (inv_pos.2 ha0)
      (-(r⁻¹ • ρ.symm p')) (-((a r)⁻¹ * τ')) (fun x => by
        have h1 := hρ (r⁻¹ • ρ.symm x + -(r⁻¹ • ρ.symm p'))
        have h2 : r • ρ (r⁻¹ • ρ.symm x + -(r⁻¹ • ρ.symm p')) + p' = x := by
          rw [map_add, map_neg, map_smul, map_smul, ρ.apply_symm_apply, ρ.apply_symm_apply,
            smul_add, smul_neg, smul_smul, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, one_smul,
            neg_add_cancel_right]
        rw [h2] at h1
        rw [h1]
        field_simp
        ring)
    rw [Real.inv_rpow hr0.le] at h1
    exact (inv_le_inv₀ ha0 (Real.rpow_pos_of_pos hr0 δ)).1 h1

/-- The factors that occur for a function that is linear along `b` are not a power of the ratio on
an uncountable set. -/
lemma power_contradiction {C : Set ℝ} (hC : ¬ C.Countable) (hCpos : ∀ c ∈ C, 0 < c) {B K γ : ℝ}
    (hB : 0 ≤ B) (hγ : γ ≠ 0) (h : ∀ c ∈ C, 1 + c ^ 2 * B = K * c ^ γ) : False := by
  have han : AnalyticOnNhd ℝ (fun c : ℝ => 1 + c ^ 2 * B - K * c ^ γ) (Set.Ioi 0) := by
    intro c (hc : 0 < c)
    have h1 : AnalyticAt ℝ (fun c : ℝ => c ^ γ) c := by
      have h2 : AnalyticAt ℝ (fun c : ℝ => Real.exp (Real.log c * γ)) c :=
        ((analyticAt_log hc).mul analyticAt_const).rexp
      refine h2.congr ((eventually_gt_nhds hc).mono fun x hx => ?_)
      exact (Real.rpow_def_of_pos hx γ).symm
    exact (analyticAt_const.add ((analyticAt_id.pow 2).mul analyticAt_const)).sub
      (analyticAt_const.mul h1)
  have hall : ∀ c : ℝ, 0 < c → 1 + c ^ 2 * B = K * c ^ γ := fun c hc =>
    sub_eq_zero.1 (eq_zero_of_uncountable han hC hCpos (fun c hc => sub_eq_zero.2 (h c hc)) c hc)
  have h1 := hall 1 one_pos
  have h2 := hall 2 two_pos
  have h4 := hall 4 four_pos
  have h5 : (4 : ℝ) ^ γ = 2 ^ γ * 2 ^ γ := by
    rw [← Real.mul_rpow two_pos.le two_pos.le]; norm_num
  rw [Real.one_rpow, mul_one] at h1
  rw [h5] at h4
  have h6 : K * (1 + 4 ^ 2 * B) = (1 + 2 ^ 2 * B) ^ 2 := by rw [h4, h2]; ring
  have hB0 : B = 0 := by rw [← h1] at h6; nlinarith
  rw [hB0] at h1 h2
  have h7 : (2 : ℝ) ^ γ = 1 := by rw [← h1] at h2; linarith
  have h8 := congrArg Real.log h7
  rw [Real.log_rpow two_pos, Real.log_one] at h8
  exact hγ ((mul_eq_zero.1 h8).resolve_right (Real.log_pos one_lt_two).ne')

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Theorem B, necessity.** A continuous function that is horizontally rigid for an uncountable
set of factors is affine. -/
theorem horizontal_necessity {f : E → ℝ} (hf : Continuous f) {C : Set ℝ} (hCpos : ∀ c ∈ C, 0 < c)
    (hC : ¬ C.Countable) (h : HorizontallyRigidFor C f) :
    ∃ (w : E) (κ : ℝ), ∀ x, f x = ⟪w, x⟫ + κ := by
  obtain ⟨Y, b, hb, hadd, C₁, hC₁C, hC₁, hiso⟩ := reduction hf hC (a := fun _ => 1)
    (r := fun c => c) (fun _ _ => one_pos) hCpos (fun c _ => one_mul c)
    (fun c hc => by simpa using h c hc)
  have hν := nu_pos b 1
  let g : Yᗮ → ℝ := fun x => f x
  have hg : Continuous g := by fun_prop
  by_cases hconst : ∃ κ, ∀ x, g x = κ
  · obtain ⟨κ, hκ⟩ := hconst
    refine ⟨b, κ, fun x => ?_⟩
    have hy : x - Yᗮ.orthogonalProjectionOnto x ∈ Y := by
      have := Yᗮ.sub_starProjection_mem_orthogonal x
      rwa [Submodule.orthogonal_orthogonal] at this
    have h1 := hadd (Yᗮ.orthogonalProjectionOnto x : E) _ hy
    rw [add_sub_cancel, inner_sub_right, (Submodule.mem_orthogonal _ _).1
      (Yᗮ.orthogonalProjectionOnto x).2 b hb, sub_zero] at h1
    rw [h1, add_comm]
    exact congrArg _ (hκ _)
  exfalso
  obtain ⟨d, hd⟩ : C₁.Nonempty := Set.nonempty_iff_ne_empty.2 fun h0 => hC₁ (h0 ▸ Set.countable_empty)
  have hd0 := hCpos d (hC₁C hd)
  -- ratios relative to `d`
  obtain ⟨δ, hδ, hpow⟩ := horizontal_exponent hg hconst (C := (fun c => c / d) '' C₁)
    (a := fun r => nu b (r * d) / nu b d)
    (fun hcount => hC₁ (Set.countable_of_injective_of_countable_image
      (fun c _ c' _ hcc => (div_left_inj' hd0.ne').1 hcc) hcount))
    (by rintro _ ⟨c, hc, rfl⟩; exact div_pos (hCpos c (hC₁C hc)) hd0)
    (fun r _ => div_pos (nu_pos _ _) (nu_pos _ _))
    (by
      rintro _ ⟨c, hc, rfl⟩
      obtain ⟨ρ, p, τ, hρ⟩ := hiso c hc d hd
      refine ⟨ρ, c • p, τ * nu b c, fun x => ?_⟩
      have h1 := hρ (d⁻¹ • x)
      rw [map_smul] at h1
      have h2 : c • ((d⁻¹ • ρ x + p : Yᗮ) : E) = (((c / d) • ρ x + c • p : Yᗮ) : E) := by
        push_cast
        rw [smul_add, smul_smul, div_eq_mul_inv]
      have h3 : d • ((d⁻¹ • x : Yᗮ) : E) = x := by
        push_cast
        rw [smul_smul, mul_inv_cancel₀ hd0.ne', one_smul]
      rw [h2, h3, one_mul, one_mul] at h1
      have h4 := (nu_pos b c).ne'
      have h5 := (nu_pos b d).ne'
      change f _ = nu b (c / d * d) / nu b d * f x + τ * nu b c
      rw [div_mul_cancel₀ _ hd0.ne']
      field_simp at h1 ⊢
      linarith)
  refine power_contradiction (B := ‖b‖ ^ 2) (K := nu b d ^ 2 * (d ^ (2 * δ))⁻¹) (γ := 2 * δ) hC₁
    (fun c hc => hCpos c (hC₁C hc)) (by positivity) (by simpa using hδ) fun c hc => ?_
  have hc0 := hCpos c (hC₁C hc)
  have h1 := hpow (c / d) ⟨c, hc, rfl⟩
  simp only [div_mul_cancel₀ _ hd0.ne'] at h1
  rw [div_eq_iff (nu_pos b d).ne'] at h1
  rw [← nu_sq, h1, mul_pow, Real.div_rpow hc0.le hd0.le, div_pow, ← Real.rpow_mul_natCast hc0.le,
    ← Real.rpow_mul_natCast hd0.le]
  push_cast
  rw [mul_comm δ 2]
  ring

end RigidFunctions
