import Conjectures.BeckerSchwarzianConvergence.Distances
import Conjectures.BeckerSchwarzianConvergence.Extension
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Schwarzian convergence does not force pre-Schwarzian convergence in the class `Σ`

J. Becker asked (Problem 6.68 in Hayman and Lingham, *Research Problems in Function Theory*)
whether, for `f, f_n ∈ Σ`, convergence of the Schwarzian derivatives in the norm with weight
`(|z|² - 1)²` implies convergence of the pre-Schwarzian derivatives in the norm with weight
`|z|² - 1`. The answer is no, even if every `f_n` has a quasiconformal extension.

* `becker_counterexample`: the theorem of the written proof for the explicit functions.
* `becker_question_negative`: the negative answer to the question.
* `limitMap_image`, `limitMap_no_quasiconformal_extension_plane` and
  `limitMap_no_quasiconformal_extension_sphere`: the first remark, on the limit function.

Quasiconformality is the metric definition in `IsQuasiconformal`: a homeomorphism with bounded
linear dilatation. The sphere is `OnePoint ℂ` with the chordal distance.
-/

open Filter Topology
open scoped ENNReal

namespace BeckerSchwarzianConvergence

noncomputable section

/-- The theorem of the written proof. The functions `f = 2 / U` and
`f_n = 2 α_n / (exp (α_n U) - 1)` belong to `Σ`, the Schwarzian distance is at most `8π²/n²` for
`n ≥ 1`, the lower limit of the pre-Schwarzian distance is at least `2/π`, and every `f_n` is the
restriction to `|z| > 1` of a quasiconformal map `F` of the plane whose extension by `F(∞) = ∞` is a
quasiconformal map of the sphere. -/
theorem becker_counterexample :
    IsSigma limitMap ∧ (∀ n, IsSigma (approximant n)) ∧
    (∀ n : ℕ, 1 ≤ n → schwarzianDist (approximant n) limitMap ≤
      ENNReal.ofReal (8 * Real.pi ^ 2 / (n : ℝ) ^ 2)) ∧
    ENNReal.ofReal (2 / Real.pi) ≤
      liminf (fun n => preSchwarzianDist (approximant n) limitMap) atTop ∧
    ∀ n, ∃ F : ℂ → ℂ, Set.EqOn F (approximant n) exterior ∧
      IsQuasiconformal dist F ∧ IsQuasiconformal chordal (OnePoint.map F) :=
  ⟨limitMap_isSigma, approximant_isSigma, fun _ => schwarzianDist_le',
    le_liminf_preSchwarzianDist,
    fun n => ⟨extension n, extension_eqOn n, extension_isQuasiconformal n⟩⟩

/-- Becker's question has a negative answer, even for functions `f_n` with quasiconformal
extensions to the sphere. -/
theorem becker_question_negative :
    ¬ ∀ (f : ℂ → ℂ) (g : ℕ → ℂ → ℂ), IsSigma f → (∀ n, IsSigma (g n)) →
      (∀ n, ∃ G : OnePoint ℂ → OnePoint ℂ, IsQuasiconformal chordal G ∧
        G OnePoint.infty = OnePoint.infty ∧ ∀ z ∈ exterior, G z = (g n z : ℂ)) →
      Tendsto (fun n => schwarzianDist (g n) f) atTop (𝓝 0) →
      Tendsto (fun n => preSchwarzianDist (g n) f) atTop (𝓝 0) := by
  intro h
  refine not_tendsto_preSchwarzianDist (h limitMap approximant limitMap_isSigma
    approximant_isSigma (fun n => ⟨OnePoint.map (extension n),
      (extension_isQuasiconformal n).2, rfl, fun z hz => ?_⟩) tendsto_schwarzianDist)
  rw [OnePoint.map_some, extension_eqOn n hz]

/-! ### The limit function -/

lemma norm_sq_two_div_add (ζ : ℂ) (hζ : ζ ≠ 0) (s : ℝ) :
    ‖2 / ζ + s * (2 * Complex.I / Real.pi)‖ ^ 2 =
      (2 / Real.pi) ^ 2 * s ^ 2 + 4 * (1 - s * ζ.im * (2 / Real.pi)) / ‖ζ‖ ^ 2 := by
  have h0 : Complex.normSq ζ ≠ 0 := Complex.normSq_eq_zero.not.mpr hζ
  have hp := Real.pi_ne_zero
  have e : 2 / ζ + s * (2 * Complex.I / Real.pi) =
      ⟨2 * ζ.re / Complex.normSq ζ, -2 * ζ.im / Complex.normSq ζ + s * (2 / Real.pi)⟩ := by
    rw [show (s * (2 * Complex.I / Real.pi) : ℂ) = ((s * (2 / Real.pi) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    apply Complex.ext
    · rw [Complex.add_re, Complex.div_re, Complex.re_ofReal_mul]; simp
    · rw [Complex.add_im, Complex.div_im, Complex.im_ofReal_mul]; simp; ring
  rw [e, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
  field_simp
  rw [Complex.normSq_apply]
  ring

lemma lt_norm_two_div_add_iff (ζ : ℂ) (hζ : ζ ≠ 0) {s : ℝ} (hs : s ^ 2 = 1) :
    2 / Real.pi < ‖2 / ζ + s * (2 * Complex.I / Real.pi)‖ ↔ s * ζ.im < Real.pi / 2 := by
  have hp := Real.pi_pos
  have hn : 0 < ‖ζ‖ ^ 2 := by have := norm_pos_iff.mpr hζ; positivity
  rw [← pow_lt_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero,
    norm_sq_two_div_add ζ hζ, hs, mul_one, lt_add_iff_pos_right, div_pos_iff_of_pos_right hn]
  rw [show s * ζ.im * (2 / Real.pi) = s * ζ.im * 2 / Real.pi by ring]
  constructor
  · intro h
    have h1 : s * ζ.im * 2 / Real.pi < 1 := by linarith
    rw [div_lt_one hp] at h1
    linarith
  · intro h
    have h1 : s * ζ.im * 2 / Real.pi < 1 := by rw [div_lt_one hp]; linarith
    linarith

/-- The image of `|z| > 1` under the limit function is the complement of the two closed discs with
centres `±2i/π` and radius `2/π`, which touch at `0`. -/
theorem limitMap_image :
    limitMap '' exterior = {w : ℂ | 2 / Real.pi < ‖w - 2 * Complex.I / Real.pi‖ ∧
      2 / Real.pi < ‖w + 2 * Complex.I / Real.pi‖} := by
  have key : ∀ ζ : ℂ, ζ ≠ 0 → ((2 / Real.pi < ‖2 / ζ - 2 * Complex.I / Real.pi‖ ∧
      2 / Real.pi < ‖2 / ζ + 2 * Complex.I / Real.pi‖) ↔ |ζ.im| < Real.pi / 2) := by
    intro ζ hζ
    have h1 := lt_norm_two_div_add_iff ζ hζ (s := -1) (by norm_num)
    have h2 := lt_norm_two_div_add_iff ζ hζ (s := 1) (by norm_num)
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg] at h1
    rw [Complex.ofReal_one, one_mul] at h2
    rw [h1, h2, abs_lt]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (key _ (stripMap_ne_zero hz)).mpr (abs_stripMap_im_lt hz)
  · intro hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      have := hw.2
      rw [zero_add, norm_div, norm_mul, Complex.norm_two, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one] at this
      exact lt_irrefl _ this
    set ζ := 2 / w with hζ
    have hζ0 : ζ ≠ 0 := div_ne_zero two_ne_zero hw0
    have hwζ : w = 2 / ζ := by rw [hζ, div_div_cancel₀ two_ne_zero]
    have him : |ζ.im| < Real.pi / 2 := (key ζ hζ0).mp (by rw [← hwζ]; exact hw)
    have him' := abs_lt.mp him
    have hlog : Complex.log (Complex.exp ζ) = ζ :=
      Complex.log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    set e := Complex.exp ζ with he
    have he1 : e - 1 ≠ 0 := by
      intro h
      rw [sub_eq_zero.mp h, Complex.log_one] at hlog
      exact hζ0 hlog.symm
    have hre : 0 < e.re := by
      rw [he, Complex.exp_re]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo him')
    have hinv : ((e + 1) / (e - 1) + 1) / ((e + 1) / (e - 1) - 1) = e := by
      rw [div_add_one he1, div_sub_one he1, div_div_div_cancel_right₀ he1]
      ring_nf
    refine ⟨(e + 1) / (e - 1), ?_, ?_⟩
    · have h1 := moebius_re ((e + 1) / (e - 1))
      rw [hinv] at h1
      rw [h1] at hre
      have h2 : 0 < ‖(e + 1) / (e - 1)‖ ^ 2 - 1 := by
        by_contra hcon
        exact absurd hre (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hcon)
          (sq_nonneg _)))
      change 1 < ‖(e + 1) / (e - 1)‖
      nlinarith [norm_nonneg ((e + 1) / (e - 1))]
    · rw [limitMap, stripMap, hinv, hlog, hwζ]

/-- `f(z) → 0` as `z → 1` or `z → -1` in the exterior. -/
lemma limitMap_tendsto_zero {x : ℂ} (hx : x = 1 ∨ x = -1) :
    Tendsto limitMap (𝓝[exterior] x) (𝓝 0) := by
  have hlog : Tendsto (fun z : ℂ => |Real.log ‖(z + 1) / (z - 1)‖|) (𝓝[exterior] x) atTop := by
    rcases hx with rfl | rfl
    · have h1 : Tendsto (fun z : ℂ => ‖(z - 1) / (z + 1)‖) (𝓝[exterior] 1) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have : ContinuousAt (fun z : ℂ => ‖(z - 1) / (z + 1)‖) 1 := by
            refine ContinuousAt.norm (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
          simpa [ContinuousAt] using this.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact norm_ne_zero_iff.mpr (div_ne_zero (sub_one_ne hz) (add_one_ne hz))
      refine (tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsNE_zero.comp h1)).congr fun z => ?_
      simp only [Function.comp]
      rw [← inv_div (z + 1), norm_inv, Real.log_inv, abs_neg]
    · have h1 : Tendsto (fun z : ℂ => ‖(z + 1) / (z - 1)‖) (𝓝[exterior] (-1)) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have : ContinuousAt (fun z : ℂ => ‖(z + 1) / (z - 1)‖) (-1) := by
            refine ContinuousAt.norm (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
          simpa [ContinuousAt] using this.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact norm_ne_zero_iff.mpr (div_ne_zero (add_one_ne hz) (sub_one_ne hz))
      exact tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsNE_zero.comp h1)
  have h2 : Tendsto (fun z => ‖stripMap z‖) (𝓝[exterior] x) atTop := by
    refine tendsto_atTop_mono (fun z => ?_) hlog
    rw [← Complex.log_re]
    exact Complex.abs_re_le_norm _
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (tendsto_const_nhds (x := (2 : ℝ))).div_atTop h2 |>.congr fun z => ?_
  rw [limitMap, norm_div, Complex.norm_two]

lemma neBot_nhdsWithin_exterior {x : ℂ} (hx : ‖x‖ = 1) : (𝓝[exterior] x).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have h : exterior = (Metric.closedBall (0 : ℂ) 1)ᶜ := by
    ext z; simp [exterior]
  rw [h, closure_compl, interior_closedBall _ one_ne_zero]
  simp [hx]

/-- The limit function has no quasiconformal extension. In fact no injective map of the plane or
of the sphere that agrees with it in `|z| > 1` is continuous (take for `ι` the identity or the
inclusion of the plane into the sphere). -/
theorem limitMap_no_extension {Y : Type*} [TopologicalSpace Y] [T2Space Y] (ι : ℂ → Y)
    (hι : Continuous ι) :
    ¬ ∃ G : ℂ → Y, Continuous G ∧ Function.Injective G ∧
      ∀ z ∈ exterior, G z = ι (limitMap z) := by
  rintro ⟨G, hG, hinj, hext⟩
  have key : ∀ x : ℂ, x = 1 ∨ x = -1 → G x = ι 0 := by
    intro x hx
    have hx1 : ‖x‖ = 1 := by rcases hx with rfl | rfl <;> simp
    have := neBot_nhdsWithin_exterior hx1
    refine tendsto_nhds_unique (hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (((hι.tendsto 0).comp (limitMap_tendsto_zero hx)).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz using (hext z hz).symm
  have h := hinj ((key 1 (Or.inl rfl)).trans (key (-1) (Or.inr rfl)).symm)
  norm_num at h

/-- The limit function has no quasiconformal extension to the plane. -/
theorem limitMap_no_quasiconformal_extension_plane :
    ¬ ∃ F : ℂ → ℂ, IsQuasiconformal dist F ∧ Set.EqOn F limitMap exterior := by
  rintro ⟨F, hF, h⟩
  exact limitMap_no_extension id continuous_id ⟨F, hF.1.continuous, hF.1.injective, h⟩

/-- The limit function has no quasiconformal extension to the sphere. -/
theorem limitMap_no_quasiconformal_extension_sphere :
    ¬ ∃ G : OnePoint ℂ → OnePoint ℂ, IsQuasiconformal chordal G ∧
      ∀ z ∈ exterior, G z = (limitMap z : ℂ) := by
  rintro ⟨G, hG, h⟩
  exact limitMap_no_extension ((↑) : ℂ → OnePoint ℂ) OnePoint.continuous_coe
    ⟨fun z => G z, hG.1.continuous.comp OnePoint.continuous_coe,
      hG.1.injective.comp OnePoint.coe_injective, h⟩

end

/-! ### The constant Laurent coefficients -/

/-- The constant coefficient of a Laurent expansion in `|z| > 1` is the limit of `f(z) - z` at
infinity. -/
lemma tendsto_of_laurent {f : ℂ → ℂ} {b : ℕ → ℂ}
    (hb : ∀ z ∈ exterior, HasSum (fun k : ℕ => b k * (z ^ k)⁻¹) (f z - z)) :
    Tendsto (fun z => f z - z) (Bornology.cobounded ℂ) (𝓝 (b 0)) := by
  have hev : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, 2 ≤ ‖z‖ :=
    tendsto_norm_cobounded_atTop.eventually_ge_atTop 2
  have h2 : Summable fun k : ℕ => ‖b k * ((2 : ℂ) ^ k)⁻¹‖ :=
    (hb 2 (by simp [exterior])).summable.norm
  have hlim : ∀ k : ℕ, Tendsto (fun z : ℂ => b k * (z ^ k)⁻¹) (Bornology.cobounded ℂ)
      (𝓝 (if k = 0 then b 0 else 0)) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have h := ((tendsto_inv₀_cobounded (α := ℂ)).pow k).const_mul (b k)
      rw [zero_pow hk, mul_zero] at h
      rw [ite_eq_right hk]
      exact h.congr fun z => by rw [inv_pow]
  have h := tendsto_tsum_of_dominated_convergence h2 hlim (by
    filter_upwards [hev] with z hz k
    rw [norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, norm_pow, Complex.norm_two]
    gcongr)
  rw [tsum_ite_eq] at h
  refine h.congr' ?_
  filter_upwards [hev] with z hz
  exact (hb z (show 1 < ‖z‖ by linarith)).tsum_eq

lemma neg_mem_exterior {z : ℂ} (hz : z ∈ exterior) : -z ∈ exterior := by
  change 1 < ‖-z‖
  rwa [norm_neg]

/-- `U` is odd in the exterior. -/
lemma stripMap_neg {z : ℂ} (hz : z ∈ exterior) : stripMap (-z) = -stripMap z := by
  have h : (-z + 1) / (-z - 1) = ((z + 1) / (z - 1))⁻¹ := by
    rw [inv_div, ← neg_div_neg_eq]
    congr 1 <;> ring
  rw [stripMap, stripMap, h, Complex.log_inv]
  intro harg
  have h1 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (moebius_re_pos hz))
  rw [harg, abs_of_pos Real.pi_pos] at h1
  linarith [Real.pi_pos]

/-- If `f(-z) = -f(z) - s` in the exterior, then the constant Laurent coefficient is `-s/2`. -/
lemma laurent_zero_of_symm {f : ℂ → ℂ} {b : ℕ → ℂ} {s : ℂ}
    (hb : ∀ z ∈ exterior, HasSum (fun k : ℕ => b k * (z ^ k)⁻¹) (f z - z))
    (hs : ∀ z ∈ exterior, f (-z) = -f z - s) : b 0 = -s / 2 := by
  have h := tendsto_of_laurent hb
  have h1 : Tendsto (fun z : ℂ => f (-z) - -z) (Bornology.cobounded ℂ) (𝓝 (b 0)) :=
    h.comp Filter.tendsto_neg_cobounded
  have h2 : Tendsto (fun z : ℂ => f (-z) - -z) (Bornology.cobounded ℂ) (𝓝 (-b 0 - s)) := by
    refine (h.neg.sub_const s).congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 1] with z hz
    rw [hs z hz]; ring
  have := tendsto_nhds_unique h1 h2
  linear_combination this / 2

/-- `b_0 = 0` for the limit function: `f(z) = z + O(1/z)` at infinity. -/
theorem limitMap_laurent_zero {b : ℕ → ℂ}
    (hb : ∀ z ∈ exterior, HasSum (fun k : ℕ => b k * (z ^ k)⁻¹) (limitMap z - z)) : b 0 = 0 := by
  have := laurent_zero_of_symm (s := 0) hb fun z hz => by
    rw [limitMap, limitMap, stripMap_neg hz, div_neg, sub_zero]
  simpa using this

/-- `b_0 = -α_n` for `f_n`: `f_n(z) = z - α_n + O(1/z)` at infinity. -/
theorem approximant_laurent_zero (n : ℕ) {b : ℕ → ℂ}
    (hb : ∀ z ∈ exterior, HasSum (fun k : ℕ => b k * (z ^ k)⁻¹) (approximant n z - z)) :
    b 0 = -alpha n := by
  have := laurent_zero_of_symm (s := 2 * alpha n) hb fun z hz => by
    have h1 := exp_sub_one_ne (n := n) hz
    have h2 := exp_sub_one_ne (n := n) (neg_mem_exterior hz)
    rw [stripMap_neg hz, mul_neg, Complex.exp_neg] at h2
    rw [approximant, approximant, stripMap_neg hz, mul_neg, Complex.exp_neg]
    have hE := Complex.exp_ne_zero (alpha n * stripMap z)
    generalize Complex.exp (alpha n * stripMap z) = E at *
    have h3 : 1 - E ≠ 0 := fun h => h1 (by linear_combination -h)
    have e : E⁻¹ - 1 = (1 - E) / E := by field_simp
    rw [e]
    field_simp
    ring
  rw [this]; ring

end BeckerSchwarzianConvergence
