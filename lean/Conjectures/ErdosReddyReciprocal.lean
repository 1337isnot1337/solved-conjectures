import Conjectures.ErdosReddyReciprocal.Comparison
import Conjectures.ErdosReddyReciprocal.Upper
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# The exact rate of reciprocal polynomial approximation on the half-line

Let `f(z) = ∑ a k * z ^ k` be entire with `a 0 > 0` and `a k ≥ 0`, and let `log f(r) ~ τ * r ^ ρ` as
`r → ∞`, for fixed `ρ, τ > 0`. Let `error f n` be the infimum, over the real polynomials `P` of
degree at most `n` without zeros on `[0, ∞)`, of `sup_{x ≥ 0} |1 / f x - 1 / P x|`.

* `error_root_limit`: `error f n ^ (1 / n)` tends to `(1 - √(1 - u)) / (1 + √(1 - u))`, where `u` is
  the median of the beta distribution with parameters `ρ, 1 / 2`.
* `complexError_root_limit`: the same limit when `P` may have complex coefficients.
* `erdos_reddy_problem_two`: the answer to Problem 2 of Erdős and Reddy (1976).
* `error_exp_root_limit`: the limit `1 / 3` for the exponential function (Schönhage 1973).
* `error_lt_of_order_lt`, `problem_ten_fails_without_signs`: two readings of their Problem 10.

The proof interpolates at quantiles of an explicit mixture of arcsine measures. The upper bound is
in `ErdosReddyReciprocal.Upper` and the lower bound in `ErdosReddyReciprocal.Lower`.
-/

namespace ErdosReddyReciprocal

open Real Set Filter MeasureTheory
open scoped Topology ENNReal

/-! ### Definitions -/

/-- `u` is the median of the beta distribution with parameters `ρ, 1 / 2`. -/
def IsBetaMedian (ρ u : ℝ) : Prop :=
  u ∈ Ioo (0 : ℝ) 1 ∧
    ∫ t in (0 : ℝ)..u, t ^ (ρ - 1) / √(1 - t) = 1 / 2 * ∫ t in (0 : ℝ)..1, t ^ (ρ - 1) / √(1 - t)

/-- The limiting root in terms of the median. -/
noncomputable def rate (u : ℝ) : ℝ := (1 - √(1 - u)) / (1 + √(1 - u))

/-- The best uniform error on `[0, ∞)` for the reciprocal of `f` by reciprocals of real polynomials
of degree at most `n` without zeros on `[0, ∞)`. The value of `f` at a point of the ray is read as a
real number. -/
noncomputable def error (f : ℂ → ℂ) (n : ℕ) : ℝ≥0∞ :=
  ⨅ P : {P : Polynomial ℝ // P.natDegree ≤ n ∧ ∀ x : ℝ, 0 ≤ x → P.eval x ≠ 0},
    ⨆ x : {x : ℝ // 0 ≤ x}, ENNReal.ofReal |1 / (f x.1).re - 1 / P.1.eval x.1|

/-- The best uniform error on `[0, ∞)` when the denominators may have complex coefficients. -/
noncomputable def complexError (f : ℂ → ℂ) (n : ℕ) : ℝ≥0∞ :=
  ⨅ P : {P : Polynomial ℂ // P.natDegree ≤ n ∧ ∀ x : ℝ, 0 ≤ x → P.eval (x : ℂ) ≠ 0},
    ⨆ x : {x : ℝ // 0 ≤ x}, ENNReal.ofReal ‖1 / f (x.1 : ℂ) - 1 / P.1.eval (x.1 : ℂ)‖

/-- The maximum modulus on the circle of radius `r`. -/
noncomputable def maxModulus (f : ℂ → ℂ) (r : ℝ) : ℝ := ⨆ z : Metric.sphere (0 : ℂ) r, ‖f z‖

/-- Order `ρ` with lower type and type both equal to `τ`, in terms of the maximum modulus. The
limits are taken in the extended reals. -/
structure PerfectlyRegular (f : ℂ → ℂ) (ρ τ : ℝ) : Prop where
  order : limsup (fun r : ℝ => ((log (log (maxModulus f r)) / log r : ℝ) : EReal)) atTop = ρ
  lowerType : liminf (fun r : ℝ => ((log (maxModulus f r) / r ^ ρ : ℝ) : EReal)) atTop = τ
  upperType : limsup (fun r : ℝ => ((log (maxModulus f r) / r ^ ρ : ℝ) : EReal)) atTop = τ

/-! ### The median and the rate -/

variable {ρ τ u : ℝ}

lemma isBetaMedian_iff : IsBetaMedian ρ u ↔ u ∈ Ioo (0 : ℝ) 1 ∧ 2 * beta ρ u = beta ρ 1 := by
  refine and_congr_right fun _ => ?_
  change beta ρ u = 1 / 2 * beta ρ 1 ↔ _
  constructor <;> intro h <;> linarith

/-- The median exists and is unique. -/
theorem existsUnique_isBetaMedian (hρ : 0 < ρ) : ∃! u, IsBetaMedian ρ u := by
  have hB := beta_one_pos hρ
  have hmono := strictMonoOn_beta hρ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨u, hu, hu2⟩ := intermediate_value_Icc zero_le_one (continuousOn_beta hρ)
    (show beta ρ 1 / 2 ∈ Icc (beta ρ 0) (beta ρ 1) by rw [beta_zero]; constructor <;> linarith)
  refine ⟨u, isBetaMedian_iff.2 ⟨⟨hu.1.lt_of_ne ?_, hu.2.lt_of_ne ?_⟩, by rw [hu2]; ring⟩, ?_⟩
  · rintro rfl; rw [beta_zero] at hu2; linarith
  · rintro rfl; linarith
  · intro v hv
    obtain ⟨hv, hv2⟩ := isBetaMedian_iff.1 hv
    exact hmono.injOn ⟨hv.1.le, hv.2.le⟩ hu (by linarith)

lemma rate_eq_exp (hu : u ∈ Ioo (0 : ℝ) 1) : rate u = exp (-ell u) := by
  have h1 := sqrt_one_sub_lt hu.1
  have h2 := sqrt_nonneg (1 - u)
  rw [ell, exp_neg, exp_log (div_pos (by linarith) (by linarith)), inv_div, rate]

theorem rate_mem (hu : u ∈ Ioo (0 : ℝ) 1) : rate u ∈ Ioo (0 : ℝ) 1 := by
  have h1 := sqrt_one_sub_lt hu.1
  have h2 : 0 < √(1 - u) := sqrt_pos.2 (by linarith [hu.2])
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-! ### From error bounds to the infimum -/

lemma error_le {f : ℂ → ℂ} {n : ℕ} {E : ℝ} (h : IsErrorBound (fun x => (f x).re) n E) :
    error f n ≤ ENNReal.ofReal E := by
  obtain ⟨P, hP, h⟩ := h
  exact iInf_le_of_le ⟨P, hP, fun x hx => (h x hx).1⟩
    (iSup_le fun x => ENNReal.ofReal_le_ofReal (h x.1 x.2).2)

lemma le_error {f : ℂ → ℂ} {n : ℕ} {c : ℝ}
    (h : ∀ E, IsErrorBound (fun x => (f x).re) n E → c ≤ E) : ENNReal.ofReal c ≤ error f n := by
  refine le_iInf fun P => ?_
  set S := ⨆ x : {x : ℝ // 0 ≤ x}, ENNReal.ofReal |1 / (f x.1).re - 1 / P.1.eval x.1| with hS
  rcases eq_or_ne S ⊤ with h0 | h0
  · rw [h0]; exact le_top
  · refine ENNReal.ofReal_le_of_le_toReal (h _ ⟨P.1, P.2.1, fun x hx => ⟨P.2.2 x hx, ?_⟩⟩)
    exact (ENNReal.ofReal_le_iff_le_toReal h0).1
      (le_iSup (fun x : {x : ℝ // 0 ≤ x} =>
        ENNReal.ofReal |1 / (f x.1).re - 1 / P.1.eval x.1|) ⟨x, hx⟩)

lemma complexError_le_error {f : ℂ → ℂ} (hf : ∀ x : ℝ, 0 ≤ x → (f x).im = 0) (n : ℕ) :
    complexError f n ≤ error f n := by
  refine le_iInf fun P => iInf_le_of_le ⟨P.1.map Complex.ofRealHom, ?_, fun x hx => ?_⟩
    (iSup_le fun x => le_iSup_of_le x (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  · exact Polynomial.natDegree_map_le.trans P.2.1
  · have : (P.1.map Complex.ofRealHom).eval (x : ℂ) = ((P.1.eval x : ℝ) : ℂ) :=
      Polynomial.eval_map_apply (f := Complex.ofRealHom) (p := P.1) x
    rw [this]; exact_mod_cast P.2.2 x hx
  · have h1 : (P.1.map Complex.ofRealHom).eval (x.1 : ℂ) = ((P.1.eval x.1 : ℝ) : ℂ) :=
      Polynomial.eval_map_apply (f := Complex.ofRealHom) (p := P.1) x.1
    have h2 : f x.1 = (((f x.1).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hf x.1 x.2)
    rw [h1, h2, Complex.ofReal_re, ← norm_eq_abs, ← Complex.norm_real]
    push_cast; rfl

/-- The polynomial of the real parts of the coefficients. -/
noncomputable def rePart (P : Polynomial ℂ) (n : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.C (P.coeff i).re * Polynomial.X ^ i

lemma natDegree_rePart (P : Polynomial ℂ) (n : ℕ) : (rePart P n).natDegree ≤ n :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (Polynomial.natDegree_C_mul_X_pow_le _ i).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))

lemma eval_rePart {P : Polynomial ℂ} {n : ℕ} (hP : P.natDegree ≤ n) (x : ℝ) :
    (rePart P n).eval x = (P.eval (x : ℂ)).re := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), rePart, Polynomial.eval_finsetSum,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_C_mul, Polynomial.eval_pow, Polynomial.eval_X, ← Complex.ofReal_pow,
    Complex.re_mul_ofReal]

/-- The reciprocal estimate at one point for a complex value of the denominator. -/
lemma sub_re_le_of_recip {F E : ℝ} {p : ℂ} (hF : 0 < F) (hp : p ≠ 0)
    (h : ‖1 / (F : ℂ) - 1 / p‖ ≤ E) (hE : E ≤ 1 / (2 * F)) : |F - p.re| ≤ 2 * E * F ^ 2 := by
  have hp' := norm_pos_iff.2 hp
  have hFc : (F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hF.ne'
  have e : 1 / (F : ℂ) - 1 / p = -(F - p) / (F * p) := by field_simp; ring
  have h1 : 1 / F - 1 / ‖p‖ ≤ E := by
    have := norm_sub_norm_le (1 / (F : ℂ)) (1 / p)
    rw [norm_div, norm_div, norm_one, Complex.norm_real, norm_eq_abs, abs_of_pos hF] at this
    exact this.trans h
  have h2 : ‖p‖ ≤ 2 * F := by
    have e2 : 1 / F = 1 / (2 * F) + 1 / (2 * F) := by field_simp; norm_num
    exact (one_div_le_one_div (by positivity) hp').1 (by linarith)
  have hE0 : 0 ≤ E := (norm_nonneg _).trans h
  rw [e, norm_div, norm_neg, norm_mul, Complex.norm_real, norm_eq_abs, abs_of_pos hF,
    div_le_iff₀ (by positivity)] at h
  have h3 : |F - p.re| ≤ ‖(F : ℂ) - p‖ := by
    have := Complex.abs_re_le_norm ((F : ℂ) - p)
    rwa [Complex.sub_re, Complex.ofReal_re] at this
  calc _ ≤ E * (F * ‖p‖) := h3.trans h
    _ ≤ E * (F * (2 * F)) := by gcongr
    _ = _ := by ring

lemma le_complexError {f : ℂ → ℂ} (hf : ∀ x : ℝ, 0 ≤ x → 0 < (f x).re ∧ (f x).im = 0) {n : ℕ}
    {c : ℝ} (h : ∀ E, IsClose (fun x => (f x).re) n E → c ≤ E) :
    ENNReal.ofReal c ≤ complexError f n := by
  refine le_iInf fun P => ?_
  set S := ⨆ x : {x : ℝ // 0 ≤ x},
    ENNReal.ofReal ‖1 / f (x.1 : ℂ) - 1 / P.1.eval (x.1 : ℂ)‖ with hS
  rcases eq_or_ne S ⊤ with h0 | h0
  · rw [h0]; exact le_top
  · refine ENNReal.ofReal_le_of_le_toReal (h _ ⟨ENNReal.toReal_nonneg, rePart P.1 n,
      natDegree_rePart _ _, fun x hx hE => ?_⟩)
    have h1 := (ENNReal.ofReal_le_iff_le_toReal h0).1
      (le_iSup (fun x : {x : ℝ // 0 ≤ x} =>
        ENNReal.ofReal ‖1 / f (x.1 : ℂ) - 1 / P.1.eval (x.1 : ℂ)‖) ⟨x, hx⟩)
    have h2 : f x = (((f x).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using (hf x hx).2)
    simp only at h1
    rw [h2] at h1
    rw [eval_rePart P.2.1]
    exact sub_re_le_of_recip (hf x hx).1 (P.2.2 x hx) h1 hE

/-- Exponential bounds with every exponent close to `-A` give the limit of the roots. -/
lemma tendsto_root {L : ℕ → ℝ≥0∞} {A ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hup : ∀ ε, 0 < ε → ε < ε₀ → ∀ᶠ n : ℕ in atTop, L n ≤ ENNReal.ofReal (exp (n * (-A + 2 * ε))))
    (hlow : ∀ ε, 0 < ε → ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (exp (n * (-A - ε))) ≤ L n) :
    Tendsto (fun n : ℕ => L n ^ (1 / (n : ℝ))) atTop (𝓝 (ENNReal.ofReal (exp (-A)))) := by
  have hroot : ∀ n : ℕ, 0 < n → ∀ c : ℝ,
      ENNReal.ofReal (exp (n * c)) ^ (1 / (n : ℝ)) = ENNReal.ofReal (exp c) := by
    intro n hn c
    have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
    rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul]
    congr 2; field_simp
  have hcont : ∀ k : ℝ, Tendsto (fun ε : ℝ => ENNReal.ofReal (exp (-A + k * ε))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (exp (-A)))) := by
    intro k
    have h : Continuous fun ε : ℝ => ENNReal.ofReal (exp (-A + k * ε)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have := h.tendsto 0
    simp only [mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_order.2 ⟨fun l hl => ?_, fun l hl => ?_⟩
  · obtain ⟨ε, h1, h2⟩ := (((hcont (-1)).eventually (lt_mem_nhds hl)).and
      self_mem_nhdsWithin).exists
    filter_upwards [hlow ε h2, eventually_gt_atTop 0] with n hn hn0
    refine h1.trans_le ?_
    rw [show -A + -1 * ε = -A - ε by ring, ← hroot n hn0]
    exact ENNReal.rpow_le_rpow hn (by positivity)
  · obtain ⟨ε, h1, h2, h3⟩ := (((hcont 2).eventually (gt_mem_nhds hl)).and
      (Ioo_mem_nhdsGT hε₀)).exists
    filter_upwards [hup ε h2 h3, eventually_gt_atTop 0] with n hn hn0
    refine lt_of_le_of_lt ?_ h1
    rw [← hroot n hn0]
    exact ENNReal.rpow_le_rpow hn (by positivity)

/-! ### The main theorem -/

section Main

variable {a : ℕ → ℝ} {f : ℂ → ℂ}

lemma hasSum_real (hf : ∀ z, HasSum (fun k => (a k : ℂ) * z ^ k) (f z)) (x : ℝ) :
    HasSum (fun k => a k * x ^ k) (f x).re ∧ (f x).im = 0 := by
  have h := hf x
  have e : (fun k => (a k : ℂ) * (x : ℂ) ^ k) = fun k => ((a k * x ^ k : ℝ) : ℂ) := by
    funext k; push_cast; rfl
  rw [e] at h
  have h' := Complex.hasSum_re h
  simp only [Complex.ofReal_re] at h'
  refine ⟨h', ?_⟩
  have := Complex.hasSum_im h
  simp only [Complex.ofReal_im] at this
  exact this.unique hasSum_zero

lemma regular (hρ : 0 < ρ) (hτ : 0 < τ) (h0 : 0 < a 0) (ha : ∀ k, 0 ≤ a k)
    (hf : ∀ z, HasSum (fun k => (a k : ℂ) * z ^ k) (f z))
    (hg : Tendsto (fun r : ℝ => log (f r).re / r ^ ρ) atTop (𝓝 τ)) :
    Regular ρ τ a fun x => (f x).re :=
  ⟨hρ, hτ, h0, ha, fun x => (hasSum_real hf x).1, hg⟩

/-- **The exact rate.** Let `f(z) = ∑ a k * z ^ k` be entire with `a 0 > 0` and `a k ≥ 0` for every
`k`, and let `log f(r) / r ^ ρ → τ` with `ρ, τ > 0`. If `u` is the median of the beta distribution
with parameters `ρ, 1 / 2`, then the `n`th root of the best reciprocal error of degree `n` tends to
`(1 - √(1 - u)) / (1 + √(1 - u))`. -/
theorem error_root_limit (hρ : 0 < ρ) (hτ : 0 < τ) (h0 : 0 < a 0) (ha : ∀ k, 0 ≤ a k)
    (hf : ∀ z, HasSum (fun k => (a k : ℂ) * z ^ k) (f z))
    (hg : Tendsto (fun r : ℝ => log (f r).re / r ^ ρ) atTop (𝓝 τ)) (hu : IsBetaMedian ρ u) :
    Tendsto (fun n : ℕ => error f n ^ (1 / (n : ℝ))) atTop (𝓝 (ENNReal.ofReal (rate u))) := by
  obtain ⟨hu, hm⟩ := isBetaMedian_iff.1 hu
  have h := regular hρ hτ h0 ha hf hg
  rw [rate_eq_exp hu]
  refine tendsto_root (sub_pos.2 (edge_rpow_lt_ell hρ hu hm)) (fun ε hε hε' => ?_) fun ε hε => ?_
  · filter_upwards [upper h hu hm hε hε'] with n hn using error_le hn
  · filter_upwards [lower h hu hm hε] with n hn
    exact le_error fun E hE => hn E (hE.isClose fun x hx => h.pos hx)

/-- The rate does not change when the denominators may have complex coefficients. -/
theorem complexError_root_limit (hρ : 0 < ρ) (hτ : 0 < τ) (h0 : 0 < a 0) (ha : ∀ k, 0 ≤ a k)
    (hf : ∀ z, HasSum (fun k => (a k : ℂ) * z ^ k) (f z))
    (hg : Tendsto (fun r : ℝ => log (f r).re / r ^ ρ) atTop (𝓝 τ)) (hu : IsBetaMedian ρ u) :
    Tendsto (fun n : ℕ => complexError f n ^ (1 / (n : ℝ))) atTop
      (𝓝 (ENNReal.ofReal (rate u))) := by
  obtain ⟨hu, hm⟩ := isBetaMedian_iff.1 hu
  have h := regular hρ hτ h0 ha hf hg
  rw [rate_eq_exp hu]
  refine tendsto_root (sub_pos.2 (edge_rpow_lt_ell hρ hu hm)) (fun ε hε hε' => ?_) fun ε hε => ?_
  · filter_upwards [upper h hu hm hε hε'] with n hn
    exact (complexError_le_error (fun x _ => (hasSum_real hf x).2) n).trans (error_le hn)
  · filter_upwards [lower h hu hm hε] with n hn
    exact le_complexError (fun x hx => ⟨h.pos hx, (hasSum_real hf x).2⟩) hn

/-! ### The growth hypothesis of Erdős and Reddy -/

/-- Nonnegative coefficients make the maximum modulus equal to the value on the positive ray. -/
theorem maxModulus_eq (ha : ∀ k, 0 ≤ a k) (hf : ∀ z, HasSum (fun k => (a k : ℂ) * z ^ k) (f z))
    {r : ℝ} (hr : 0 ≤ r) : maxModulus f r = (f r).re := by
  have hle : ∀ z : Metric.sphere (0 : ℂ) r, ‖f z‖ ≤ (f r).re := by
    intro z
    have hz : ‖(z : ℂ)‖ = r := by simp
    have h1 : ∀ k, ‖(a k : ℂ) * (z : ℂ) ^ k‖ = a k * r ^ k := fun k => by
      rw [norm_mul, norm_pow, hz, Complex.norm_real, norm_eq_abs, abs_of_nonneg (ha k)]
    have h2 := (hasSum_real hf r).1
    rw [← (hf z).tsum_eq, ← h2.tsum_eq, ← tsum_congr h1]
    exact norm_tsum_le_tsum_norm (by simp only [h1]; exact h2.summable)
  have hmem : (r : ℂ) ∈ Metric.sphere (0 : ℂ) r := by simp [abs_of_nonneg hr]
  have : Nonempty (Metric.sphere (0 : ℂ) r) := ⟨⟨r, hmem⟩⟩
  refine le_antisymm (ciSup_le hle) ?_
  exact (Complex.re_le_norm _).trans
    (le_ciSup (f := fun z : Metric.sphere (0 : ℂ) r => ‖f z‖)
      ⟨(f r).re, by rintro _ ⟨z, rfl⟩; exact hle z⟩ ⟨r, hmem⟩)

/-- The asymptotic of the logarithm of the maximum modulus gives the order and both types. -/
lemma perfectlyRegular_of_tendsto (hτ : 0 < τ)
    (h1 : Tendsto (fun r : ℝ => log (maxModulus f r) / r ^ ρ) atTop (𝓝 τ)) :
    PerfectlyRegular f ρ τ := by
  have h2 := EReal.tendsto_coe.2 h1
  refine ⟨?_, h2.liminf_eq, h2.limsup_eq⟩
  refine Tendsto.limsup_eq (EReal.tendsto_coe.2 ?_)
  have h3 : Tendsto (fun r : ℝ => log (log (maxModulus f r) / r ^ ρ) / log r + ρ) atTop
      (𝓝 (0 + ρ)) :=
    (((continuousAt_log hτ.ne').tendsto.comp h1).div_atTop tendsto_log_atTop).add_const ρ
  rw [zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [h1.eventually (lt_mem_nhds hτ), eventually_gt_atTop 1] with r hr hr1
  have hr0 : 0 < r := by linarith
  have h4 := rpow_pos_of_pos hr0 ρ
  have h5 : 0 < log r := log_pos hr1
  have h6 : 0 < log (maxModulus f r) := by
    by_contra hc
    exact absurd hr (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) h4.le))
  rw [log_div h6.ne' h4.ne', log_rpow hr0]
  field_simp
  ring

/-- For nonnegative coefficients the growth hypothesis of Erdős and Reddy is exactly
`log f(r) ~ τ * r ^ ρ`. In particular the asymptotic gives the order. -/
theorem perfectlyRegular_iff (hτ : 0 < τ) (ha : ∀ k, 0 ≤ a k)
    (hf : ∀ z, HasSum (fun k => (a k : ℂ) * z ^ k) (f z)) :
    PerfectlyRegular f ρ τ ↔ Tendsto (fun r : ℝ => log (f r).re / r ^ ρ) atTop (𝓝 τ) := by
  have hM : ∀ᶠ r : ℝ in atTop, maxModulus f r = (f r).re := by
    filter_upwards [eventually_ge_atTop 0] with r hr using maxModulus_eq ha hf hr
  have e1 : (fun r : ℝ => log (maxModulus f r) / r ^ ρ) =ᶠ[atTop]
      fun r => log (f r).re / r ^ ρ := by
    filter_upwards [hM] with r hr; rw [hr]
  constructor
  · intro h
    have := tendsto_of_liminf_eq_limsup h.lowerType h.upperType
    exact (EReal.tendsto_coe.1 this).congr' e1
  · exact fun h => perfectlyRegular_of_tendsto hτ (h.congr' e1.symm)

end Main

/-- **Problem 2 of Erdős and Reddy (1976).** For every order `ρ` there is `δ > 1`, depending only on
`ρ`, such that for every entire `f(z) = ∑ a k * z ^ k` with all `a k > 0`, of order `ρ` and with
lower type and type equal to a positive finite `τ`, the `n`th root of the best reciprocal error of
degree `n` tends to `1 / δ`. -/
theorem erdos_reddy_problem_two (hρ : 0 < ρ) :
    ∃ δ : ℝ, 1 < δ ∧ ∀ (τ : ℝ) (a : ℕ → ℝ) (f : ℂ → ℂ), 0 < τ → (∀ k, 0 < a k) →
      (∀ z, HasSum (fun k => (a k : ℂ) * z ^ k) (f z)) → PerfectlyRegular f ρ τ →
      Tendsto (fun n : ℕ => error f n ^ (1 / (n : ℝ))) atTop (𝓝 (ENNReal.ofReal (1 / δ))) := by
  obtain ⟨u, hu, -⟩ := existsUnique_isBetaMedian hρ
  obtain ⟨h1, h2⟩ := rate_mem hu.1
  refine ⟨(rate u)⁻¹, (one_lt_inv₀ h1).2 h2, fun τ a f hτ ha hf hreg => ?_⟩
  rw [one_div, inv_inv]
  exact error_root_limit hρ hτ (ha 0) (fun k => (ha k).le) hf
    ((perfectlyRegular_iff hτ (fun k => (ha k).le) hf).1 hreg) hu

/-! ### Orders one and one half -/

/-- For order one the median is `3 / 4`. -/
theorem isBetaMedian_one : IsBetaMedian 1 (3 / 4) := by
  have key : ∀ v ∈ Icc (0 : ℝ) 1, beta 1 v = 2 - 2 * √(1 - v) := by
    intro v hv
    have := integral_eq_of_hasDerivAt_off_countable_of_le (fun t : ℝ => -(2 * √(1 - t)))
      (betaWeight 1) hv.1 countable_empty
      (by fun_prop) (fun t ht => ?_)
      ((intervalIntegrable_betaWeight one_pos).mono_set (by
        rw [uIcc_of_le hv.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hv.2))
    · rw [beta, this]; simp; ring
    · have h1 : 0 < 1 - t := by linarith [ht.1.2, hv.2]
      refine ((((hasDerivAt_id t).const_sub 1).sqrt h1.ne').const_mul 2).neg.congr_deriv ?_
      have := (sqrt_pos.2 h1).ne'
      rw [betaWeight, sub_self, rpow_zero]
      simp only [id]
      field_simp
  refine isBetaMedian_iff.2 ⟨by norm_num, ?_⟩
  have h4 : √(1 - 3 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 - 3 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [key _ (by norm_num), key _ (by norm_num), h4]
  norm_num

/-- For order one the limit is `1 / 3`. -/
theorem rate_three_quarters : rate (3 / 4) = 1 / 3 := by
  have h4 : √(1 - 3 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 - 3 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [rate, h4]; norm_num

/-- For order `1 / 2` the median is `1 / 2`. -/
theorem isBetaMedian_half : IsBetaMedian (1 / 2) (1 / 2) := by
  refine isBetaMedian_iff.2 ⟨by norm_num, ?_⟩
  have hint := intervalIntegrable_betaWeight (ρ := 1 / 2) (by norm_num)
  have hsymm : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
      betaWeight (1 / 2) (1 - t) = betaWeight (1 / 2) t := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    have h : ∀ s : ℝ, 0 ≤ s → s ^ ((1 / 2 : ℝ) - 1) = (√s)⁻¹ := fun s hs => by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, rpow_neg hs, ← sqrt_eq_rpow]
    rw [betaWeight, betaWeight, h t ht.1, h (1 - t) (by linarith [ht.2]), sub_sub_cancel,
      div_eq_mul_inv, div_eq_mul_inv, mul_comm]
  have h1 := intervalIntegral.integral_congr (μ := volume) hsymm
  rw [intervalIntegral.integral_comp_sub_left] at h1
  norm_num at h1
  have hu : ∀ v ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (betaWeight (1 / 2)) volume v w := fun v hv w hw =>
    hint.mono_set (by rw [uIcc_of_le (zero_le_one' ℝ)]; exact uIcc_subset_Icc hv hw)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hu 0 (by norm_num) (1 / 2) (by norm_num)) (hu (1 / 2) (by norm_num) 1 (by norm_num))
  unfold beta
  rw [← h2, h1]; ring

/-- For order `1 / 2` the limit is `3 - 2 * √2`. -/
theorem rate_half : rate (1 / 2) = 3 - 2 * √2 := by
  have h2 : (0 : ℝ) < √2 := sqrt_pos.2 two_pos
  have hsq : √2 ^ 2 = 2 := sq_sqrt two_pos.le
  have h4 : √(1 - 1 / 2 : ℝ) = √2 / 2 := by
    rw [show (1 - 1 / 2 : ℝ) = (√2 / 2) ^ 2 by rw [div_pow, hsq]; norm_num,
      sqrt_sq (by positivity)]
  rw [rate, h4, div_eq_iff (by positivity)]
  linear_combination hsq

/-- Schönhage's theorem (1973): for the exponential function the limit is `1 / 3`. -/
theorem error_exp_root_limit :
    Tendsto (fun n : ℕ => error Complex.exp n ^ (1 / (n : ℝ))) atTop
      (𝓝 (ENNReal.ofReal (1 / 3))) := by
  rw [← rate_three_quarters]
  refine error_root_limit (ρ := 1) (τ := 1) (a := fun k => 1 / (k.factorial : ℝ)) one_pos one_pos
    (by simp) (fun k => by positivity) hasSum_exp ?_ isBetaMedian_one
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [Complex.exp_ofReal_re, log_exp, rpow_one, div_self hr.ne']

/-! ### Problem 10 -/

lemma rate_strictMono {v : ℝ} (h : u < v) (hv : v < 1) : rate u < rate v := by
  have h1 : √(1 - v) < √(1 - u) := sqrt_lt_sqrt (by linarith) (by linarith)
  have h2 := sqrt_nonneg (1 - v)
  rw [rate, rate, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Problem 10 for nonnegative Taylor coefficients: a larger order gives a larger error for all
large degrees. The types may differ. -/
theorem error_lt_of_order_lt {ρ ρ' τ τ' : ℝ} {a b : ℕ → ℝ} {f g : ℂ → ℂ} (hρ : 0 < ρ) (h : ρ < ρ')
    (hτ : 0 < τ) (hτ' : 0 < τ') (ha0 : 0 < a 0) (ha : ∀ k, 0 ≤ a k)
    (hf : ∀ z, HasSum (fun k => (a k : ℂ) * z ^ k) (f z)) (hfg : PerfectlyRegular f ρ τ)
    (hb0 : 0 < b 0) (hb : ∀ k, 0 ≤ b k)
    (hg : ∀ z, HasSum (fun k => (b k : ℂ) * z ^ k) (g z)) (hgg : PerfectlyRegular g ρ' τ') :
    ∀ᶠ n : ℕ in atTop, error f n < error g n := by
  have hρ' := hρ.trans h
  obtain ⟨u, hu, -⟩ := existsUnique_isBetaMedian hρ
  obtain ⟨v, hv, -⟩ := existsUnique_isBetaMedian hρ'
  have huv := median_lt hρ h hu.1 (isBetaMedian_iff.1 hu).2 hv.1 (isBetaMedian_iff.1 hv).2
  have h1 := error_root_limit hρ hτ ha0 ha hf ((perfectlyRegular_iff hτ ha hf).1 hfg) hu
  have h2 := error_root_limit hρ' hτ' hb0 hb hg ((perfectlyRegular_iff hτ' hb hg).1 hgg) hv
  have h3 : ENNReal.ofReal (rate u) < ENNReal.ofReal (rate v) :=
    (ENNReal.ofReal_lt_ofReal_iff (rate_mem hv.1).1).2 (rate_strictMono huv hv.1.2)
  filter_upwards [h1.eventually_lt h2 h3, eventually_gt_atTop 0] with n hn hn0
  exact (ENNReal.rpow_lt_rpow_iff (by positivity)).1 hn

/-- The first function of the comparison: `2 + z + sin z / 2`. -/
noncomputable def oscillating (z : ℂ) : ℂ := 2 + z + Complex.sin z / 2

/-- The second function of the comparison: `exp (z ^ 2 + z)`. -/
noncomputable def expSquare (z : ℂ) : ℂ := Complex.exp (z ^ 2 + z)

lemma oscillating_ofReal (x : ℝ) : oscillating x = ((2 + x + sin x / 2 : ℝ) : ℂ) := by
  rw [oscillating]; push_cast; rfl

lemma norm_sin_le (z : ℂ) : ‖Complex.sin z‖ ≤ exp ‖z‖ := by
  have h1 : ∀ w : ℂ, ‖w‖ = ‖z‖ → ‖Complex.exp w‖ ≤ exp ‖z‖ := fun w hw => by
    rw [Complex.norm_exp, exp_le_exp, ← hw]; exact Complex.re_le_norm w
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  have h2 := norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
  have h3 := h1 (-z * Complex.I) (by simp)
  have h4 := h1 (z * Complex.I) (by simp)
  linarith

lemma oscillating_regular : PerfectlyRegular oscillating 1 1 := by
  refine perfectlyRegular_of_tendsto one_pos ?_
  have hup : ∀ r : ℝ, 0 ≤ r → ∀ z : Metric.sphere (0 : ℂ) r, ‖oscillating z‖ ≤ 4 * exp r := by
    intro r hr z
    have hz : ‖(z : ℂ)‖ = r := by simp
    have h1 := norm_sin_le (z : ℂ)
    have h2 := norm_add₃_le (a := (2 : ℂ)) (b := (z : ℂ)) (c := Complex.sin z / 2)
    rw [norm_div, Complex.norm_two] at h2
    rw [hz] at h1 h2
    have h3 := add_one_le_exp r
    rw [oscillating]
    linarith
  have hlow : ∀ r : ℝ, 1 ≤ r → exp r / 8 ≤ maxModulus oscillating r := by
    intro r hr
    have hmem : (r * Complex.I : ℂ) ∈ Metric.sphere (0 : ℂ) r := by
      simp [abs_of_nonneg (zero_le_one.trans hr)]
    refine le_trans ?_ (le_ciSup (f := fun z : Metric.sphere (0 : ℂ) r => ‖oscillating z‖)
      ⟨4 * exp r, by rintro _ ⟨z, rfl⟩; exact hup r (zero_le_one.trans hr) z⟩ ⟨_, hmem⟩)
    have h1 : (oscillating (r * Complex.I)).im = r + sinh r / 2 := by
      rw [oscillating, Complex.sin_mul_I]
      simp [Complex.sinh_ofReal_re]
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    simp only
    rw [h1, sinh_eq]
    have h2 : exp (-r) ≤ 1 := exp_le_one_iff.2 (by linarith)
    linarith [exp_pos r]
  have hlim : ∀ c : ℝ, Tendsto (fun r : ℝ => 1 + c / r) atTop (𝓝 1) := fun c => by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := c)).div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (-log 8)) (hlim (log 4)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with r hr
    have hr0 : 0 < r := by linarith
    have h1 := log_le_log (by positivity) (hlow r hr)
    rw [log_div (exp_pos r).ne' (by norm_num), log_exp] at h1
    rw [rpow_one, le_div_iff₀ hr0]
    field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 1] with r hr
    have hr0 : 0 < r := by linarith
    have hmem : (r : ℂ) ∈ Metric.sphere (0 : ℂ) r := by simp [abs_of_nonneg hr0.le]
    have : Nonempty (Metric.sphere (0 : ℂ) r) := ⟨⟨r, hmem⟩⟩
    have h1 := log_le_log ((by positivity : 0 < exp r / 8).trans_le (hlow r hr))
      (ciSup_le (hup r hr0.le))
    rw [log_mul (by norm_num) (exp_pos r).ne', log_exp] at h1
    rw [rpow_one, div_le_iff₀ hr0]
    field_simp
    exact h1.trans (by linarith)

lemma expSquare_growth :
    Tendsto (fun r : ℝ => log (expSquare r).re / r ^ (2 : ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun r : ℝ => 1 + 1 / r) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have e : expSquare r = ((exp (r ^ 2 + r) : ℝ) : ℂ) := by rw [expSquare]; push_cast; rfl
  rw [e, Complex.ofReal_re, log_exp, rpow_two]
  field_simp

lemma le_error_oscillating {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal (1 / (4 * (3 + π * (n + 1 + 1 / 2)) ^ 2)) ≤ error oscillating n := by
  have h1 : (fun x : ℝ => (oscillating x).re) = fun x => 2 + x + sin x / 2 := by
    funext x; rw [oscillating_ofReal, Complex.ofReal_re]
  refine le_error fun E hE => ?_
  rw [h1] at hE
  exact le_of_isClose_sin hn (hE.isClose fun x hx => by linarith [neg_one_le_sin x])

/-- Problem 10 fails when only the growth of the maximum modulus and positivity on the ray are
assumed. The entire functions `2 + z + sin z / 2` and `exp (z ^ 2 + z)` are positive on the ray and
have orders one and two, with both types equal to one. For all large degrees the reciprocal error of
the second is smaller. -/
theorem problem_ten_fails_without_signs :
    Differentiable ℂ oscillating ∧ Differentiable ℂ expSquare ∧
    (∀ x : ℝ, 0 ≤ x → 0 < (oscillating x).re ∧ (oscillating x).im = 0) ∧
    (∀ x : ℝ, 0 ≤ x → 0 < (expSquare x).re ∧ (expSquare x).im = 0) ∧
    PerfectlyRegular oscillating 1 1 ∧ PerfectlyRegular expSquare 2 1 ∧
    ∀ᶠ n : ℕ in atTop, error expSquare n < error oscillating n := by
  refine ⟨?_, ?_, fun x hx => ?_, fun x _ => ?_, oscillating_regular,
    (perfectlyRegular_iff one_pos expCoeff_nonneg hasSum_exp_sq_add).2 expSquare_growth, ?_⟩
  · unfold oscillating; fun_prop
  · unfold expSquare; fun_prop
  · rw [oscillating_ofReal, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by linarith [neg_one_le_sin x], rfl⟩
  · have e : expSquare x = ((exp (x ^ 2 + x) : ℝ) : ℂ) := by rw [expSquare]; push_cast; rfl
    rw [e, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨exp_pos _, rfl⟩
  · obtain ⟨u, hu, -⟩ := existsUnique_isBetaMedian (ρ := 2) two_pos
    obtain ⟨hr0, hr1⟩ := rate_mem hu.1
    obtain ⟨q, hq1, hq2⟩ := exists_between hr1
    have hq0 := hr0.trans hq1
    have h1 := error_root_limit (ρ := 2) two_pos one_pos (by rw [expCoeff_zero]; exact one_pos)
      expCoeff_nonneg hasSum_exp_sq_add expSquare_growth hu
    have h2 := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hq0.le hq2).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 676 by norm_num))
    filter_upwards [h1.eventually (gt_mem_nhds
      ((ENNReal.ofReal_lt_ofReal_iff hq0).2 hq1)), h2, eventually_ge_atTop 1] with n hn hn2 hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h3 : error expSquare n < ENNReal.ofReal (q ^ n) := by
      have h4 := ENNReal.rpow_lt_rpow hn hn0
      rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hn0.ne', ENNReal.rpow_one,
        ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hq0.le] at h4
    refine h3.trans_le (le_trans (ENNReal.ofReal_le_ofReal ?_) (le_error_oscillating hn1))
    have h5 : 3 + π * ((n : ℝ) + 1 + 1 / 2) ≤ 13 * n := by
      have := mul_le_mul_of_nonneg_right pi_le_four (show (0 : ℝ) ≤ n + 1 + 1 / 2 by positivity)
      linarith
    have h6 : (3 + π * ((n : ℝ) + 1 + 1 / 2)) ^ 2 ≤ (13 * n) ^ 2 :=
      pow_le_pow_left₀ (by have := pi_pos; positivity) h5 2
    rw [le_div_iff₀ (by have := pi_pos; positivity)]
    have h7 : 0 < q ^ n := pow_pos hq0 n
    nlinarith [mul_le_mul_of_nonneg_left h6 h7.le]

/-! ### The error as a real number -/

/-- The best error read as a real number is the infimum of the uniform error bounds. -/
lemma toReal_error (f : ℂ → ℂ) (n : ℕ) :
    (error f n).toReal = sInf {E : ℝ | IsErrorBound (fun x => (f x).re) n E} := by
  have hbdd : BddBelow {E : ℝ | IsErrorBound (fun x => (f x).re) n E} :=
    ⟨0, fun E ⟨_, _, h⟩ => (abs_nonneg _).trans (h 0 le_rfl).2⟩
  have h1 : ENNReal.ofReal (sInf {E : ℝ | IsErrorBound (fun x => (f x).re) n E}) ≤ error f n :=
    le_error fun E hE => csInf_le hbdd hE
  have h0 : 0 ≤ sInf {E : ℝ | IsErrorBound (fun x => (f x).re) n E} :=
    Real.sInf_nonneg fun E ⟨_, _, h⟩ => (abs_nonneg _).trans (h 0 le_rfl).2
  rcases eq_empty_or_nonempty {E : ℝ | IsErrorBound (fun x => (f x).re) n E} with he | ⟨E₀, hE₀⟩
  · have : error f n = ⊤ := by
      by_contra h
      have h2 : ENNReal.ofReal ((error f n).toReal + 1) ≤ error f n :=
        le_error fun E hE => absurd
          (show E ∈ {E : ℝ | IsErrorBound (fun x => (f x).re) n E} from hE)
          (by rw [he]; exact notMem_empty E)
      have h3 := (ENNReal.ofReal_le_iff_le_toReal h).1 h2
      linarith
    rw [he, this, ENNReal.toReal_top, Real.sInf_empty]
  · have hfin : error f n ≠ ⊤ := ((error_le hE₀).trans_lt ENNReal.ofReal_lt_top).ne
    refine le_antisymm (le_csInf ⟨E₀, hE₀⟩ fun E hE => ?_)
      ((ENNReal.ofReal_le_iff_le_toReal hfin).1 h1)
    have hE0 : 0 ≤ E := by
      obtain ⟨_, _, h⟩ := hE
      exact (abs_nonneg _).trans (h 0 le_rfl).2
    exact ENNReal.toReal_le_of_le_ofReal hE0 (error_le hE)

/-- The exact rate for the error read as a real number. -/
theorem sInf_error_root_limit {a : ℕ → ℝ} {f : ℂ → ℂ} (hρ : 0 < ρ) (hτ : 0 < τ) (h0 : 0 < a 0)
    (ha : ∀ k, 0 ≤ a k) (hf : ∀ z, HasSum (fun k => (a k : ℂ) * z ^ k) (f z))
    (hg : Tendsto (fun r : ℝ => log (f r).re / r ^ ρ) atTop (𝓝 τ)) (hu : IsBetaMedian ρ u) :
    Tendsto (fun n : ℕ => sInf {E : ℝ | IsErrorBound (fun x => (f x).re) n E} ^ (1 / (n : ℝ)))
      atTop (𝓝 (rate u)) := by
  have h := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
    (error_root_limit hρ hτ h0 ha hf hg hu)
  rw [ENNReal.toReal_ofReal (rate_mem hu.1).1.le] at h
  refine h.congr fun n => ?_
  rw [Function.comp_apply, ← ENNReal.toReal_rpow, toReal_error]

/-- The first function of the comparison is strictly increasing on the real line. -/
theorem strictMono_oscillating : StrictMono fun x : ℝ => (oscillating x).re := by
  have e : (fun x : ℝ => (oscillating x).re) = fun x => 2 + x + sin x / 2 := by
    funext x; rw [oscillating_ofReal, Complex.ofReal_re]
  rw [e]
  refine strictMono_of_deriv_pos fun x => ?_
  have h : HasDerivAt (fun x => 2 + x + sin x / 2) (1 + cos x / 2) x :=
    ((hasDerivAt_id x).const_add 2).add ((hasDerivAt_sin x).div_const 2)
  rw [h.deriv]
  linarith [neg_one_le_cos x]

/-- The second function of the comparison is strictly increasing on the ray. -/
theorem strictMonoOn_expSquare : StrictMonoOn (fun x : ℝ => (expSquare x).re) (Ici 0) := by
  intro x hx y _ hxy
  have e : ∀ t : ℝ, (expSquare t).re = exp (t ^ 2 + t) := fun t => by
    have : expSquare t = ((exp (t ^ 2 + t) : ℝ) : ℂ) := by rw [expSquare]; push_cast; rfl
    rw [this, Complex.ofReal_re]
  simp only [e]
  have hx' : 0 ≤ x := hx
  exact exp_lt_exp.2 (by nlinarith)

end ErdosReddyReciprocal
