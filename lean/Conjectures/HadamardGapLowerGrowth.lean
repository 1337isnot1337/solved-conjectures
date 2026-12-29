import Conjectures.HadamardGapDeficiency
import Conjectures.HadamardGapLowerGrowth.Density
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The lower radial growth of Hadamard gap series

Let `f(z) = ∑ a_k z^{n_k}` converge in the unit disc, with `n_0 ≥ 1` and `n_{k+1} ≥ q n_k` for some
`q > 1`, and let `m₀(r) = max_k |a_k| r^{n_k}` be the largest modulus of a term. Gnuschke and
Pommerenke asked (Problem 5.67 of Hayman and Lingham) whether the set of all `θ` with
`liminf_{r → 1} |f(r e^{iθ})| / m₀(r) > 0` always has measure 0 if `m₀(r) → ∞`. This file proves
that it does.

* `liminf_eq_zero`: if `m₀(r) → ∞`, then the lower limit is 0 for almost every `θ`.
* `ae_frequently_lt`: the same statement without lower limits.
* `exceptional_set_null`: the set of the problem has measure 0.
* `liminf_eq_zero_const_add`: the theorem for a series with a constant term.
* `tendsto_maxTerm_iff`: `m₀(r) → ∞` exactly if the coefficients are unbounded.
* `doubling_iff`: `m₀((1 + r) / 2) / m₀(r)` is bounded near 1 exactly if `n_{ν(r)} log (1 / r)` is
  bounded near 1, where `ν(r)` is the last index of a term of largest modulus.
* `Example.tendsto_ratio`: for `∑_{k ≥ 1} k z^{2^k}` the ratio tends to infinity on the radius
  `θ = 0`, so exceptional radii exist.

The submodules use the coordinate `x = -log r`. `lemma_one` and `lemma_two` are the two lemmas of
the written proof, `ae_not_tendsto` is the result of its Section 2, and `no_resc` is the
contradiction of its Section 3.
-/

open MeasureTheory Real Complex Filter Topology Finset
open HadamardGapDeficiency (IsGapSeries)
open scoped ENNReal

namespace HadamardGapLowerGrowth

/-! ### Definitions -/

/-- `m₀(r) = max_k |a_k| r^{n_k}`. The supremum is a maximum for `0 < r < 1` if the series converges
in the disc, see `exists_maxTerm`. -/
noncomputable def maxTerm (a : ℕ → ℂ) (n : ℕ → ℕ) (r : ℝ) : ℝ := ⨆ k, ‖a k‖ * r ^ n k

/-- `liminf_{r → 1} |f(r e^{iθ})| / m₀(r)`, as an element of `[0, ∞]`. -/
noncomputable def lowerLimit (f : ℂ → ℂ) (a : ℕ → ℂ) (n : ℕ → ℕ) (θ : ℝ) : ℝ≥0∞ :=
  liminf (fun r : ℝ => ENNReal.ofReal (‖f (r * cexp (θ * I))‖ / maxTerm a n r)) (𝓝[<] 1)

/-- `ν(r)`, the last index of a term of largest modulus. -/
noncomputable def lastMax (a : ℕ → ℂ) (n : ℕ → ℕ) (r : ℝ) : ℕ :=
  sSup {k | ‖a k‖ * r ^ n k = maxTerm a n r}

variable {q : ℝ} {n : ℕ → ℕ} {a : ℕ → ℂ} {f : ℂ → ℂ}

/-! ### The largest term -/

lemma ev_Ioo : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Set.Ioo (1 / 2 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)

lemma summable_term_norm (hf : IsGapSeries q n a f) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Summable fun k => ‖a k‖ * r ^ n k := by
  refine (hf.summable_cr hr).congr fun k => ?_
  rw [IsGapSeries.cr, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]

lemma term_le_maxTerm (hf : IsGapSeries q n a f) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    ‖a k‖ * r ^ n k ≤ maxTerm a n r :=
  le_ciSup (f := fun k => ‖a k‖ * r ^ n k)
    (summable_term_norm hf hr).tendsto_atTop_zero.bddAbove_range k

lemma maxTerm_exp (a : ℕ → ℂ) (n : ℕ → ℕ) (x : ℝ) :
    maxTerm a n (rexp (-x)) = mu a (fun k => (n k : ℝ)) x := by
  refine iSup_congr fun k => ?_
  rw [c, ← Real.exp_nat_mul]; congr 2; ring

lemma tendsto_exp_neg : Tendsto (fun x : ℝ => rexp (-x)) (𝓝[>] 0) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun x : ℝ => rexp (-x)) (𝓝 0) (𝓝 (rexp (-0))) := by
      exact (by fun_prop : Continuous fun x : ℝ => rexp (-x)).tendsto 0
    rw [neg_zero, Real.exp_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact Real.exp_lt_one_iff.2 (neg_neg_of_pos hx)

/-- The hypotheses of the theorem in logarithmic coordinates. -/
lemma core (hq : 1 < q) (hf : IsGapSeries q n a f)
    (hm : Tendsto (maxTerm a n) (𝓝[<] 1) atTop) : Core q (fun k => (n k : ℝ)) a where
  freq := ⟨hq, by exact_mod_cast hf.pos, hf.gap⟩
  summ x hx := by
    refine (summable_term_norm hf (r := rexp (-x))
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (neg_neg_of_pos hx)⟩).congr fun k => ?_
    rw [c, ← Real.exp_nat_mul]; congr 2; ring
  unb := (hm.comp tendsto_exp_neg).congr fun x => maxTerm_exp a n x

/-- The supremum in the definition of `m₀(r)` is a maximum. -/
theorem exists_maxTerm (hq : 1 < q) (hf : IsGapSeries q n a f)
    (hm : Tendsto (maxTerm a n) (𝓝[<] 1) atTop) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ k, ‖a k‖ * r ^ n k = maxTerm a n r := by
  obtain ⟨k, hk⟩ := (core hq hf hm).exists_max (neg_pos.2 (Real.log_neg hr.1 hr.2))
  refine ⟨k, ?_⟩
  rw [← maxTerm_exp, c, neg_neg, Real.exp_log hr.1] at hk
  rw [← hk, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hr.1]

lemma maxTerm_pos (hq : 1 < q) (hf : IsGapSeries q n a f)
    (hm : Tendsto (maxTerm a n) (𝓝[<] 1) atTop) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    0 < maxTerm a n r := by
  have := (core hq hf hm).mu_pos (neg_pos.2 (Real.log_neg hr.1 hr.2))
  rwa [← maxTerm_exp, neg_neg, Real.exp_log hr.1] at this

lemma norm_f_eq (hf : IsGapSeries q n a f) {x : ℝ} (hx : 0 < x) (θ : ℝ) :
    f (rexp (-x) * cexp (θ * I)) = F a (fun k => (n k : ℝ)) x θ := by
  have hz : (rexp (-x) : ℂ) * cexp (θ * I) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.2 (neg_neg_of_pos hx)
  rw [← (hf.hasSum _ hz).tsum_eq, F, G]
  refine tsum_congr fun k => ?_
  rw [coef, ex, mul_assoc, mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul,
    ← Complex.exp_nat_mul]
  congr 3
  · congr 1; ring
  · push_cast; ring

/-- Values below every `ε > 0` arbitrarily close to 1 give the lower limit 0. -/
lemma liminf_ofReal_eq_zero {g : ℝ → ℝ} (h : ∀ ε > 0, ∃ᶠ r in 𝓝[<] 1, g r ≤ ε) :
    liminf (fun r => ENNReal.ofReal (g r)) (𝓝[<] 1) = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  rw [zero_add]
  refine liminf_le_of_frequently_le' ((h ε hε).mono fun r hr => ?_)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hr

/-! ### The theorem -/

/-- **Theorem**, in terms of values: for almost every `θ` and every `ε > 0` there are `r`
arbitrarily close to 1 with `|f(r e^{iθ})| < ε m₀(r)`. -/
theorem ae_frequently_lt (hq : 1 < q) (hf : IsGapSeries q n a f)
    (hm : Tendsto (maxTerm a n) (𝓝[<] 1) atTop) :
    ∀ᵐ θ : ℝ, ∀ ε > 0, ∃ᶠ r : ℝ in 𝓝[<] 1, ‖f (r * cexp (θ * I))‖ < ε * maxTerm a n r := by
  have H := core hq hf hm
  filter_upwards [ae_frequently_small hq H] with θ hθ ε hε
  refine tendsto_exp_neg.frequently (((hθ ε hε).and_eventually self_mem_nhdsWithin).mono
    fun x hx => ?_)
  have h1 := hx.1
  rwa [Z, div_lt_iff₀ (H.mu_pos hx.2), ← maxTerm_exp, ← norm_f_eq hf hx.2] at h1

/-- **Theorem.** If `m₀(r) → ∞` as `r → 1`, then `liminf_{r → 1} |f(r e^{iθ})| / m₀(r) = 0` for
almost every `θ`. -/
theorem liminf_eq_zero (hq : 1 < q) (hf : IsGapSeries q n a f)
    (hm : Tendsto (maxTerm a n) (𝓝[<] 1) atTop) : ∀ᵐ θ : ℝ, lowerLimit f a n θ = 0 := by
  filter_upwards [ae_frequently_lt hq hf hm] with θ hθ
  exact liminf_ofReal_eq_zero fun ε hε => ((hθ ε hε).and_eventually ev_Ioo).mono fun r hr => by
    rw [div_le_iff₀ (maxTerm_pos hq hf hm ⟨by linarith [hr.2.1], hr.2.2⟩)]; exact hr.1.le

/-- The set of Problem 5.67, on which the lower limit is positive, has measure 0. -/
theorem exceptional_set_null (hq : 1 < q) (hf : IsGapSeries q n a f)
    (hm : Tendsto (maxTerm a n) (𝓝[<] 1) atTop) :
    volume {θ ∈ Set.Ico 0 (2 * π) | 0 < lowerLimit f a n θ} = 0 := by
  refine measure_mono_null (fun θ hθ => ?_) (ae_iff.1 (liminf_eq_zero hq hf hm))
  exact hθ.2.ne'

/-! ### The remarks -/

/-- The theorem for the series `w + f(z)` with a constant term `w`, whose largest term has the
modulus `max(|w|, m₀(r))`. -/
theorem liminf_eq_zero_const_add (hq : 1 < q) (hf : IsGapSeries q n a f)
    (hm : Tendsto (maxTerm a n) (𝓝[<] 1) atTop) (w : ℂ) :
    ∀ᵐ θ : ℝ, liminf (fun r : ℝ => ENNReal.ofReal
      (‖w + f (r * cexp (θ * I))‖ / max ‖w‖ (maxTerm a n r))) (𝓝[<] 1) = 0 := by
  filter_upwards [ae_frequently_lt hq hf hm] with θ hθ
  refine liminf_ofReal_eq_zero fun ε hε => ?_
  refine ((hθ (ε / 2) (by positivity)).and_eventually
    (ev_Ioo.and (hm.eventually_ge_atTop (2 * ‖w‖ / ε)))).mono fun r hr => ?_
  obtain ⟨h1, h2, h3⟩ := hr
  have h0 := maxTerm_pos hq hf hm (r := r) ⟨by linarith [h2.1], h2.2⟩
  rw [div_le_iff₀ (h0.trans_le (le_max_right _ _))]
  rw [div_le_iff₀ hε] at h3
  calc _ ≤ ‖w‖ + ‖f (r * cexp (θ * I))‖ := norm_add_le _ _
    _ ≤ ε * maxTerm a n r := by linarith
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- The hypothesis of the theorem means that the coefficients are unbounded. -/
theorem tendsto_maxTerm_iff (hf : IsGapSeries q n a f) :
    Tendsto (maxTerm a n) (𝓝[<] 1) atTop ↔ ¬ BddAbove (Set.range fun k => ‖a k‖) := by
  constructor
  · rintro hm ⟨M, hM⟩
    obtain ⟨r, h1, h2⟩ := ((hm.eventually_gt_atTop M).and ev_Ioo).exists
    refine absurd h1 (not_lt.2 (ciSup_le fun k => ?_))
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (by linarith [h2.1]) h2.2.le)).trans (hM ⟨k, rfl⟩)
  · intro h
    rw [tendsto_atTop]
    intro M
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := not_bddAbove_iff.1 h M
    have ht : Tendsto (fun r : ℝ => ‖a k‖ * r ^ n k) (𝓝[<] 1) (𝓝 (‖a k‖ * 1 ^ n k)) :=
      ((by fun_prop : Continuous fun r : ℝ => ‖a k‖ * r ^ n k).tendsto 1).mono_left
        nhdsWithin_le_nhds
    rw [one_pow, mul_one] at ht
    filter_upwards [ht.eventually_const_lt hk, ev_Ioo] with r h1 h2
    exact h1.le.trans (term_le_maxTerm hf ⟨by linarith [h2.1], h2.2⟩ k)

/-- `ν(r)` is the index of a term of largest modulus, and every later term is smaller. -/
theorem lastMax_spec (hq : 1 < q) (hf : IsGapSeries q n a f)
    (hm : Tendsto (maxTerm a n) (𝓝[<] 1) atTop) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ‖a (lastMax a n r)‖ * r ^ n (lastMax a n r) = maxTerm a n r ∧
      ∀ k, lastMax a n r < k → ‖a k‖ * r ^ n k < maxTerm a n r := by
  have hb : BddAbove {k | ‖a k‖ * r ^ n k = maxTerm a n r} := by
    obtain ⟨K, hK⟩ := eventually_atTop.1 ((summable_term_norm hf hr).tendsto_atTop_zero
      |>.eventually_lt_const (maxTerm_pos hq hf hm hr))
    exact ⟨K, fun k hk => not_lt.1 fun h => (hK k h.le).ne hk⟩
  refine ⟨Nat.sSup_mem (exists_maxTerm hq hf hm hr) hb, fun k hk => ?_⟩
  exact lt_of_le_of_ne (term_le_maxTerm hf hr k) fun h => absurd (le_csSup hb h) (not_le.2 hk)

/-- The condition of Gnuschke and Pommerenke, that `m₀((1 + r) / 2) / m₀(r)` is bounded, means that
`n_{ν(r)} log (1 / r)` is bounded as `r → 1`. -/
theorem doubling_iff (hq : 1 < q) (hf : IsGapSeries q n a f)
    (hm : Tendsto (maxTerm a n) (𝓝[<] 1) atTop) :
    (∃ C, ∀ᶠ r : ℝ in 𝓝[<] 1, maxTerm a n ((1 + r) / 2) / maxTerm a n r ≤ C) ↔
      ∃ C, ∀ᶠ r : ℝ in 𝓝[<] 1, n (lastMax a n r) * Real.log (1 / r) ≤ C := by
  -- `log (1 / r)` is comparable to `1 - r`
  have hlog : ∀ r ∈ Set.Ioo (1 / 2 : ℝ) 1, Real.log (1 / r) ≤ 2 * (1 - r) := fun r hr => by
    have h0 : 0 < r := by linarith [hr.1]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ h0]
    nlinarith [hr.1, hr.2]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨4 * Real.log (max C 1), ?_⟩
    filter_upwards [hC, ev_Ioo] with r h1 hr
    have h0 : 0 < r := by linarith [hr.1]
    have hr' : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨h0, hr.2⟩
    have hs : (1 + r) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hr.2]⟩
    have hM := maxTerm_pos hq hf hm hr'
    obtain ⟨k, hk⟩ : ∃ k, k = lastMax a n r := ⟨_, rfl⟩
    have h2 := (lastMax_spec hq hf hm hr').1
    rw [← hk] at h2 ⊢
    have h3 : ((1 + r) / 2 / r) ^ n k ≤ max C 1 := by
      have h4 := term_le_maxTerm hf hs k
      rw [div_le_iff₀ hM] at h1
      have e : ‖a k‖ * ((1 + r) / 2) ^ n k = ((1 + r) / 2 / r) ^ n k * maxTerm a n r := by
        rw [← h2, div_pow _ r]; field_simp
      rw [e] at h4
      exact (le_of_mul_le_mul_right (h4.trans h1) hM).trans (le_max_left _ _)
    have h5 : (1 - r) / 2 ≤ Real.log ((1 + r) / 2 / r) := by
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
      rw [inv_div, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
      nlinarith [hr.1, hr.2]
    have h6 : n k * Real.log ((1 + r) / 2 / r) ≤ Real.log (max C 1) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h3
    have h7 : (0 : ℝ) ≤ n k := Nat.cast_nonneg _
    calc _ ≤ n k * (2 * (1 - r)) := by gcongr; exact hlog r hr
      _ = 4 * (n k * ((1 - r) / 2)) := by ring
      _ ≤ 4 * (n k * Real.log ((1 + r) / 2 / r)) := by gcongr
      _ ≤ _ := by gcongr
  · rintro ⟨C, hC⟩
    refine ⟨rexp (4 * C), ?_⟩
    have ht : Tendsto (fun r : ℝ => (1 + r) / 2) (𝓝[<] 1) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := ((by fun_prop : Continuous fun r : ℝ => (1 + r) / 2).tendsto 1).mono_left
          (nhdsWithin_le_nhds (s := Set.Iio 1))
        norm_num at this; exact this
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have : r < 1 := hr
        change (1 + r) / 2 < 1; linarith
    filter_upwards [ht.eventually hC, ev_Ioo] with r h1 hr
    have h0 : 0 < r := by linarith [hr.1]
    have hr' : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨h0, hr.2⟩
    have hs : (1 + r) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hr.2]⟩
    have hs0 : 0 < (1 + r) / 2 := hs.1
    rw [div_le_iff₀ (maxTerm_pos hq hf hm hr')]
    obtain ⟨k, hk⟩ : ∃ k, k = lastMax a n ((1 + r) / 2) := ⟨_, rfl⟩
    have h2 := (lastMax_spec hq hf hm hs).1
    rw [← hk] at h1 h2
    have h3 : ((1 + r) / 2 / r) ^ n k ≤ rexp (4 * C) := by
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
      have h4 : (1 - r) / 2 ≤ Real.log (1 / ((1 + r) / 2)) := by
        refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos (by positivity))
        rw [one_div, inv_inv]; ring
      have h5 : Real.log ((1 + r) / 2 / r) ≤ Real.log (1 / r) := by
        refine Real.log_le_log (by positivity) ?_
        gcongr; linarith [hr.2]
      have h7 : (0 : ℝ) ≤ n k := Nat.cast_nonneg _
      calc _ ≤ n k * (4 * Real.log (1 / ((1 + r) / 2))) := by
            gcongr; linarith [hlog r hr]
        _ = 4 * (n k * Real.log (1 / ((1 + r) / 2))) := by ring
        _ ≤ _ := by gcongr
    calc _ = ((1 + r) / 2 / r) ^ n k * (‖a k‖ * r ^ n k) := by
          rw [← h2, div_pow _ r]; field_simp
      _ ≤ _ := by gcongr; exact term_le_maxTerm hf hr' k

/-! ### An exceptional radius -/

namespace Example

/-- The coefficients of `∑_{k ≥ 1} k z^{2^k}`; the index in Lean starts at 0. -/
def coeff (k : ℕ) : ℂ := (k + 1 : ℕ)

/-- The exponents of `∑_{k ≥ 1} k z^{2^k}`. -/
def expo (k : ℕ) : ℕ := 2 ^ (k + 1)

/-- The function `∑_{k ≥ 1} k z^{2^k}`. -/
noncomputable def fn (z : ℂ) : ℂ := ∑' k, coeff k * z ^ expo k

lemma norm_coeff (k : ℕ) : ‖coeff k‖ = k + 1 := by rw [coeff, Complex.norm_natCast]; push_cast; rfl

theorem isGapSeries : IsGapSeries 2 expo coeff fn where
  pos := Nat.one_le_two_pow
  gap k := by rw [expo, expo]; push_cast; rw [pow_succ 2 (k + 1)]; linarith
  hasSum z hz := by
    refine Summable.hasSum (Summable.of_norm ?_)
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have h := (summable_nat_add_iff 1).2
      (summable_pow_mul_geometric_of_norm_lt_one 1 (r := ‖z‖) (by rwa [norm_norm]))
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) h
    rw [norm_mul, norm_pow, norm_coeff, pow_one]; push_cast
    gcongr ?_ * ?_
    exact pow_le_pow_of_le_one (norm_nonneg _) hz1.le (Nat.lt_two_pow_self).le

theorem tendsto_maxTerm : Tendsto (maxTerm coeff expo) (𝓝[<] 1) atTop := by
  refine (tendsto_maxTerm_iff isGapSeries).2 (not_bddAbove_iff.2 fun M => ?_)
  obtain ⟨k, hk⟩ := exists_nat_gt M
  exact ⟨_, ⟨k, rfl⟩, by simp only [norm_coeff]; linarith⟩

/-- For `f(z) = ∑_{k ≥ 1} k z^{2^k}` the ratio `|f(r)| / m₀(r)` tends to infinity as `r → 1`. -/
theorem tendsto_ratio :
    Tendsto (fun r : ℝ => ‖fn r‖ / maxTerm coeff expo r) (𝓝[<] 1) atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_maxTerm.atTop_div_const two_pos)
  filter_upwards [ev_Ioo] with r hr
  have hr' : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hM := maxTerm_pos one_lt_two isGapSeries tendsto_maxTerm hr'
  obtain ⟨m, hm⟩ := exists_maxTerm one_lt_two isGapSeries tendsto_maxTerm hr'
  rw [norm_coeff] at hm
  have hs := summable_term_norm isGapSeries hr'
  have e : fn r = ((∑' k, ‖coeff k‖ * r ^ expo k : ℝ) : ℂ) := by
    rw [fn, Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [norm_coeff, coeff]; push_cast; rfl
  have h1 : ∑ k ∈ range (m + 1), ((k : ℝ) + 1) * r ^ expo m ≤ ‖fn r‖ := by
    rw [e, Complex.norm_real]
    refine le_trans ?_ (le_abs_self _)
    refine le_trans (sum_le_sum fun k hk => ?_)
      (hs.sum_le_tsum (range (m + 1)) fun k _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr'.1.le _))
    rw [norm_coeff]
    gcongr ?_ * ?_
    refine pow_le_pow_of_le_one hr'.1.le hr'.2.le ?_
    exact Nat.pow_le_pow_right two_pos (by have := mem_range.1 hk; omega)
  have h2 : ∀ N : ℕ, ∑ k ∈ range (N + 1), ((k : ℝ) + 1) = (N + 1) * (N + 2) / 2 := fun N => by
    induction N with
    | zero => norm_num
    | succ N ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [← sum_mul, h2] at h1
  have h3 : maxTerm coeff expo r ≤ m + 1 := by
    rw [← hm]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr'.1.le hr'.2.le)
  rw [le_div_iff₀ hM]
  calc _ ≤ ((m : ℝ) + 2) / 2 * maxTerm coeff expo r := by gcongr; linarith
    _ = (m + 1) * (m + 2) / 2 * r ^ expo m := by rw [← hm]; ring
    _ ≤ _ := h1

/-- The radius `θ = 0` is exceptional for `f(z) = ∑_{k ≥ 1} k z^{2^k}`: the lower limit is
infinite. -/
theorem lowerLimit_zero : lowerLimit fn coeff expo 0 = ⊤ := by
  have h := ENNReal.tendsto_ofReal_atTop.comp tendsto_ratio
  have := h.liminf_eq
  simpa [lowerLimit, Function.comp_def] using this

end Example

variable {q : ℝ} {n : ℕ → ℕ} {a : ℕ → ℂ} {f : ℂ → ℂ}

/-- The second statement of (1): the last index `ν(r)` of a largest term increases with `r`. -/
theorem lastMax_mono (hq : 1 < q) (hf : IsGapSeries q n a f)
    (hm : Tendsto (maxTerm a n) (𝓝[<] 1) atTop) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hs : s < 1) : lastMax a n r ≤ lastMax a n s := by
  have hs0 : 0 < s := hr.trans_le hrs
  by_contra! h
  have h1 := (lastMax_spec hq hf hm ⟨hs0, hs⟩).2 _ h
  rw [← (lastMax_spec hq hf hm ⟨hs0, hs⟩).1] at h1
  have h2 := term_le_maxTerm hf ⟨hr, hrs.trans_lt hs⟩ (lastMax a n s)
  rw [← (lastMax_spec hq hf hm ⟨hr, hrs.trans_lt hs⟩).1] at h2
  have h3 : n (lastMax a n s) ≤ n (lastMax a n r) := by
    exact_mod_cast (core hq hf hm).freq.strictMono.monotone h.le
  have e : ∀ k, ‖a k‖ * s ^ n k = ‖a k‖ * r ^ n k * (s / r) ^ n k := fun k => by
    rw [div_pow]; field_simp
  rw [e, e] at h1
  refine absurd h1 (not_lt.2 ?_)
  have h4 : 1 ≤ s / r := (one_le_div hr).2 hrs
  gcongr

end HadamardGapLowerGrowth
