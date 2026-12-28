import Conjectures.HadamardGapDeficiency.Moments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lacunary sums on an interval

This file contains the normalized forms of Lemmas 3 and 4 of the written proof. The record has
frequency 1 and the mean values are over the interval `(-R/2, R/2]`.
-/

open MeasureTheory Real Complex Filter Topology Finset

namespace HadamardGapDeficiency

/-- The uniform distribution on `(-R/2, R/2]`. -/
noncomputable def unif (R : ℝ) : Measure ℝ :=
  ENNReal.ofReal R⁻¹ • volume.restrict (Set.Ioc (-(R / 2)) (R / 2))

lemma isProb_unif {R : ℝ} (hR : 0 < R) : IsProbabilityMeasure (unif R) := ⟨by
  rw [unif, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  rw [show R⁻¹ * (R / 2 - -(R / 2)) = 1 by field_simp; ring, ENNReal.ofReal_one]⟩

lemma ae_unif (R : ℝ) : ∀ᵐ t ∂unif R, |t| ≤ R / 2 := by
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact abs_le.2 ⟨ht.1.le, ht.2⟩

/-- `sin x / x` at `x = ωR/2`. -/
lemma integral_ex_unif {R ω : ℝ} (hR : 0 < R) (hω : ω ≠ 0) :
    ∫ t, ex ω t ∂unif R = ((Real.sin (ω * R / 2) / (ω * R / 2) : ℝ) : ℂ) := by
  rw [unif, integral_smul_measure, ← intervalIntegral.integral_of_le (by linarith),
    ENNReal.toReal_ofReal (by positivity)]
  have h : ∀ t : ℝ, ex ω t = cexp ((ω * I) * t) := by
    intro t; rw [ex]; congr 1; push_cast; ring
  have hw : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  simp only [h]
  rw [integral_exp_mul_complex (mul_ne_zero hw I_ne_zero), real_smul]
  push_cast
  rw [Complex.sin]
  have e1 : (ω * I : ℂ) * (R / 2) = ω * R / 2 * I := by ring
  have e2 : (ω * I : ℂ) * (-(R / 2)) = -(ω * R / 2) * I := by ring
  rw [e1, e2]
  field_simp
  ring_nf
  simp
  ring

lemma decay_unif {R : ℝ} (hR : 0 < R) : Decay (unif R) (2 / R) := by
  intro ω hω
  rw [integral_ex_unif hR hω, Complex.norm_real, Real.norm_eq_abs, abs_div]
  have h1 : |ω * R / 2| = |ω| * R / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hR, abs_two]
  rw [h1]
  have h2 : 0 < |ω| := abs_pos.2 hω
  calc _ ≤ 1 / (|ω| * R / 2) := by gcongr; exact Real.abs_sin_le_one _
    _ = _ := by field_simp

lemma sinc_diff {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (h1 : 1 ≤ x + δ) :
    |Real.sin x / x - Real.sin (x + δ) / (x + δ)| ≤ 3 * δ ^ (3 / 4 : ℝ) / x := by
  have hy : 0 < x + δ := by linarith
  have e : Real.sin x / x - Real.sin (x + δ) / (x + δ)
      = ((Real.sin x - Real.sin (x + δ)) + Real.sin (x + δ) * (δ / (x + δ))) / x := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos hx]
  gcongr
  refine (abs_add_le _ _).trans ?_
  have a1 : |Real.sin x - Real.sin (x + δ)| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    linarith [Real.abs_sin_le_one x, Real.abs_sin_le_one (x + δ)]
  have a2 : |Real.sin x - Real.sin (x + δ)| ≤ δ := by
    have := Real.abs_sin_sub_sin_le x (x + δ)
    rwa [show x - (x + δ) = -δ by ring, abs_neg, abs_of_pos hδ] at this
  have a3 : |Real.sin (x + δ) * (δ / (x + δ))| ≤ δ / (x + δ) := by
    rw [abs_mul, abs_of_pos (div_pos hδ hy)]
    exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
  rcases le_total δ 1 with h | h
  · have : δ ≤ δ ^ (3 / 4 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hδ h (show (3 / 4 : ℝ) ≤ 1 by norm_num)
    have : δ / (x + δ) ≤ δ := div_le_self hδ.le h1
    linarith
  · have : 1 ≤ δ ^ (3 / 4 : ℝ) := Real.one_le_rpow h (by norm_num)
    have : δ / (x + δ) ≤ 1 := by rw [div_le_one hy]; linarith
    linarith

/-- Correlation of a slow difference with a fast frequency. -/
lemma norm_integral_slow {q R g lam : ℝ} (hq : 1 < q) (hR : 2 ≤ R) (hg : 0 < g) (h1 : 1 ≤ lam)
    (hgl : q * g ≤ lam) :
    ‖∫ t, (ex g t - 1) * ex (-lam) t ∂unif R‖
      ≤ 6 * (1 - q⁻¹)⁻¹ * g ^ (3 / 4 : ℝ) * (R ^ (3 / 4 : ℝ) / R) * lam⁻¹ := by
  have hR0 : 0 < R := by linarith
  have := isProb_unif hR0
  have hq' : 0 < 1 - q⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hq)
  have hgl2 : (1 - q⁻¹) * lam ≤ lam - g := by
    have : g ≤ q⁻¹ * lam := by rw [le_inv_mul_iff₀ (by linarith)]; exact hgl
    linarith
  have hlg : 0 < lam - g := lt_of_lt_of_le (by positivity) hgl2
  have e : ∀ t, (ex g t - 1) * ex (-lam) t = ex (-(lam - g)) t - ex (-lam) t := by
    intro t; rw [sub_mul, ex_mul, one_mul]; congr 2; ring
  simp only [e]
  rw [integral_sub (integrable_ex _) (integrable_ex _), integral_ex_unif hR0 (by linarith),
    integral_ex_unif hR0 (by linarith), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hsc : ∀ w : ℝ, Real.sin (-w * R / 2) / (-w * R / 2)
      = Real.sin (w * R / 2) / (w * R / 2) := by
    intro w
    rw [show -w * R / 2 = -(w * R / 2) by ring, Real.sin_neg, neg_div_neg_eq]
  rw [hsc, hsc]
  have hxy : lam * R / 2 = (lam - g) * R / 2 + g * R / 2 := by ring
  have hs := sinc_diff (x := (lam - g) * R / 2) (δ := g * R / 2) (by positivity) (by positivity)
    (by rw [← hxy]; nlinarith)
  rw [← hxy] at hs
  refine hs.trans ?_
  have h3 : (g * R / 2) ^ (3 / 4 : ℝ) ≤ g ^ (3 / 4 : ℝ) * R ^ (3 / 4 : ℝ) := by
    rw [← Real.mul_rpow hg.le hR0.le]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    linarith [mul_pos hg hR0]
  calc _ ≤ 3 * (g ^ (3 / 4 : ℝ) * R ^ (3 / 4 : ℝ)) / ((1 - q⁻¹) * lam * R / 2) := by gcongr
    _ = _ := by field_simp; ring

/-- Normalized data of a lacunary sum at a record `m`. The frequency of the record is 1. The
bounds for the coefficients are (2) of the written proof. -/
structure Dat (q s : ℝ) (m : ℕ) (l : ℕ → ℝ) (b : ℕ → ℂ) : Prop where
  one_lt : 1 < q
  nonneg : 0 ≤ s
  pos : ∀ k, 0 < l k
  gap : ∀ k, q * l k ≤ l (k + 1)
  one : l m = 1
  low : ∀ k < m, ‖b k‖ ≤ s * l k ^ (-(1 / 2) : ℝ)
  high : ∀ k, m ≤ k → ‖b k‖ ≤ s
  energy : ∀ n, ∑ i ∈ range n, ‖b (m + i)‖ ^ 2 ≤ s ^ 2

/-- The constant that bounds `∑_{j<m} l_j^{1/4}`. -/
noncomputable def cl (q : ℝ) : ℝ := cub (q⁻¹ ^ (1 / 4 : ℝ))

/-- The part with frequencies below the record, minus its value at 0. -/
noncomputable def K (b : ℕ → ℂ) (l : ℕ → ℝ) (m : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ range m, b j * (ex (l j) t - 1)

@[fun_prop] lemma continuous_K (b : ℕ → ℂ) (l : ℕ → ℝ) (m : ℕ) : Continuous (K b l m) := by
  unfold K; fun_prop

namespace Dat
variable {q s : ℝ} {m : ℕ} {l : ℕ → ℝ} {b : ℕ → ℂ}

lemma lac (H : Dat q s m l b) : Lac q fun i => l (m + i) :=
  ⟨H.one_lt, by simp [H.one], fun i => H.gap (m + i)⟩

lemma low_le (H : Dat q s m l b) {i : ℕ} (hi : i ≤ m) : l (m - i) ≤ q⁻¹ ^ i := by
  have hq := H.one_lt
  induction i with
  | zero => simp [H.one]
  | succ i ih =>
    have h1 := H.gap (m - (i + 1))
    rw [show m - (i + 1) + 1 = m - i by omega] at h1
    rw [pow_succ', le_inv_mul_iff₀ (by linarith)]
    exact h1.trans (ih (by omega))

lemma cl_nonneg (H : Dat q s m l b) : 0 ≤ cl q := by
  have := H.one_lt
  exact cub_nonneg (by positivity)

/-- The geometric sum over the low frequencies, (3) of the written proof. -/
lemma sum_low (H : Dat q s m l b) : ∑ j ∈ range m, l j ^ (1 / 4 : ℝ) ≤ cl q := by
  have hq := H.one_lt
  set ρ : ℝ := q⁻¹ ^ (1 / 4 : ℝ) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq) (by norm_num)
  rw [← sum_range_reflect]
  refine le_trans (sum_le_sum fun i hi => ?_) (sum_le_cub hρ0 hρ1 m)
  have hi := mem_range.1 hi
  have h1 := H.low_le (i := i + 1) (by omega)
  rw [show m - (i + 1) = m - 1 - i by omega] at h1
  calc l (m - 1 - i) ^ (1 / 4 : ℝ) ≤ (q⁻¹ ^ (i + 1)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (H.pos _).le h1 (by norm_num)
    _ = ρ ^ (i + 1) := by
        rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity), mul_comm]
    _ ≤ 1 * ρ ^ i := by rw [pow_succ', ]; gcongr
    _ ≤ _ := by
        gcongr
        exact one_le_pow₀ (by linarith [i.cast_nonneg (α := ℝ)])

lemma low_mul (H : Dat q s m l b) {j : ℕ} (hj : j < m) :
    ‖b j‖ * l j ^ (3 / 4 : ℝ) ≤ s * l j ^ (1 / 4 : ℝ) := by
  have h0 := H.pos j
  calc _ ≤ s * l j ^ (-(1 / 2) : ℝ) * l j ^ (3 / 4 : ℝ) := by gcongr; exact H.low j hj
    _ = _ := by rw [mul_assoc, ← Real.rpow_add h0]; norm_num

lemma sum_low_mul (H : Dat q s m l b) : ∑ j ∈ range m, ‖b j‖ * l j ^ (3 / 4 : ℝ) ≤ s * cl q :=
  calc _ ≤ ∑ j ∈ range m, s * l j ^ (1 / 4 : ℝ) :=
        sum_le_sum fun j hj => H.low_mul (mem_range.1 hj)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left H.sum_low H.nonneg

end Dat

/-- `min(2, x) ≤ 2 x^{3/4}`. -/
lemma le_two_rpow {x y : ℝ} (hx : 0 ≤ x) (h1 : y ≤ 2) (h2 : y ≤ x) :
    y ≤ 2 * x ^ (3 / 4 : ℝ) := by
  rcases le_total x 1 with h | h
  · rcases hx.eq_or_lt with h0 | h0
    · rw [← h0] at h2 ⊢; rw [Real.zero_rpow (by norm_num)]; linarith
    · have : x ≤ x ^ (3 / 4 : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge h0 h (show (3 / 4 : ℝ) ≤ 1 by norm_num)
      linarith
  · have : 1 ≤ x ^ (3 / 4 : ℝ) := Real.one_le_rpow h (by norm_num)
    linarith

lemma norm_ex_sub_one_le (ω t : ℝ) : ‖ex ω t - 1‖ ≤ 2 * |ω * t| ^ (3 / 4 : ℝ) := by
  refine le_two_rpow (abs_nonneg _) ?_ ?_
  · refine (norm_sub_le _ _).trans ?_; rw [norm_ex, norm_one]; norm_num
  · rw [ex, mul_comm _ I]; exact Real.norm_exp_I_mul_ofReal_sub_one_le

namespace Dat
variable {q s : ℝ} {m : ℕ} {l : ℕ → ℝ} {b : ℕ → ℂ}

/-- The low part varies slowly, (4) of the written proof with exponent 3/4. -/
lemma norm_K_le (H : Dat q s m l b) (t : ℝ) : ‖K b l m t‖ ≤ 2 * cl q * s * |t| ^ (3 / 4 : ℝ) := by
  unfold K
  calc _ ≤ ∑ j ∈ range m, (‖b j‖ * l j ^ (3 / 4 : ℝ)) * (2 * |t| ^ (3 / 4 : ℝ)) := by
        refine norm_sum_le_of_le _ fun j _ => ?_
        rw [norm_mul]
        calc _ ≤ ‖b j‖ * (2 * |l j * t| ^ (3 / 4 : ℝ)) := by gcongr; exact norm_ex_sub_one_le _ _
          _ = _ := by
            rw [abs_mul, abs_of_pos (H.pos j), Real.mul_rpow (H.pos j).le (abs_nonneg _)]; ring
    _ ≤ s * cl q * (2 * |t| ^ (3 / 4 : ℝ)) := by
        rw [← sum_mul]; gcongr; exact H.sum_low_mul
    _ = _ := by ring

lemma integrable_K (ν : Measure ℝ) [IsProbabilityMeasure ν] : Integrable (K b l m) ν := by
  unfold K
  exact integrable_finsetSum _ fun j _ => ((integrable_ex _).sub (integrable_const _)).const_mul _

/-- The constant of `corr`. -/
noncomputable def cc (q : ℝ) : ℝ := 6 * (1 - q⁻¹)⁻¹ * cl q

/-- Correlation of the low part with a frequency at or above the record. -/
lemma corr (H : Dat q s m l b) {R : ℝ} (hR : 2 ≤ R) (i : ℕ) :
    ‖∫ t, K b l m t * ex (-l (m + i)) t ∂unif R‖
      ≤ cc q * s * (R ^ (3 / 4 : ℝ) / R) * (l (m + i))⁻¹ := by
  have hR0 : 0 < R := by linarith
  have := isProb_unif hR0
  have hg := H.lac.gap_pos
  have hl := H.pos (m + i)
  have hli : 1 ≤ l (m + i) := H.lac.one_le.trans (H.lac.mono (Nat.zero_le i))
  have e : ∀ t, K b l m t * ex (-l (m + i)) t
      = ∑ j ∈ range m, b j * ((ex (l j) t - 1) * ex (-l (m + i)) t) := by
    intro t; rw [K, sum_mul]; exact sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun j _ => Integrable.const_mul (integrable_of_bdd (by fun_prop)
    (C := 2) fun t => by
      rw [norm_mul, norm_ex, mul_one]; refine (norm_sub_le _ _).trans ?_
      rw [norm_ex, norm_one]; norm_num) _]
  calc _ ≤ ∑ j ∈ range m, (‖b j‖ * l j ^ (3 / 4 : ℝ))
        * (6 * (1 - q⁻¹)⁻¹ * (R ^ (3 / 4 : ℝ) / R) * (l (m + i))⁻¹) := by
        refine norm_sum_le_of_le _ fun j hj => ?_
        have hj := mem_range.1 hj
        have hgap : q * l j ≤ l (m + i) := by
          have mono : Monotone l := monotone_nat_of_le_succ fun k => by
            nlinarith [H.gap k, H.pos k, H.one_lt]
          exact (H.gap j).trans (mono (by omega))
        rw [integral_const_mul, norm_mul]
        refine (mul_le_mul_of_nonneg_left (norm_integral_slow H.one_lt hR (H.pos j) hli hgap)
          (norm_nonneg _)).trans_eq (by ring)
    _ ≤ s * cl q * (6 * (1 - q⁻¹)⁻¹ * (R ^ (3 / 4 : ℝ) / R) * (l (m + i))⁻¹) := by
        rw [← sum_mul]; gcongr; exact H.sum_low_mul
    _ = _ := by rw [cc]; ring

end Dat

lemma exists_R {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, 2 ≤ R ∧ R ^ (3 / 4 : ℝ) / R ≤ ε := by
  have h : Tendsto (fun R : ℝ => R ^ (3 / 4 : ℝ) / R) atTop (𝓝 0) := by
    have := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    have : R ^ (3 / 4 : ℝ) / R = R ^ (3 / 4 : ℝ) * R ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, div_eq_mul_inv]
    rw [this, ← Real.rpow_add hR]; norm_num
  obtain ⟨R, h1, h2⟩ := ((eventually_ge_atTop 2).and (h.eventually_le_const hε)).exists
  exact ⟨R, h1, h2⟩

/-- The lacunary sum `A + ∑ b_k e^{i l_k t}`. -/
noncomputable def G (A : ℂ) (b : ℕ → ℂ) (l : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℂ := A + S b l N t

lemma G_split (A : ℂ) (b : ℕ → ℂ) (l : ℕ → ℝ) (m n : ℕ) (t : ℝ) :
    G A b l (m + n) t = (A + ∑ j ∈ range m, b j) + K b l m t
      + S (fun i => b (m + i)) (fun i => l (m + i)) n t := by
  rw [G, S, sum_range_add, K, S]
  simp only [mul_sub, mul_one, sum_sub_distrib]
  ring

/-- The coefficient of one frequency is recovered by an average. -/
lemma isolate {ν : Measure ℝ} [IsProbabilityMeasure ν] {κ q s : ℝ} {l : ℕ → ℝ} {h : ℕ → ℂ}
    (hν : Decay ν κ) (hκ : 0 ≤ κ) (H : Lac q l) (hs : 0 ≤ s) (hh : ∀ i, ‖h i‖ ≤ s) {n k : ℕ}
    (hk : k < n) :
    ‖∫ t, S h l n t * ex (-l k) t ∂ν - h k‖ ≤ κ * s * (1 - q⁻¹)⁻¹ * cub q⁻¹ := by
  have hg := H.gap_pos
  have hq := H.one_lt
  have e : ∀ t, S h l n t * ex (-l k) t = ∑ i ∈ range n, h i * ex (l i - l k) t := by
    intro t
    rw [S, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ex_mul, sub_eq_add_neg]
  simp only [e]
  rw [integral_finsetSum _ fun i _ => (integrable_ex _).const_mul (h i),
    ← add_sum_erase _ _ (mem_range.2 hk)]
  have e0 : ∫ t, h k * ex (l k - l k) t ∂ν = h k := by simp [ex_zero]
  rw [e0, add_sub_cancel_left]
  calc _ ≤ ∑ i ∈ (range n).erase k,
        κ * s * (1 - q⁻¹)⁻¹ * (((i : ℝ) + 1) ^ 3 * (q⁻¹) ^ i) := by
        refine norm_sum_le_of_le _ fun i hi => ?_
        have hik := (mem_erase.1 hi).1
        have hd : (1 - q⁻¹) * l i ≤ |l i - l k| := by
          rcases lt_or_gt_of_ne hik with h' | h'
          · have h1 := H.sub_ge h'
            have h2 := H.mono h'.le
            rw [abs_of_nonpos (by linarith)]
            have : (1 - q⁻¹) * l i ≤ (1 - q⁻¹) * l k := by gcongr
            linarith
          · exact (H.sub_ge h').trans (le_abs_self _)
        have hp : 0 < (1 - q⁻¹) * l i := mul_pos hg (H.pos i)
        have h2 := hν (l i - l k) (abs_pos.1 (hp.trans_le hd))
        have h3 : (1 : ℝ) ≤ ((i : ℝ) + 1) ^ 3 :=
          one_le_pow₀ (by linarith [i.cast_nonneg (α := ℝ)])
        rw [integral_const_mul, norm_mul]
        calc _ ≤ s * (κ * ((1 - q⁻¹)⁻¹ * (q⁻¹) ^ i)) := by
              gcongr
              · exact hh i
              · refine h2.trans ?_
                rw [div_eq_mul_inv]
                gcongr
                refine (inv_anti₀ hp hd).trans ?_
                rw [mul_inv]
                gcongr; exact H.inv_le i
          _ = κ * s * (1 - q⁻¹)⁻¹ * (1 * (q⁻¹) ^ i) := by ring
          _ ≤ _ := by gcongr
    _ ≤ ∑ i ∈ range n, κ * s * (1 - q⁻¹)⁻¹ * (((i : ℝ) + 1) ^ 3 * (q⁻¹) ^ i) :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
    _ ≤ _ := by
        rw [← mul_sum]; gcongr
        exact sum_le_cub (by positivity) (inv_lt_one_of_one_lt₀ hq) n

lemma ae_unif_rpow {R : ℝ} (hR : 2 ≤ R) :
    ∀ᵐ t ∂unif R, |t| ^ (3 / 4 : ℝ) ≤ R ^ (3 / 4 : ℝ) := by
  filter_upwards [ae_unif R] with t ht
  exact Real.rpow_le_rpow (abs_nonneg _) (by linarith) (by norm_num)

/-- Lemma 3 of the written proof in normalized form: a single coefficient of size comparable to
`s` near the record forces a point where the sum is comparable to `s`. -/
lemma exists_large {q δ₁ : ℝ} (hq : 1 < q) (hδ₁ : 0 < δ₁) : ∃ Λ δ : ℝ, 0 < Λ ∧ 0 < δ ∧
    ∀ (s : ℝ) (m : ℕ) (l : ℕ → ℝ) (b : ℕ → ℂ) (A : ℂ) (n k : ℕ), Dat q s m l b → 0 < s → k < n →
      δ₁ * s ≤ ‖b (m + k)‖ → ∃ t, |t| ≤ Λ ∧ δ * s ≤ ‖G A b l (m + n) t‖ := by
  have hg : 0 < 1 - q⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hq)
  have hcl : 0 ≤ cl q := cub_nonneg (by positivity)
  have hcc : 0 ≤ Dat.cc q := by unfold Dat.cc; positivity
  have hcu : 0 ≤ cub q⁻¹ := cub_nonneg (by positivity)
  set E : ℝ := 2 * (1 + 2 * cl q + cub q⁻¹) + Dat.cc q + 2 * (1 - q⁻¹)⁻¹ * cub q⁻¹ with hE
  have hE0 : 0 ≤ E := by positivity
  obtain ⟨R, hR, hr⟩ := exists_R (ε := δ₁ / (4 * (E + 1))) (by positivity)
  refine ⟨R / 2, min 1 (δ₁ / 4), by linarith, by positivity, ?_⟩
  intro s m l b A n k H hs hk hbk
  by_contra hcon
  push Not at hcon
  have hR0 : 0 < R := by linarith
  have := isProb_unif hR0
  have hdec := decay_unif hR0
  have hκ : 0 ≤ 2 / R := by positivity
  have hκ1 : 2 / R ≤ 1 := by rw [div_le_one hR0]; exact hR
  set ρ := R ^ (3 / 4 : ℝ) with hρ
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow (by linarith) (by norm_num)
  have hκr : 2 / R ≤ 2 * (ρ / R) := by rw [← mul_div_assoc]; gcongr; linarith
  have hL := H.lac
  set h : ℕ → ℂ := fun i => b (m + i)
  have hh : ∀ i, ‖h i‖ ≤ s := fun i => H.high _ (by omega)
  set lm : ℕ → ℝ := fun i => l (m + i)
  set a₀ := A + ∑ j ∈ range m, b j
  have hG : ∀ t, G A b l (m + n) t = a₀ + K b l m t + S h lm n t := G_split A b l m n
  have hae : ∀ᵐ t ∂unif R, ‖G A b l (m + n) t‖ ≤ min 1 (δ₁ / 4) * s := by
    filter_upwards [ae_unif R] with t ht using (hcon t ht).le
  have iK : Integrable (K b l m) (unif R) := Dat.integrable_K _
  have iS : Integrable (S h lm n) (unif R) := integrable_of_bdd (by fun_prop) (norm_S_le hh lm n)
  -- the constant term
  have hK : ‖∫ t, K b l m t ∂unif R‖ ≤ 2 * cl q * s * ρ := by
    refine (norm_integral_le_of_norm_le_const (C := 2 * cl q * s * ρ) ?_).trans_eq (by simp)
    filter_upwards [ae_unif_rpow hR] with t ht
    exact (H.norm_K_le t).trans (by gcongr)
  have hS := norm_integral_S_le hdec hκ hL hs.le hh n
  have hG1 : ‖∫ t, G A b l (m + n) t ∂unif R‖ ≤ 1 * s := by
    refine (norm_integral_le_of_norm_le_const hae).trans ?_
    simp only [probReal_univ, mul_one]
    gcongr; exact min_le_left _ _
  have ha : ‖a₀‖ ≤ s * ρ * (1 + 2 * cl q + cub q⁻¹) := by
    have e : a₀ = ∫ t, G A b l (m + n) t ∂unif R - ∫ t, K b l m t ∂unif R
        - ∫ t, S h lm n t ∂unif R := by
      have i1 : Integrable (fun t => a₀ + K b l m t) (unif R) := (integrable_const _).add iK
      simp only [hG]
      rw [integral_add i1 iS, integral_add (integrable_const _) iK]
      simp only [integral_const, probReal_univ, one_smul]
      ring
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    calc _ ≤ 1 * s + 2 * cl q * s * ρ + 2 / R * s * cub q⁻¹ := by gcongr
      _ ≤ 1 * (s * ρ) + 2 * cl q * s * ρ + 1 * (s * ρ) * cub q⁻¹ := by
          have : s ≤ s * ρ := le_mul_of_one_le_right hs.le hρ1
          gcongr
      _ = _ := by ring
  -- the coefficient
  have hli : 1 ≤ lm k := hL.one_le.trans (hL.mono (Nat.zero_le k))
  have hexb : ∀ f : ℝ → ℂ, Integrable f (unif R) →
      Integrable (fun t => f t * ex (-lm k) t) (unif R) := fun f hf =>
    hf.mul_bdd (c := 1) (continuous_ex _).aestronglyMeasurable
      (Eventually.of_forall fun t => (norm_ex _ t).le)
  have hsplit : ∫ t, G A b l (m + n) t * ex (-lm k) t ∂unif R
      = a₀ * ∫ t, ex (-lm k) t ∂unif R + ∫ t, K b l m t * ex (-lm k) t ∂unif R
        + ∫ t, S h lm n t * ex (-lm k) t ∂unif R := by
    have i1 : Integrable (fun t => a₀ * ex (-lm k) t) (unif R) := (integrable_ex _).const_mul _
    have i2 : Integrable (fun t => a₀ * ex (-lm k) t + K b l m t * ex (-lm k) t) (unif R) :=
      i1.add (hexb _ iK)
    simp only [hG, add_mul]
    rw [integral_add i2 (hexb _ iS), integral_add i1 (hexb _ iK), integral_const_mul]
  have b1 : ‖∫ t, G A b l (m + n) t * ex (-lm k) t ∂unif R‖ ≤ δ₁ / 4 * s := by
    refine (norm_integral_le_of_norm_le_const (C := δ₁ / 4 * s) ?_).trans_eq (by simp)
    filter_upwards [hae] with t ht
    rw [norm_mul, norm_ex, mul_one]
    exact ht.trans (by gcongr; exact min_le_right _ _)
  have b2 : ‖a₀ * ∫ t, ex (-lm k) t ∂unif R‖
      ≤ s * (ρ / R) * (2 * (1 + 2 * cl q + cub q⁻¹)) := by
    have h1 := hdec (-lm k) (by linarith)
    rw [abs_neg, abs_of_pos (by linarith)] at h1
    rw [norm_mul]
    calc _ ≤ s * ρ * (1 + 2 * cl q + cub q⁻¹) * (2 / R) := by
          gcongr; exact h1.trans (div_le_self hκ hli)
      _ = _ := by ring
  have b3 : ‖∫ t, K b l m t * ex (-lm k) t ∂unif R‖ ≤ s * (ρ / R) * Dat.cc q := by
    refine (H.corr hR k).trans ?_
    have : (l (m + k))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hli
    calc _ ≤ Dat.cc q * s * (ρ / R) * 1 := by gcongr
      _ = _ := by ring
  have b4 := isolate hdec hκ hL hs.le hh hk
  have b5 : ‖h k‖ ≤ δ₁ / 4 * s + s * (ρ / R) * E := by
    have e : h k = ∫ t, G A b l (m + n) t * ex (-lm k) t ∂unif R
        - a₀ * ∫ t, ex (-lm k) t ∂unif R - ∫ t, K b l m t * ex (-lm k) t ∂unif R
        - (∫ t, S h lm n t * ex (-lm k) t ∂unif R - h k) := by rw [hsplit]; ring
    have b4' : 2 / R * s * (1 - q⁻¹)⁻¹ * cub q⁻¹
        ≤ 2 * (ρ / R) * s * (1 - q⁻¹)⁻¹ * cub q⁻¹ := by gcongr
    calc ‖h k‖ ≤ _ := by
          conv_lhs => rw [e]
          exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
      _ ≤ δ₁ / 4 * s + s * (ρ / R) * (2 * (1 + 2 * cl q + cub q⁻¹))
          + s * (ρ / R) * Dat.cc q + 2 * (ρ / R) * s * (1 - q⁻¹)⁻¹ * cub q⁻¹ :=
          add_le_add (add_le_add (add_le_add b1 b2) b3) (b4.trans b4')
      _ = _ := by rw [hE]; ring
  have b6 : ρ / R * E ≤ δ₁ / 4 := by
    calc ρ / R * E ≤ δ₁ / (4 * (E + 1)) * (E + 1) := by gcongr; linarith
      _ = _ := by field_simp
  have b7 : δ₁ * s ≤ δ₁ / 4 * s + s * (δ₁ / 4) := by
    refine hbk.trans (b5.trans ?_)
    rw [mul_assoc s]
    gcongr
  nlinarith [mul_pos hδ₁ hs]

/-- A lower bound for a probability from a lower bound for an integral. -/
lemma le_measureReal {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → ℝ} {E : Set ℝ}
    (hE : MeasurableSet E) (hf : Integrable f ν) (h1 : ∀ᵐ t ∂ν, f t ≤ 1)
    (h0 : ∀ᵐ t ∂ν, t ∉ E → f t ≤ 0) : ∫ t, f t ∂ν ≤ ν.real E := by
  rw [← integral_indicator_one hE]
  refine integral_mono_ae hf ((integrable_const 1).indicator hE) ?_
  filter_upwards [h1, h0] with t a1 a0
  by_cases h : t ∈ E
  · simpa [h] using a1
  · simpa [h] using a0 h

/-- The Paley-Zygmund inequality. -/
lemma paley_zygmund {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : ℝ → ℝ} (hc : Continuous X)
    (hX : Integrable X ν) (hX2 : Integrable (fun t => X t ^ 2) ν) {a M : ℝ} (ha : 0 < a)
    (hM : 0 < M) (h1 : a ≤ ∫ t, X t ∂ν) (h2 : ∫ t, X t ^ 2 ∂ν ≤ M) :
    a ^ 2 / (4 * M) ≤ ν.real {t | a / 2 ≤ X t} := by
  have hE : MeasurableSet {t | a / 2 ≤ X t} := (isClosed_le continuous_const hc).measurableSet
  have hf : Integrable (fun t => a / M * X t - a ^ 2 / (4 * M ^ 2) * X t ^ 2 - a ^ 2 / (2 * M)) ν :=
    ((hX.const_mul _).sub (hX2.const_mul _)).sub (integrable_const _)
  have i0 : Integrable (fun t => a / M * X t - a ^ 2 / (4 * M ^ 2) * X t ^ 2) ν :=
    (hX.const_mul _).sub (hX2.const_mul _)
  refine le_trans ?_ (le_measureReal hE hf (Eventually.of_forall fun t => ?_)
    (Eventually.of_forall fun t ht => ?_))
  · rw [integral_sub i0 (integrable_const _), integral_sub (hX.const_mul _) (hX2.const_mul _),
      integral_const_mul, integral_const_mul]
    have b1 : a / M * a ≤ a / M * ∫ t, X t ∂ν := by gcongr
    have b2 : a ^ 2 / (4 * M ^ 2) * ∫ t, X t ^ 2 ∂ν ≤ a ^ 2 / (4 * M ^ 2) * M := by gcongr
    have b3 : a / M * a - a ^ 2 / (4 * M ^ 2) * M - a ^ 2 / (2 * M) = a ^ 2 / (4 * M) := by
      field_simp; ring
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  · have : 0 ≤ (a * X t / (2 * M) - 1) ^ 2 := sq_nonneg _
    have e : (a * X t / (2 * M) - 1) ^ 2
        = 1 - (a / M * X t - a ^ 2 / (4 * M ^ 2) * X t ^ 2) := by field_simp; ring
    have : 0 ≤ a ^ 2 / (2 * M) := by positivity
    linarith
  · have ht : X t < a / 2 := not_le.1 ht
    have b1 : a / M * X t ≤ a / M * (a / 2) := by gcongr
    have b2 : a / M * (a / 2) = a ^ 2 / (2 * M) := by field_simp
    have : 0 ≤ a ^ 2 / (4 * M ^ 2) * X t ^ 2 := by positivity
    linarith

/-- Lemma 4 of the written proof in normalized form: if the tail has energy comparable to `s²`,
the sum is comparable to `s` on a fixed proportion of an interval. -/
lemma large_proportion {q σ : ℝ} (hq : 1 < q) (hσ : 0 < σ) : ∃ R c₁ c₀ : ℝ, 0 < R ∧ 0 < c₁ ∧
    0 < c₀ ∧ ∀ (s : ℝ) (m : ℕ) (l : ℕ → ℝ) (b : ℕ → ℂ) (A : ℂ) (n : ℕ), Dat q s m l b → 0 < s →
      σ * s ^ 2 ≤ ∑ i ∈ range n, ‖b (m + i)‖ ^ 2 →
      c₀ ≤ (unif R).real {t | c₁ * s ≤ ‖G A b l (m + n) t‖} := by
  have hg : 0 < 1 - q⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hq)
  have hcl : 0 ≤ cl q := cub_nonneg (by positivity)
  have hcc : 0 ≤ Dat.cc q := by unfold Dat.cc; positivity
  have hcu : 0 ≤ cub q⁻¹ := cub_nonneg (by positivity)
  have hc2 : 0 ≤ c2 q := by unfold c2; positivity
  obtain ⟨C4, hC4, h4⟩ := fourth_moment hq
  set B : ℝ := 4 * (2 * cl q) + 32 * (1 + c2 q) with hB
  have hB0 : 32 ≤ B := by rw [hB]; linarith
  set E : ℝ := 2 * c2 q + 4 * B * cub q⁻¹ + 2 * Dat.cc q * cub q⁻¹ with hE
  have hE0 : 0 ≤ E := by positivity
  obtain ⟨R, hR, hr⟩ := exists_R (ε := σ / (2 * (E + 1))) (by positivity)
  have hR0 : 0 < R := by linarith
  set ρ := R ^ (3 / 4 : ℝ) with hρ
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow (by linarith) (by norm_num)
  set M : ℝ := 8 * (((B + 2 * cl q) * ρ) ^ 4 + C4) with hM
  have hM0 : 0 < M := by positivity
  refine ⟨R, min 1 (√σ / 2), min (1 / 2) ((σ / 2) ^ 2 / (4 * M)), hR0, by positivity,
    by positivity, ?_⟩
  intro s m l b A n H hs hen
  have := isProb_unif hR0
  have hdec := decay_unif hR0
  have hκ : 0 ≤ 2 / R := by positivity
  have hκ1 : 2 / R ≤ 1 := by rw [div_le_one hR0]; exact hR
  have hκr : 2 / R ≤ 2 * (ρ / R) := by rw [← mul_div_assoc]; gcongr; linarith
  have hL := H.lac
  set h : ℕ → ℂ := fun i => b (m + i)
  have hh : ∀ i, ‖h i‖ ≤ s := fun i => H.high _ (by omega)
  set lm : ℕ → ℝ := fun i => l (m + i)
  set a₀ := A + ∑ j ∈ range m, b j
  have hG : ∀ t, G A b l (m + n) t = a₀ + K b l m t + S h lm n t := G_split A b l m n
  have hcG : Continuous (G A b l (m + n)) := by unfold G; fun_prop
  have h2 := abs_le.1 (second_moment hdec hκ hL hs.le hh n)
  have hEn := H.energy n
  have hKb : ∀ᵐ t ∂unif R, ‖K b l m t‖ ≤ 2 * cl q * s * ρ := by
    filter_upwards [ae_unif_rpow hR] with t ht
    exact (H.norm_K_le t).trans (by gcongr)
  have hmeas : MeasurableSet {t | min 1 (√σ / 2) * s ≤ ‖G A b l (m + n) t‖} :=
    (isClosed_le continuous_const hcG.norm).measurableSet
  rcases le_or_gt (B * s * ρ) ‖a₀‖ with hcase | hcase
  · -- a large constant term
    refine (min_le_left _ _).trans ?_
    have ha0 : 0 < ‖a₀‖ := lt_of_lt_of_le (by positivity) hcase
    have iS := integrable_S_sq (ν := unif R) (l := lm) hh n 2
    have hf : Integrable (fun t => 1 - 16 / ‖a₀‖ ^ 2 * ‖S h lm n t‖ ^ 2) (unif R) :=
      (integrable_const _).sub (iS.const_mul _)
    refine le_trans ?_ (le_measureReal hmeas hf (Eventually.of_forall fun t => ?_) ?_)
    · rw [integral_sub (integrable_const _) (iS.const_mul _), integral_const_mul]
      have b1 : ∫ t, ‖S h lm n t‖ ^ 2 ∂unif R ≤ s ^ 2 * (1 + c2 q) := by
        have : 2 / R * s ^ 2 * c2 q ≤ 1 * s ^ 2 * c2 q := by gcongr
        linarith [h2.2]
      have b2 : (32 * (1 + c2 q)) * s ^ 2 ≤ ‖a₀‖ ^ 2 := by
        have h1 : B * s ≤ ‖a₀‖ := le_trans (le_mul_of_one_le_right (by positivity) hρ1) hcase
        have h3 : 32 * (1 + c2 q) ≤ B ^ 2 := by nlinarith
        calc _ ≤ B ^ 2 * s ^ 2 := by gcongr
          _ = (B * s) ^ 2 := by ring
          _ ≤ _ := by gcongr
      have b3 : 16 / ‖a₀‖ ^ 2 * ∫ t, ‖S h lm n t‖ ^ 2 ∂unif R ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith
      simp only [integral_const, probReal_univ, one_smul]
      linarith
    · have : 0 ≤ 16 / ‖a₀‖ ^ 2 * ‖S h lm n t‖ ^ 2 := by positivity
      linarith
    · filter_upwards [hKb] with t ht hnot
      change ¬ _ ≤ _ at hnot
      rw [not_le, hG] at hnot
      have hlt : min 1 (√σ / 2) * s ≤ s := by
        calc _ ≤ 1 * s := by gcongr; exact min_le_left _ _
          _ = s := one_mul s
      have hS : ‖a₀‖ / 4 ≤ ‖S h lm n t‖ := by
        have t1 : ‖a₀‖ ≤ ‖a₀ + K b l m t + S h lm n t‖ + ‖K b l m t‖ + ‖S h lm n t‖ := by
          have e : a₀ = a₀ + K b l m t + S h lm n t - K b l m t - S h lm n t := by ring
          calc ‖a₀‖ = ‖a₀ + K b l m t + S h lm n t - K b l m t - S h lm n t‖ := by rw [← e]
            _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        have hsp : s ≤ s * ρ := le_mul_of_one_le_right hs.le hρ1
        have t2 : 4 * (2 * cl q * s * ρ) + 32 * (s * ρ) ≤ ‖a₀‖ := by
          refine le_trans ?_ hcase
          have : 0 ≤ c2 q * (s * ρ) := by positivity
          rw [hB]; linarith
        linarith
      have : ‖a₀‖ ^ 2 ≤ 16 * ‖S h lm n t‖ ^ 2 := by nlinarith
      have h3 : 1 ≤ 16 / ‖a₀‖ ^ 2 * ‖S h lm n t‖ ^ 2 := by
        rw [div_mul_eq_mul_div, one_le_div (by positivity)]; exact this
      linarith
  · -- a bounded constant term
    refine (min_le_right _ _).trans ?_
    have hSc : ∀ t, ‖S h lm n t‖ ≤ n * s := norm_S_le hh lm n
    have iG : ∀ p : ℕ, Integrable (fun t => ‖G A b l (m + n) t‖ ^ p) (unif R) := fun p => by
      refine Integrable.of_bound (by fun_prop) ((‖a₀‖ + 2 * cl q * s * ρ + n * s) ^ p) ?_
      filter_upwards [hKb] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      rw [hG]
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add le_rfl ht)) (hSc t))
    -- the mixed terms
    have iK : Integrable (K b l m) (unif R) := Dat.integrable_K _
    have hcS : Continuous fun t => starRingEnd ℂ (S h lm n t) :=
      Complex.continuous_conj.comp (continuous_S _ _ _)
    have icS : Integrable (fun t => starRingEnd ℂ (S h lm n t)) (unif R) :=
      integrable_of_bdd hcS fun t => by rw [RCLike.norm_conj]; exact hSc t
    have iKS : Integrable (fun t => K b l m t * starRingEnd ℂ (S h lm n t)) (unif R) :=
      iK.mul_bdd (c := n * s) hcS.aestronglyMeasurable
        (Eventually.of_forall fun t => by rw [RCLike.norm_conj]; exact hSc t)
    have m1 : ‖∫ t, a₀ * starRingEnd ℂ (S h lm n t) ∂unif R‖
        ≤ s ^ 2 * (ρ / R) * (2 * B * cub q⁻¹) := by
      rw [integral_const_mul, integral_conj, norm_mul, RCLike.norm_conj]
      calc _ ≤ B * s * ρ * (2 / R * s * cub q⁻¹) := by
            gcongr; exact norm_integral_S_le hdec hκ hL hs.le hh n
        _ = _ := by ring
    have m2 : ‖∫ t, K b l m t * starRingEnd ℂ (S h lm n t) ∂unif R‖
        ≤ s ^ 2 * (ρ / R) * (Dat.cc q * cub q⁻¹) := by
      have e : ∀ t, K b l m t * starRingEnd ℂ (S h lm n t)
          = ∑ i ∈ range n, starRingEnd ℂ (h i) * (K b l m t * ex (-lm i) t) := by
        intro t
        simp only [S, map_sum, map_mul, conj_ex, mul_sum]
        exact sum_congr rfl fun i _ => by ring
      simp only [e]
      have hexb : ∀ i, Integrable (fun t => K b l m t * ex (-lm i) t) (unif R) := fun i =>
        iK.mul_bdd (c := 1) (continuous_ex _).aestronglyMeasurable
          (Eventually.of_forall fun t => (norm_ex _ t).le)
      rw [integral_finsetSum _ fun i _ => (hexb i).const_mul _]
      calc _ ≤ ∑ i ∈ range n, s ^ 2 * (ρ / R) * Dat.cc q * (((i : ℝ) + 1) ^ 3 * q⁻¹ ^ i) := by
            refine norm_sum_le_of_le _ fun i _ => ?_
            rw [integral_const_mul, norm_mul, RCLike.norm_conj]
            have h3 : (1 : ℝ) ≤ ((i : ℝ) + 1) ^ 3 :=
              one_le_pow₀ (by linarith [i.cast_nonneg (α := ℝ)])
            calc _ ≤ s * (Dat.cc q * s * (ρ / R) * (1 * q⁻¹ ^ i)) := by
                  gcongr
                  · exact hh i
                  · refine (H.corr hR i).trans ?_
                    rw [one_mul]; gcongr; exact hL.inv_le i
              _ ≤ s * (Dat.cc q * s * (ρ / R) * (((i : ℝ) + 1) ^ 3 * q⁻¹ ^ i)) := by gcongr
              _ = _ := by ring
        _ ≤ _ := by
            rw [← mul_sum, ← mul_assoc]
            gcongr
            exact sum_le_cub (by positivity) (inv_lt_one_of_one_lt₀ hq) n
    -- the second moment of `G`
    have low : σ / 2 * s ^ 2 ≤ ∫ t, ‖G A b l (m + n) t‖ ^ 2 ∂unif R := by
      have i1 : Integrable (fun t => a₀ * starRingEnd ℂ (S h lm n t)) (unif R) := icS.const_mul _
      have i2 := i1.add iKS
      have iS := integrable_S_sq (ν := unif R) (l := lm) hh n 2
      have i3 : Integrable (fun t => 2 * (a₀ * starRingEnd ℂ (S h lm n t)
          + K b l m t * starRingEnd ℂ (S h lm n t)).re) (unif R) := i2.re.const_mul 2
      have hle : ∫ t, (‖S h lm n t‖ ^ 2 + 2 * (a₀ * starRingEnd ℂ (S h lm n t)
          + K b l m t * starRingEnd ℂ (S h lm n t)).re) ∂unif R
          ≤ ∫ t, ‖G A b l (m + n) t‖ ^ 2 ∂unif R := by
        refine integral_mono (iS.add i3) (iG 2) fun t => ?_
        simp only [hG]
        rw [normSq_add (a₀ + K b l m t), add_mul a₀]
        linarith [sq_nonneg ‖a₀ + K b l m t‖]
      refine le_trans ?_ hle
      have hre := integral_re i2
      simp only [RCLike.re_eq_complex_re, Pi.add_apply] at hre
      rw [integral_add iS i3, integral_const_mul, hre, integral_add i1 iKS, Complex.add_re]
      have n1 := (abs_le.1 (Complex.abs_re_le_norm
        (∫ t, a₀ * starRingEnd ℂ (S h lm n t) ∂unif R))).1
      have n2 := (abs_le.1 (Complex.abs_re_le_norm
        (∫ t, K b l m t * starRingEnd ℂ (S h lm n t) ∂unif R))).1
      have n3 : 2 / R * s ^ 2 * c2 q ≤ 2 * (ρ / R) * s ^ 2 * c2 q := by gcongr
      have n4 : ρ / R * E ≤ σ / 2 := by
        calc ρ / R * E ≤ σ / (2 * (E + 1)) * (E + 1) := by gcongr; linarith
          _ = _ := by field_simp
      have n5 : s ^ 2 * (ρ / R * E) ≤ s ^ 2 * (σ / 2) := by gcongr
      rw [hE] at n5
      have hen' : σ * s ^ 2 ≤ ∑ i ∈ range n, ‖h i‖ ^ 2 := hen
      linarith [h2.1]
    have up : ∫ t, (‖G A b l (m + n) t‖ ^ 2) ^ 2 ∂unif R ≤ M * s ^ 4 := by
      have iS := integrable_S_sq (ν := unif R) (l := lm) hh n 4
      have i4 : Integrable (fun t => 8 * (((B + 2 * cl q) * ρ * s) ^ 4 + ‖S h lm n t‖ ^ 4))
          (unif R) := ((integrable_const _).add iS).const_mul 8
      calc _ ≤ ∫ t, 8 * (((B + 2 * cl q) * ρ * s) ^ 4 + ‖S h lm n t‖ ^ 4) ∂unif R := by
            refine integral_mono_ae (by simpa only [← pow_mul] using iG 4) i4 ?_
            filter_upwards [hKb] with t ht
            have h5 : ‖G A b l (m + n) t‖ ≤ (B + 2 * cl q) * ρ * s + ‖S h lm n t‖ := by
              rw [hG]
              refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
              linarith
            have h6 := add_pow_le (a := (B + 2 * cl q) * ρ * s) (b := ‖S h lm n t‖)
              (by positivity) (norm_nonneg _) 4
            calc _ = ‖G A b l (m + n) t‖ ^ 4 := by ring
              _ ≤ ((B + 2 * cl q) * ρ * s + ‖S h lm n t‖) ^ 4 := by gcongr
              _ ≤ _ := h6.trans_eq (by norm_num)
        _ = 8 * (((B + 2 * cl q) * ρ * s) ^ 4 + ∫ t, ‖S h lm n t‖ ^ 4 ∂unif R) := by
            rw [integral_const_mul, integral_add (integrable_const _) iS]; simp
        _ ≤ 8 * (((B + 2 * cl q) * ρ * s) ^ 4 + C4 * s ^ 4) := by
            gcongr
            exact h4 _ _ hdec hκ (by linarith) _ _ _ _ hL hs.le hh hEn
        _ = _ := by rw [hM]; ring
    have pz := paley_zygmund (ν := unif R) (X := fun t => ‖G A b l (m + n) t‖ ^ 2) (by fun_prop)
      (iG 2) (by simpa only [← pow_mul] using iG 4) (a := σ / 2 * s ^ 2) (by positivity)
      (by positivity) low up
    have e1 : (σ / 2 * s ^ 2) ^ 2 / (4 * (M * s ^ 4)) = (σ / 2) ^ 2 / (4 * M) := by
      field_simp
    rw [e1] at pz
    refine pz.trans (measureReal_mono fun t ht => ?_)
    have ht : σ / 2 * s ^ 2 / 2 ≤ ‖G A b l (m + n) t‖ ^ 2 := ht
    have h7 : (√σ / 2 * s) ^ 2 ≤ ‖G A b l (m + n) t‖ ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hσ.le]; linarith
    have h8 := (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h7
    exact le_trans (by gcongr; exact min_le_right _ _) h8

end HadamardGapDeficiency
