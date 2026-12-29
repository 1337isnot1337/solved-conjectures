import Conjectures.ErdosTuranConjugacyClassOrders.LowSum
import Conjectures.ErdosTuranConjugacyClassOrders.HighSum

/-!
# The prime sums at the two thresholds
-/

open Real Filter Topology MeasureTheory

namespace ErdosTuranConjugacyClassOrders

/-- The limiting mean `λ(x) = 8 √π e^{-x/2}` below the lower threshold. -/
noncomputable def lowMean (x : ℝ) : ℝ := 8 * √π * exp (-x / 2)

/-- The limiting mean `ν(y) = (2/b) e^{-y/2}` above the upper threshold. -/
noncomputable def highMean (y : ℝ) : ℝ := 2 / bc * exp (-y / 2)

lemma lowMean_pos (x : ℝ) : 0 < lowMean x := by unfold lowMean; positivity

lemma highMean_pos (y : ℝ) : 0 < highMean y := by unfold highMean; have := bc_pos; positivity

lemma loglog_sq_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, c * log (log (n : ℝ)) ^ 2 ≤ log n := by
  have h := (isLittleO_pow_log_id_atTop (n := 2)).bound (show 0 < 1 / c by positivity)
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually h,
    log_eventually 1] with n hn hL
  simp only [Function.comp, id] at hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith)] at hn
  calc c * log (log (n : ℝ)) ^ 2 ≤ c * (1 / c * log n) := by gcongr
    _ = _ := by field_simp

/-- Powers of `log n` against `√n`. -/
lemma exp_neg_log {n : ℕ} (hn : 0 < n) : exp (-(log (n : ℝ) / 2)) = 1 / √n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← log_sqrt hn'.le, exp_neg, exp_log (sqrt_pos.2 hn'), one_div]

lemma near_prod {a b c α β γ : ℝ} (ha : |a - 1| ≤ α) (hb : |b - 1| ≤ β) (hc : |c - 1| ≤ γ)
    (hβ : β ≤ 1) (hγ : γ ≤ 1) : |a * b * c - 1| ≤ 4 * α + 2 * β + γ := by
  have hb2 : |b| ≤ 2 := by rw [abs_le] at *; constructor <;> linarith [hb.1, hb.2]
  have hc2 : |c| ≤ 2 := by rw [abs_le] at *; constructor <;> linarith [hc.1, hc.2]
  have e : a * b * c - 1 = (a - 1) * (b * c) + (b - 1) * c + (c - 1) := by ring
  rw [e]
  have hα : 0 ≤ α := (abs_nonneg _).trans ha
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans hb
  calc _ ≤ |a - 1| * (|b| * |c|) + |b - 1| * |c| + |c - 1| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans_eq ?_) le_rfl)
        rw [abs_mul, abs_mul, abs_mul]
    _ ≤ α * (2 * 2) + β * 2 + γ := by gcongr
    _ = _ := by ring

/-- `(1+δ)^{3/2}` is close to one. -/
lemma near_pow {δ : ℝ} (h : |δ| ≤ 1 / 2) : |(1 + δ) * √(1 + δ) - 1| ≤ 3 * |δ| := by
  have h1 := abs_le.1 h
  have h0 : 0 < 1 + δ := by linarith [h1.1]
  have hs := mul_self_sqrt h0.le
  have hs0 := sqrt_nonneg (1 + δ)
  rcases le_total 0 δ with hd | hd
  · rw [abs_of_nonneg hd] at *
    have h2 : 1 ≤ √(1 + δ) := by rw [one_le_sqrt]; linarith
    have h3 : √(1 + δ) ≤ 1 + δ := by nlinarith
    rw [abs_le]; constructor <;> nlinarith
  · rw [abs_of_nonpos hd] at *
    have h2 : √(1 + δ) ≤ 1 := by rw [sqrt_le_one]; linarith
    have h3 : 1 + δ ≤ √(1 + δ) := by nlinarith
    rw [abs_le]; constructor <;> nlinarith

/-- `L / (2 log B)` is close to one. -/
lemma near_log {L l b : ℝ} (hL : 0 < L) (h : |2 * b - L| ≤ 8 * l) (hb : L / 4 ≤ b) :
    |L / (2 * b) - 1| ≤ 16 * l / L := by
  have hb0 : 0 < b := by linarith
  have e : L / (2 * b) - 1 = -((2 * b - L) / (2 * b)) := by field_simp; ring
  rw [e, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * b)]
  have : 0 ≤ l := by have := (abs_nonneg _).trans h; linarith
  calc _ ≤ 8 * l / (2 * (L / 4)) := by gcongr
    _ = _ := by field_simp; ring

/-- The exact form of `lowH` at the lower threshold. -/
lemma lowH_threshold {n : ℕ} (hn : 0 < n) (x : ℝ) (hL : 0 < log (n : ℝ)) {δ : ℝ}
    (hδ : δ = (5 * log (log n) - x) / log n) (h1 : 0 < 1 + δ) :
    lowH (scale n) (lowerThreshold n x) = lowMean x *
      ((1 + δ) * √(1 + δ) * (log n / (2 * log (lowerThreshold n x))) *
        exp (-(log n * δ ^ 2 / (2 * (1 + δ))))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < √(n : ℝ) := sqrt_pos.2 hn'
  have hb := bc_pos
  have hB : lowerThreshold n x = 2 * bc * √n / log n * (1 + δ) := by rw [hδ]; rfl
  have hz : scale n * lowerThreshold n x = 2 * bc ^ 2 * (1 + δ) / log n := by
    rw [hB]; unfold scale; field_simp
  have he : exp (-(bc ^ 2 / (scale n * lowerThreshold n x))) =
      1 / √n * (log n ^ 2 * √(log n)) * exp (-x / 2) * exp (-(log n * δ ^ 2 / (2 * (1 + δ)))) := by
    have e1 : log (n : ℝ) ^ 2 * √(log n) = exp (5 / 2 * log (log n)) := by
      have : √(log (n : ℝ)) = exp (log (log n) / 2) := by
        rw [← log_sqrt hL.le, exp_log (sqrt_pos.2 hL)]
      rw [this]
      nth_rewrite 1 [← exp_log hL]
      rw [← Real.exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
    rw [e1, ← exp_neg_log hn, ← exp_add, ← exp_add, ← exp_add, hz]
    congr 1
    have e2 : 5 * log (log (n : ℝ)) = log n * δ + x := by rw [hδ]; field_simp; ring
    have e3 : 5 / 2 * log (log (n : ℝ)) = (log n * δ + x) / 2 := by rw [← e2]; ring
    rw [e3]
    field_simp
    ring
  have hq : √(2 * π / (scale n * lowerThreshold n x)) =
      √π * √(log n) / (bc * √(1 + δ)) := by
    rw [hz, show 2 * π / (2 * bc ^ 2 * (1 + δ) / log (n : ℝ)) =
      (π * log n) / (bc ^ 2 * (1 + δ)) by field_simp]
    rw [sqrt_div (by positivity), sqrt_mul pi_pos.le, sqrt_mul (by positivity), sqrt_sq hb.le]
  unfold lowH mainD
  rw [he, hq]
  generalize hlB : log (lowerThreshold n x) = lB
  rw [hB]
  unfold lowMean scale
  have hsd : 0 < √(1 + δ) := sqrt_pos.2 h1
  have hsd2 : √(1 + δ) ^ 2 = 1 + δ := sq_sqrt h1.le
  have hsL : 0 < √(log (n : ℝ)) := sqrt_pos.2 hL
  have hsL2 : √(log (n : ℝ)) ^ 2 = log n := sq_sqrt hL.le
  have hsn2 : √(n : ℝ) ^ 2 = n := sq_sqrt hn'.le
  rcases eq_or_ne lB 0 with h0 | h0
  · simp [h0]
  generalize exp (-(log (n : ℝ) * δ ^ 2 / (2 * (1 + δ)))) = E1
  generalize exp (-x / 2) = E2
  field_simp
  rw [hsL2, hsd2]
  ring

/-- The exact form of `highJ` at the upper threshold. -/
lemma highJ_threshold {n : ℕ} (hn : 0 < n) (y : ℝ) (hL : 0 < log (n : ℝ)) :
    highJ (scale n) (upperThreshold n y) =
      highMean y * (log n / (2 * log (upperThreshold n y))) ∧
    exp (-(scale n * upperThreshold n y)) = log n * exp (-y / 2) / √n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < √(n : ℝ) := sqrt_pos.2 hn'
  have hb := bc_pos
  have ht := scale_pos hn
  have hz : scale n * upperThreshold n y = (log n - 2 * log (log n) + y) / 2 := by
    unfold upperThreshold; field_simp
  have he : exp (-(scale n * upperThreshold n y)) = log n * exp (-y / 2) / √n := by
    rw [hz, show -((log (n : ℝ) - 2 * log (log n) + y) / 2) =
      log (log n) + -y / 2 + -(log n / 2) by ring, exp_add, exp_add, exp_log hL, exp_neg_log hn]
    ring
  refine ⟨?_, he⟩
  unfold highJ
  rw [he]
  unfold highMean scale
  field_simp

end ErdosTuranConjugacyClassOrders
