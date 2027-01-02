import Conjectures.RelayInitialSlope.Bias

/-!
# Binary symmetric observations

The explicit slope `ρ²` for a relay which hears the noisier of two binary symmetric channels.
-/

open Finset
open scoped Classical

namespace RelayInitialSlope

/-- The binary symmetric channel of crossover `p`. -/
def bsc (p : ℝ) (x y : Bool) : ℝ := if x = y then 1 - p else p

/-- The binary entropy in bits. -/
noncomputable def h2 (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

lemma bsc_isChannel {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsChannel (bsc p) := fun x =>
  ⟨fun y => by unfold bsc; split_ifs <;> linarith, by cases x <;> simp [bsc]⟩

lemma bsc_degraded {p₁ p₂ : ℝ} (h1 : p₁ ≤ p₂) (h2 : p₂ < 1 / 2) :
    DegradedBy (bsc p₁) (bsc p₂) (bsc ((p₂ - p₁) / (1 - 2 * p₁))) := by
  have h3 : 0 < 1 - 2 * p₁ := by linarith
  refine ⟨bsc_isChannel (div_nonneg (by linarith) h3.le) (by rw [div_le_one h3]; linarith), ?_⟩
  intro x z
  have e : (p₂ - p₁) / (1 - 2 * p₁) * (1 - 2 * p₁) = p₂ - p₁ := div_mul_cancel₀ _ h3.ne'
  cases x <;> cases z <;> simp [bsc] <;>
    first | linear_combination e | linear_combination -e

lemma unif_bool (b : Bool) : unif Bool b = 1 / 2 := by simp [unif]

lemma out_unif_bsc (p : ℝ) : out (unif Bool) (bsc p) = unif Bool := by
  funext y
  cases y <;> simp [out, unif, bsc] <;> ring

lemma dv_bsc (p : ℝ) (x : Bool) : dv (bsc p x) (unif Bool) = 1 - h2 p := by
  have l2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have e : ∀ a : ℝ, a * Real.log (a / 2⁻¹) = a * Real.log a + a * Real.log 2 := fun a => by
    rw [log_div_term (by norm_num), Real.log_inv]; ring
  have key : dv (bsc p x) (unif Bool) * Real.log 2 = (1 - h2 p) * Real.log 2 := by
    rw [dv_mul_log]
    unfold h2
    rw [sub_mul, div_mul_cancel₀ _ l2, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    cases x <;> simp [bsc, unif, e, Real.negMulLog, -div_inv_eq_mul] <;> ring
  exact mul_right_cancel₀ l2 key

lemma isLaw_unif_bool : IsLaw (unif Bool) := unif_isLaw

lemma mutInfo_bsc {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : mutInfo (unif Bool) (bsc p) = 1 - h2 p := by
  rw [mutInfo_eq_sum isLaw_unif_bool (bsc_isChannel h0 h1), out_unif_bsc]
  simp only [dv_bsc, ← sum_mul, isLaw_unif_bool.sum_one, one_mul]

/-- The uniform input achieves the capacity `1 - h₂(p)` of a binary symmetric channel. -/
theorem bsc_capacityAchieving {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    CapacityAchieving (bsc p) (unif Bool) := by
  refine ⟨isLaw_unif_bool, fun P hP => ?_⟩
  have hc := bsc_isChannel h0 h1
  rw [mutInfo_bsc h0 h1, mutInfo_golden hP hc (q := unif Bool) fun _ y _ _ => by
    rw [unif_bool]; norm_num]
  simp only [dv_bsc, ← sum_mul, hP.sum_one, one_mul]
  have := dv_nonneg (out_isLaw hP hc) isLaw_unif_bool fun y _ => by rw [unif_bool]; norm_num
  linarith

/-- Divergences of binary laws through biases. -/
lemma dv_bool {r q : Bool → ℝ} (hr : IsLaw r) (hq : IsLaw q) :
    dv r q * Real.log 2 = db (r true - r false) (q true - q false) := by
  have h1 := hr.sum_one
  have h2 := hq.sum_one
  rw [Fintype.sum_bool] at h1 h2
  rw [dv_mul_log, Fintype.sum_bool]
  unfold db
  have e1 : 1 + (r true - r false) = 2 * r true := by linarith
  have e2 : 1 - (r true - r false) = 2 * r false := by linarith
  have e3 : 1 + (q true - q false) = 2 * q true := by linarith
  have e4 : 1 - (q true - q false) = 2 * q false := by linarith
  rw [e1, e2, e3, e4, mul_div_mul_left _ _ two_ne_zero, mul_div_mul_left _ _ two_ne_zero]; ring

lemma bias_le {r : Bool → ℝ} (hr : IsLaw r) : |r true - r false| ≤ 1 := by
  have h1 := hr.sum_one
  rw [Fintype.sum_bool] at h1
  rw [abs_le]
  exact ⟨by linarith [hr.nonneg true], by linarith [hr.nonneg false]⟩

lemma out_bias (P : Bool → ℝ) (p : ℝ) :
    out P (bsc p) true - out P (bsc p) false = (1 - 2 * p) * (P true - P false) := by
  simp [out, bsc]; ring

/-- The comparison (6) for binary symmetric observations, with `L = 1 / (1 - ρ²)`. -/
lemma bsc_compares {p₁ p₂ : ℝ} (h0 : 0 < p₁) (h1 : p₁ < p₂) (h2 : p₂ < 1 / 2) :
    Compares (bsc p₁) (bsc p₂) (unif Bool) (fun _ => ())
      (1 / (1 - ((1 - 2 * p₂) / (1 - 2 * p₁)) ^ 2)) := by
  intro _ P r hP hr _ _
  have c1 := bsc_isChannel h0.le (by linarith : p₁ ≤ 1)
  have c2 := bsc_isChannel (by linarith : 0 ≤ p₂) (by linarith : p₂ ≤ 1)
  have hg : ∀ x, gapAt (bsc p₁) (unif Bool) x = 0 := fun x =>
    gapAt_eq_zero c1 (bsc_capacityAchieving h0.le (by linarith)) (by rw [unif_bool]; norm_num)
  simp only [hg, mul_zero, sum_const_zero, add_zero, out_unif_bsc]
  set ρ := (1 - 2 * p₂) / (1 - 2 * p₁)
  have d1 : 0 < 1 - 2 * p₁ := by linarith
  have ρ0 : 0 ≤ ρ := div_nonneg (by linarith) d1.le
  have ρ1 : ρ < 1 := by rw [div_lt_one d1]; linarith
  have ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key := bias_inequality ρ0 ρ1 (bias_le (out_isLaw hP c1)) (bias_le hr)
  have e : ρ * (out P (bsc p₁) true - out P (bsc p₁) false) =
      out P (bsc p₂) true - out P (bsc p₂) false := by
    rw [out_bias, out_bias, ← mul_assoc, div_mul_cancel₀ _ d1.ne']
  have u0 : (0 : ℝ) = unif Bool true - unif Bool false := by simp [unif]
  rw [e, ← dv_bool hr (out_isLaw hP c2), u0, ← dv_bool hr isLaw_unif_bool,
    ← dv_bool (out_isLaw hP c1) isLaw_unif_bool, ← sub_mul, ← mul_assoc] at key
  have key := le_of_mul_le_mul_right key l2
  rw [one_div_mul_eq_div, ← sub_le_iff_le_add', le_div_iff₀' ρ2]
  exact key

section
variable {p₁ p₂ : ℝ} (h0 : 0 < p₁) (h1 : p₁ < p₂) (h2 : p₂ < 1 / 2)
include h0 h1 h2

/-- The one-auxiliary threshold for binary symmetric observations. -/
theorem bsc_threshold_le (R : ℝ) : threshold (prim (bsc p₁) (bsc p₂)) R ≤
    1 - RelayInitialSlope.h2 p₁ + ((1 - 2 * p₂) / (1 - 2 * p₁)) ^ 2 * R := by
  have d1 : 0 < 1 - 2 * p₁ := by linarith
  have h := threshold_le_of_compares (bsc_isChannel h0.le (by linarith))
    (bsc_isChannel (by linarith) (by linarith)) (bsc_degraded h1.le h2)
    (bsc_capacityAchieving h0.le (by linarith)) (bsc_compares h0 h1 h2) (by
      have ρ0 : 0 ≤ (1 - 2 * p₂) / (1 - 2 * p₁) := div_nonneg (by linarith) d1.le
      have ρ1 : (1 - 2 * p₂) / (1 - 2 * p₁) < 1 := by rw [div_lt_one d1]; linarith
      rw [le_div_iff₀ (by nlinarith)]; nlinarith)
    (cY := fun _ => ()) (cZ := fun _ => ()) (fun _ _ _ => rfl) (fun _ _ _ => rfl) R
  rw [mutInfo_bsc h0.le (by linarith), one_div_one_div, sub_sub_cancel] at h
  exact h

/-- **The explicit binary bound (2).** If the relay hears the noisier signal, each bit it sends is
worth at most `ρ²` bits, where `ρ = (1 - 2 p₂) / (1 - 2 p₁)`. -/
theorem bsc_capacity_le {R : ℝ} (hR : 0 ≤ R) : capacity (bsc p₁) (bsc p₂) R ≤
    1 - RelayInitialSlope.h2 p₁ + ((1 - 2 * p₂) / (1 - 2 * p₁)) ^ 2 * R :=
  (capacity_le_threshold (bsc_isChannel h0.le (by linarith)) (bsc_isChannel (by linarith)
    (by linarith)) hR).trans (bsc_threshold_le h0 h1 h2 R)

/-- Above the line of slope `ρ²` the one-auxiliary exponent is positive. -/
theorem bsc_exponent_pos {R r : ℝ}
    (hr : 1 - RelayInitialSlope.h2 p₁ + ((1 - 2 * p₂) / (1 - 2 * p₁)) ^ 2 * R < r) :
    0 < exponent (prim (bsc p₁) (bsc p₂)) r R :=
  (exponent_pos_iff (prim_isRelayChannel (bsc_isChannel h0.le (by linarith))
    (bsc_isChannel (by linarith) (by linarith))) r R).2 ((bsc_threshold_le h0 h1 h2 R).trans_lt hr)

end

/-- Crossovers `1/8` at the receiver and `1/4` at the relay give the slope `4/9`. -/
theorem bsc_example {R : ℝ} (hR : 0 ≤ R) :
    capacity (bsc (1 / 8)) (bsc (1 / 4)) R ≤ 1 - h2 (1 / 8) + 4 / 9 * R := by
  have h := bsc_capacity_le (p₁ := 1 / 8) (p₂ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) hR
  norm_num at h ⊢
  exact h

end RelayInitialSlope
