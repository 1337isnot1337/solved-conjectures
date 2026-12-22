import Conjectures.TutteGrowth.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform control up to field one

For |c| < 1 every factor stays positive. The bound on its logarithm
is proportional to the class size. Summing gives a bound proportional
to the order of the graph and independent of the edge subset.
-/

namespace TutteGrowth
open Real Set Finset
open scoped Classical

theorem abs_log_one_add_mul_pow_sub_le {c z : ℝ} {s : ℕ}
    (hc : |c| < 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    |Real.log (1 + c * z ^ s) - Real.log (1 + c)| ≤ (|c| / (1 - |c|)) * s * (1 - z) := by
  have h1c : 0 < 1 - |c| := sub_pos.mpr hc
  have hzs0 : 0 ≤ z ^ s := pow_nonneg hz0 s
  have hzs1 : z ^ s ≤ 1 := pow_le_one₀ hz0 hz1
  have hpow_bound : 1 - z ^ s ≤ (s : ℝ) * (1 - z) := by
    clear hzs0 hzs1
    induction s with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith only [ih, mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (n := k) hz0 hz1)) (sub_nonneg.mpr hz1)]
  have hlow : ∀ u ∈ Icc (z ^ s) 1, 1 - |c| ≤ 1 + c * u := by
    intro u hu
    have : |c * u| ≤ |c| := by
      rw [abs_mul, abs_of_nonneg (le_trans hzs0 hu.1)]
      nlinarith [abs_nonneg c, hu.2]
    linarith [neg_abs_le (c * u)]
  have hderiv : ∀ u ∈ Icc (z ^ s) 1,
      HasDerivAt (fun t => Real.log (1 + c * t)) (c / (1 + c * u)) u := by
    intro u hu
    have hpos : 0 < 1 + c * u := lt_of_lt_of_le h1c (hlow u hu)
    have ha : HasDerivAt (fun t => 1 + c * t) c u := by
      simpa using ((hasDerivAt_id u).const_mul c).const_add 1
    exact ha.log (ne_of_gt hpos)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => Real.log (1 + c * t)) (f' := fun u => c / (1 + c * u))
    (s := Icc (z ^ s) 1) (C := |c| / (1 - |c|))
    (fun u hu => (hderiv u hu).hasDerivWithinAt)
    (fun u hu => by
      have hpos : 0 < 1 + c * u := lt_of_lt_of_le h1c (hlow u hu)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
      exact div_le_div_of_nonneg_left (abs_nonneg c) h1c (hlow u hu))
    (convex_Icc _ _)
    (right_mem_Icc.mpr hzs1) (left_mem_Icc.mpr hzs1)
  rw [mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (z ^ s) 1,
      abs_of_nonneg (sub_nonneg.mpr hzs1)] at hmvt
  have hC0 : 0 ≤ |c| / (1 - |c|) := div_nonneg (abs_nonneg c) (le_of_lt h1c)
  calc |Real.log (1 + c * z ^ s) - Real.log (1 + c)|
      ≤ |c| / (1 - |c|) * (1 - z ^ s) := hmvt
    _ ≤ |c| / (1 - |c|) * ((s : ℝ) * (1 - z)) := mul_le_mul_of_nonneg_left hpow_bound hC0
    _ = |c| / (1 - |c|) * s * (1 - z) := by ring

lemma log_ratio_iff_exp {x y L : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |log x - log y| ≤ L ↔ exp (-L)*y ≤ x ∧ x ≤ exp L*y := by
  rw [← log_le_log_iff (mul_pos (exp_pos _) hy) hx,
      ← log_le_log_iff hx (mul_pos (exp_pos _) hy),log_mul (exp_pos _).ne' hy.ne',
      log_mul (exp_pos _).ne' hy.ne',log_exp,log_exp,abs_le]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

variable {V : Type*} [Fintype V] {w c z : ℝ}

omit [Fintype V] in
lemma fac_pos_of_abs (hc : |c| < 1) (h : z ∈ Icc (0:ℝ) 1) (X : Finset V) :
    0 < fac c (fun _ ↦ z) X := by
  have ha : |c*z^X.card| ≤ |c| := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg h.1 _)]
    exact mul_le_of_le_one_right (abs_nonneg c) (pow_le_one₀ h.1 h.2)
  rw [fac_uniform]
  linarith only [ha,hc,neg_abs_le (c*z^X.card)]

lemma full_pos_of_abs (hc : |c| < 1) (h : z ∈ Icc (0:ℝ) 1) (s : Setoid V) :
    0 < full c (fun _ ↦ z) s := prod_pos (fun X _ ↦ fac_pos_of_abs hc h X)

lemma Z_pos_of_abs (hw : 0 ≤ w) (hc : |c| < 1) (h : z ∈ Icc (0:ℝ) 1)
    (s : Setoid V) (E : Finset (Sym2 V)) : 0 < Z w c s E (fun _ ↦ z) := by
  unfold Z cs
  apply sum_pos'
  · exact fun F _ ↦ mul_nonneg (pow_nonneg hw _) (full_pos_of_abs hc h _).le
  · refine ⟨∅,mem_powerset.mpr (empty_subset E),?_⟩
    simpa using full_pos_of_abs hc h s

lemma log_full_close (hc : |c| < 1) (h : z ∈ Icc (0:ℝ) 1) (s : Setoid V) :
    |log (full c (fun _ ↦ z) s) - log (full c (fun _ ↦ 1) s)| ≤
      (|c|/(1-|c|)) * Fintype.card V * (1-z) := by
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  unfold full
  rw [Real.log_prod (fun X _ ↦ (fac_pos_of_abs hc h X).ne'),
      Real.log_prod (fun X _ ↦ (fac_pos_of_abs hc h1 X).ne'),← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← classes_size s, Nat.cast_sum, mul_sum, sum_mul]
  refine sum_le_sum fun X _ ↦ ?_
  rw [fac_uniform,fac_uniform,one_pow,mul_one]
  exact abs_log_one_add_mul_pow_sub_le hc h.1 h.2

theorem log_Z_close (hw : 0 ≤ w) (hc : |c| < 1) (h : z ∈ Icc (0:ℝ) 1)
    (s : Setoid V) (E : Finset (Sym2 V)) :
    |log (Z w c s E (fun _ ↦ z)) - log (Z w c s E (fun _ ↦ 1))| ≤
      (|c|/(1-|c|)) * Fintype.card V * (1-z) := by
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have e (r : Setoid V) := (log_ratio_iff_exp (full_pos_of_abs hc h r)
    (full_pos_of_abs hc h1 r)).mp (log_full_close hc h r)
  apply (log_ratio_iff_exp (Z_pos_of_abs hw hc h s E) (Z_pos_of_abs hw hc h1 s E)).mpr
  unfold Z
  rw [← cs_mul,← cs_mul]
  exact ⟨cs_mono hw fun _ _ ↦ (e _).1, cs_mono hw fun _ _ ↦ (e _).2⟩

theorem pressure_close [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hw : 0 ≤ w) (hc : |c| < 1) (h : z ∈ Icc (0:ℝ) 1) :
    |pressure G w c z - pressure G w c 1| ≤ (|c|/(1-|c|)) * (1-z) := by
  have hn : 0 < (Fintype.card V : ℝ) := by positivity
  unfold pressure
  rw [← sub_div,abs_div,abs_of_pos hn,div_le_iff₀ hn]
  apply (log_Z_close hw hc h ⊥ G.edgeFinset).trans
  exact le_of_eq (by ring)

end TutteGrowth
