import Conjectures.BscReliability.Pair
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The channel constants

For crossover `0 < p < 1/2`: `z = 2√(p(1-p))`, `t = √p/(√p+√(1-p))`, `q = z/(1+z) = 2t(1-t)`,
`a = 1 - log₂(1+z)`, the critical rate `R_c = 1 - h(t)` and `E_c = D(t‖p) = a - R_c`, with binary
entropy `h` and binary relative entropy `D` in bits.
-/

namespace BscReliability

open Real InformationTheory

/-- Binary entropy in bits. -/
noncomputable def hb (x : ℝ) : ℝ := binEntropy x / log 2

/-- Binary relative entropy `D(a‖b)` in bits. -/
noncomputable def klBits (a b : ℝ) : ℝ := a * logb 2 (a / b) + (1 - a) * logb 2 ((1 - a) / (1 - b))

/-- `t = √p/(√p+√(1-p))`. -/
noncomputable def tt (p : ℝ) : ℝ := sqrt p / (sqrt p + sqrt (1 - p))

/-- `q = z/(1+z)`. -/
noncomputable def qq (p : ℝ) : ℝ := z p / (1 + z p)

/-- `a = 1 - log₂(1+z)`. -/
noncomputable def aa (p : ℝ) : ℝ := 1 - logb 2 (1 + z p)

/-- The critical rate `R_c = 1 - h(t)`. -/
noncomputable def Rc (p : ℝ) : ℝ := 1 - hb (tt p)

/-- The critical exponent `E_c = D(t‖p)`. -/
noncomputable def Ec (p : ℝ) : ℝ := klBits (tt p) p

lemma klBits_eq_klFun {a b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    klBits a b = (b * klFun (a / b) + (1 - b) * klFun ((1 - a) / (1 - b))) / log 2 := by
  have h1 : 1 - b ≠ 0 := by linarith
  unfold klBits logb klFun
  field_simp
  ring

lemma klBits_nonneg {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b < 1) :
    0 ≤ klBits a b := by
  rw [klBits_eq_klFun hb0 hb1]
  have h1 : 0 < 1 - b := by linarith
  apply div_nonneg _ (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  exact add_nonneg (mul_nonneg hb0.le (klFun_nonneg (div_nonneg ha0 hb0.le)))
    (mul_nonneg h1.le (klFun_nonneg (div_nonneg (by linarith) h1.le)))

lemma tt_mem {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < tt p ∧ tt p < 1 := by
  have a : 0 < sqrt p := sqrt_pos.2 hp0
  have b : 0 < sqrt (1 - p) := sqrt_pos.2 (by linarith)
  unfold tt
  exact ⟨div_pos a (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

lemma Ec_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 ≤ Ec p :=
  klBits_nonneg (tt_mem hp0 hp1).1.le (tt_mem hp0 hp1).2.le hp0 hp1

/-- `q = 2t(1-t)`. -/
lemma qq_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : qq p = 2 * tt p * (1 - tt p) := by
  have a : 0 < sqrt p := sqrt_pos.2 hp0
  have b : 0 < sqrt (1 - p) := sqrt_pos.2 (by linarith)
  have ha : sqrt p ^ 2 = p := sq_sqrt hp0.le
  have hb' : sqrt (1 - p) ^ 2 = 1 - p := sq_sqrt (by linarith)
  have hz : z p = 2 * (sqrt p * sqrt (1 - p)) := by
    unfold z; rw [sqrt_mul hp0.le]
  have hs : sqrt p + sqrt (1 - p) ≠ 0 := by linarith
  have hsq : (sqrt p + sqrt (1 - p)) ^ 2 = 1 + z p := by rw [hz]; nlinarith
  unfold qq tt
  rw [← hsq]
  field_simp
  rw [hz]; ring

/-- `E_c = a - R_c`, i.e. `D(t‖p) = h(t) - log₂(1+z)`. -/
lemma Ec_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : Ec p = aa p - Rc p := by
  have a : 0 < sqrt p := sqrt_pos.2 hp0
  have b : 0 < sqrt (1 - p) := sqrt_pos.2 (by linarith)
  have ha : sqrt p ^ 2 = p := sq_sqrt hp0.le
  have hb' : sqrt (1 - p) ^ 2 = 1 - p := sq_sqrt (by linarith)
  set s := sqrt p + sqrt (1 - p) with hsdef
  have hs : 0 < s := by linarith
  have hz : z p = 2 * (sqrt p * sqrt (1 - p)) := by
    unfold z; rw [sqrt_mul hp0.le]
  have hsq : s ^ 2 = 1 + z p := by rw [hz, hsdef]; nlinarith
  have h1t : 1 - tt p = sqrt (1 - p) / s := by
    unfold tt; rw [← hsdef]; field_simp; ring
  have hlt : log (tt p) = log p / 2 - log s := by
    unfold tt; rw [← hsdef, log_div a.ne' hs.ne', log_sqrt hp0.le]
  have hl1t : log (1 - tt p) = log (1 - p) / 2 - log s := by
    rw [h1t, log_div b.ne' hs.ne', log_sqrt (by linarith)]
  have hlz : log (1 + z p) = 2 * log s := by rw [← hsq, log_pow]; norm_num
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  unfold Ec aa Rc hb klBits logb
  rw [binEntropy, log_inv, log_inv, log_div (tt_mem hp0 hp1).1.ne' hp0.ne',
    log_div (by linarith [(tt_mem hp0 hp1).2]) (by linarith), hlt, hl1t, hlz]
  field_simp
  ring

end BscReliability
