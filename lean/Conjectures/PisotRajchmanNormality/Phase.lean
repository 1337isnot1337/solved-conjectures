import Conjectures.PisotRajchmanNormality.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# The exponential `e(t) = exp(2πit)`
-/

open MeasureTheory Filter Topology Finset

namespace PisotRajchmanNormality

/-- `e(t) = exp(2πit)`. -/
noncomputable def ex (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

@[fun_prop]
lemma continuous_ex : Continuous ex := by unfold ex; fun_prop

lemma ex_eq (t : ℝ) : ex t = Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
  unfold ex; congr 1; push_cast; ring

@[simp] lemma norm_ex (t : ℝ) : ‖ex t‖ = 1 := by
  rw [ex_eq, Complex.norm_exp_ofReal_mul_I]

@[simp] lemma ex_zero : ex 0 = 1 := by simp [ex]

lemma ex_add (s t : ℝ) : ex (s + t) = ex s * ex t := by
  unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ex_int (n : ℤ) : ex n = 1 := by
  unfold ex
  rw [Complex.exp_eq_one_iff]
  exact ⟨n, by push_cast; ring⟩

lemma ex_add_int (t : ℝ) (n : ℤ) : ex (t + n) = ex t := by rw [ex_add, ex_int, mul_one]

lemma ex_neg (t : ℝ) : ex (-t) = starRingEnd ℂ (ex t) := by
  unfold ex
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

lemma ex_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, ex_add, ih]

lemma norm_ex_sub_le (s t : ℝ) : ‖ex s - ex t‖ ≤ 2 * Real.pi * |s - t| := by
  have h1 : ex s - ex t = ex t * (ex (s - t) - 1) := by
    rw [mul_sub, ← ex_add]; congr 2 <;> ring_nf
  rw [h1, norm_mul, norm_ex, one_mul]
  have h2 : ex (s - t) = Complex.exp (Complex.I * ((2 * Real.pi * (s - t) : ℝ) : ℂ)) := by
    rw [ex_eq, mul_comm]
  rw [h2]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]

lemma ex_eq_one_iff (t : ℝ) : ex t = 1 ↔ ∃ n : ℤ, t = n := by
  constructor
  · intro h
    unfold ex at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
    refine ⟨n, ?_⟩
    have h1 : (2 * Real.pi * Complex.I : ℂ) * (t : ℂ) = (2 * Real.pi * Complex.I) * (n : ℂ) := by
      rw [hn]; ring
    have h2 := mul_left_cancel₀ Complex.two_pi_I_ne_zero h1
    exact_mod_cast h2
  · rintro ⟨n, rfl⟩; exact ex_int n

lemma mFourier_coe {κ : Type*} [Fintype κ] (k : κ → ℤ) (u : κ → ℝ) :
    UnitAddTorus.mFourier k (fun j => (u j : UnitAddCircle)) = ex (∑ j, k j * u j) := by
  rw [ex_sum]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  refine prod_congr rfl fun j _ => ?_
  rw [fourier_coe_apply]
  unfold ex; congr 1; push_cast; ring

/-- The Riemann–Lebesgue lemma for a real integrable density. -/
lemma tendsto_integral_ex_mul (f : ℝ → ℝ) :
    Tendsto (fun w : ℝ => ∫ v : ℝ, ex (w * v) * (f v : ℂ)) (cocompact ℝ) (𝓝 0) := by
  have h := (Real.tendsto_integral_exp_smul_cocompact (fun v => (f v : ℂ))).comp
    (Homeomorph.neg ℝ).isClosedEmbedding.tendsto_cocompact
  refine h.congr fun w => ?_
  simp only [Function.comp, Homeomorph.coe_neg]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  rw [Real.fourierChar_apply]
  unfold ex; congr 2; push_cast; ring

end PisotRajchmanNormality
