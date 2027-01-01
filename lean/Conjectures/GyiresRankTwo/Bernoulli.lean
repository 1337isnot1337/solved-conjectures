import Conjectures.GyiresRankTwo.Analytic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Laws of sums of independent Bernoulli variables

The law is a finite sum over subsets. The main estimate bounds the probability that two
independent such sums agree by `e^{-s} I₀(s)`, where `s` is the total variance.
-/

namespace GyiresRankTwo

open Real Finset MeasureTheory
open scoped Nat

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The probability that exactly the trials in `S` succeed. -/
def wt (p : ι → ℝ) (S : Finset ι) : ℝ := (∏ i ∈ S, p i) * ∏ i ∈ Sᶜ, (1 - p i)

/-- The probability of `j` successes. -/
def law (p : ι → ℝ) (j : ℕ) : ℝ := ∑ S ∈ univ.powersetCard j, wt p S

lemma wt_nonneg {p : ι → ℝ} (h : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (S : Finset ι) : 0 ≤ wt p S :=
  mul_nonneg (prod_nonneg fun i _ => (h i).1)
    (prod_nonneg fun i _ => sub_nonneg.mpr (h i).2)

lemma law_nonneg {p : ι → ℝ} (h : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (j : ℕ) : 0 ≤ law p j :=
  sum_nonneg fun S _ => wt_nonneg h S

lemma sum_powerset_wt (p : ι → ℝ) : ∑ S : Finset ι, wt p S = 1 := by
  have := prod_add p (fun i => 1 - p i) univ
  simp only [add_sub_cancel, prod_const_one, powerset_univ] at this
  rw [this]
  refine sum_congr rfl fun S _ => ?_
  rw [wt, compl_eq_univ_sdiff]

/-- Sums against the law are sums over subsets. -/
lemma sum_law_mul (p : ι → ℝ) (f : ℕ → ℝ) :
    ∑ j ∈ range (Fintype.card ι + 1), law p j * f j = ∑ S : Finset ι, wt p S * f S.card := by
  rw [← powerset_univ, sum_powerset, card_univ]
  refine sum_congr rfl fun j _ => ?_
  rw [law, sum_mul]
  refine sum_congr rfl fun S hS => ?_
  rw [(mem_powersetCard.mp hS).2]

lemma sum_law (p : ι → ℝ) : ∑ j ∈ range (Fintype.card ι + 1), law p j = 1 := by
  have := sum_law_mul p fun _ => 1
  simpa only [mul_one, sum_powerset_wt] using this

lemma law_eq_zero {p : ι → ℝ} {j : ℕ} (h : Fintype.card ι < j) : law p j = 0 := by
  rw [law, powersetCard_eq_empty.mpr (by rwa [card_univ]), sum_empty]

/-- The characteristic function of the number of successes. -/
noncomputable def cf (p : ι → ℝ) (θ : ℝ) : ℂ :=
  ∏ i, ((p i : ℂ) * Complex.exp (θ * Complex.I) + (1 - p i))

lemma cf_eq (p : ι → ℝ) (θ : ℝ) :
    cf p θ = ∑ S : Finset ι, (wt p S : ℂ) * Complex.exp ((S.card * θ : ℝ) * Complex.I) := by
  rw [cf, prod_add, powerset_univ]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_mul_distrib, prod_const, ← Complex.exp_nat_mul, wt, compl_eq_univ_sdiff]
  push_cast
  ring_nf

omit [DecidableEq ι] in
lemma norm_cf_le {p : ι → ℝ} (_h : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) :
    ‖cf p θ‖ ≤ exp (-(∑ i, p i * (1 - p i)) * (1 - cos θ)) := by
  rw [cf, norm_prod, neg_mul, sum_mul, ← sum_neg_distrib, exp_sum]
  refine prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  have c := cos_sq_add_sin_sq θ
  have sq : ‖(p i : ℂ) * Complex.exp (θ * Complex.I) + (1 - p i)‖ ^ 2
      = 1 - 2 * (p i * (1 - p i) * (1 - cos θ)) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    linear_combination p i ^ 2 * c
  have le : ‖(p i : ℂ) * Complex.exp (θ * Complex.I) + (1 - p i)‖ ^ 2
      ≤ exp (-(p i * (1 - p i) * (1 - cos θ))) ^ 2 := by
    rw [sq, ← exp_nat_mul]
    have := add_one_le_exp (-(2 * (p i * (1 - p i) * (1 - cos θ))))
    push_cast
    rw [mul_neg]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (exp_pos _).le).mp le

lemma integral_cos_int {m : ℤ} (hm : m ≠ 0) : ∫ θ in -π..π, cos (m * θ) = 0 := by
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) this, integral_cos,
    mul_neg, sin_neg, sin_int_mul_pi]
  simp

/-- Fourier inversion at zero for the difference of two independent counts. -/
lemma sum_law_law (a : ι → ℝ) (b : κ → ℝ) :
    ∑ S : Finset ι, ∑ T : Finset κ, (if S.card = T.card then wt a S * wt b T else 0)
      = (2 * π)⁻¹ * ∫ θ in -π..π, (cf a θ * starRingEnd ℂ (cf b θ)).re := by
  have e : ∀ θ : ℝ, (cf a θ * starRingEnd ℂ (cf b θ)).re
      = ∑ S : Finset ι, ∑ T : Finset κ,
        wt a S * wt b T * cos (((S.card : ℤ) - T.card : ℤ) * θ) := by
    intro θ
    rw [cf_eq, cf_eq, map_sum, sum_mul_sum, Complex.re_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [Complex.re_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    rw [show (wt a S : ℂ) * Complex.exp ((S.card * θ : ℝ) * Complex.I)
          * ((wt b T : ℂ) * Complex.exp ((T.card * θ : ℝ) * -Complex.I))
        = ((wt a S * wt b T : ℝ) : ℂ)
          * Complex.exp ((((S.card : ℤ) - T.card : ℤ) * θ : ℝ) * Complex.I) by
      push_cast
      rw [mul_mul_mul_comm, ← Complex.exp_add]
      ring_nf]
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp_rw [e]
  have int : ∀ (S : Finset ι) (T : Finset κ), IntervalIntegrable
      (fun θ => wt a S * wt b T * cos (((S.card : ℤ) - T.card : ℤ) * θ)) volume (-π) π :=
    fun S T => Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_finsetSum, mul_sum]
  swap
  · intro S _
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  refine sum_congr rfl fun S _ => ?_
  rw [intervalIntegral.integral_finsetSum fun T _ => int S T, mul_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [intervalIntegral.integral_const_mul]
  split
  · next h =>
    have : ((S.card : ℤ) - T.card : ℤ) = 0 := by rw [h, sub_self]
    simp only [this, Int.cast_zero, zero_mul, cos_zero, intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
    have := pi_pos
    field_simp
    ring
  · next h =>
    have : ((S.card : ℤ) - T.card : ℤ) ≠ 0 := by
      intro c
      exact h (by omega)
    rw [integral_cos_int this, mul_zero, mul_zero]

lemma integral_cos_even (m : ℕ) :
    ∫ θ in -π..π, cos θ ^ (2 * m) = 2 * π * ((2 * m) ! / (4 ^ m * (m ! : ℝ) ^ 2)) := by
  induction m with
  | zero => simp [two_mul]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, integral_cos_pow, ih, cos_neg, sin_neg, sin_pi,
      cos_pi, neg_zero, mul_zero, sub_zero, zero_div, zero_add]
    rw [Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m), Nat.factorial_succ m, pow_succ]
    push_cast
    field_simp
    ring

lemma integral_cos_odd (m : ℕ) : ∫ θ in -π..π, cos θ ^ (2 * m + 1) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, integral_cos_pow, ih, sin_neg, sin_pi]
    simp

lemma integral_exp_cos (s : ℝ) : ∫ θ in -π..π, exp (s * cos θ) = 2 * π * I0 s := by
  have h : HasSum (fun j : ℕ => ∫ θ in -π..π, (s * cos θ) ^ j / (j ! : ℝ))
      (∫ θ in -π..π, exp (s * cos θ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun j _ => |s| ^ j / (j ! : ℝ))
      (fun j => (by fun_prop : Continuous _).aestronglyMeasurable)
      (fun j => Filter.Eventually.of_forall fun θ _ => ?_)
      (Filter.Eventually.of_forall fun θ _ => summable_exp _) intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ => ?_)
    · rw [norm_div, norm_pow, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ j !)]
      have : ‖cos θ‖ ≤ 1 := by
        rw [Real.norm_eq_abs]
        exact abs_cos_le_one θ
      rw [Real.norm_eq_abs s]
      gcongr
      exact mul_le_of_le_one_right (abs_nonneg s) this
    · rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (s * cos θ)
  have term : ∀ j : ℕ, ∫ θ in -π..π, (s * cos θ) ^ j / (j ! : ℝ)
      = s ^ j / (j ! : ℝ) * ∫ θ in -π..π, cos θ ^ j := by
    intro j
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [mul_pow]
    ring
  simp_rw [term] at h
  have even : HasSum (fun m => 2 * π * (cI m * s ^ (2 * m)))
      (∫ θ in -π..π, exp (s * cos θ)) := by
    have inj : Function.Injective fun m : ℕ => 2 * m := fun a b h => by
      simp only at h
      omega
    have := (inj.hasSum_iff (f := fun j => s ^ j / (j ! : ℝ) * ∫ θ in -π..π, cos θ ^ j)
      (fun j hj => ?_)).mpr h
    · refine this.congr_fun fun m => ?_
      simp only [Function.comp_apply]
      rw [integral_cos_even, cI]
      have : ((2 * m) ! : ℝ) ≠ 0 := by positivity
      field_simp
    · rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
      · exact absurd ⟨m, rfl⟩ hj
      · rw [integral_cos_odd, mul_zero]
  exact even.unique (((summable_I0 s).hasSum).mul_left (2 * π))

/-- Two independent counts agree with probability at most `e^{-s} I₀(s)`. -/
theorem agree_le {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ S : Finset ι, ∑ T : Finset κ, (if S.card = T.card then wt a S * wt b T else 0)
      ≤ exp (-(∑ i, a i * (1 - a i) + ∑ i, b i * (1 - b i)))
        * I0 (∑ i, a i * (1 - a i) + ∑ i, b i * (1 - b i)) := by
  set s := ∑ i, a i * (1 - a i) + ∑ i, b i * (1 - b i) with hs
  rw [sum_law_law]
  have ca : Continuous (cf a) := by
    unfold cf
    fun_prop
  have cb : Continuous (cf b) := by
    unfold cf
    fun_prop
  have le : ∫ θ in -π..π, (cf a θ * starRingEnd ℂ (cf b θ)).re
      ≤ ∫ θ in -π..π, exp (-s) * exp (s * cos θ) := by
    refine intervalIntegral.integral_mono_on (by linarith [pi_pos])
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ => ?_
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    refine (mul_le_mul (norm_cf_le ha θ) (norm_cf_le hb θ) (norm_nonneg _)
      (exp_pos _).le).trans_eq ?_
    rw [← exp_add, ← exp_add, hs]
    ring_nf
  rw [intervalIntegral.integral_const_mul, integral_exp_cos] at le
  have := pi_pos
  calc (2 * π)⁻¹ * ∫ θ in -π..π, (cf a θ * starRingEnd ℂ (cf b θ)).re
      ≤ (2 * π)⁻¹ * (exp (-s) * (2 * π * I0 s)) :=
        mul_le_mul_of_nonneg_left le (by positivity)
    _ = exp (-s) * I0 s := by field_simp

end GyiresRankTwo
