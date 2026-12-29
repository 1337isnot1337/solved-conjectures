import Mathlib
import Definitions.Def_Prove2MePrimeFactorFluctuations
set_option autoImplicit false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.style.longLine false

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b, the
modules in the import closure of lean/Conjectures/PomeranceSarkozySourceFluctuations.lean
(PomeranceSarkozy* files), curated by OpenAI Codex and Cinna Davis (discovery issue #480). The
conjecture is Pomerance and Sarkozy's refinement following Theorem 3.2 of P. Erdos, C. Pomerance and
A. Sarkozy, "On locally repeated values of certain arithmetic functions. III", Proc. Amer. Math.
Soc. 101 (1987). Used under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Changes for Prove2Me (backport to Lean v4.33.1 / Mathlib 0df444a3): `module` and import lines
removed and each module wrapped in a `section`; added at the top, because this Mathlib lacks them:
`Real.tendsto_sin_div_nhdsNE_zero` and `MeasureTheory.Measure.uniformOfFinset` with its `_apply`
lemma; in this Mathlib `ProbabilityMeasure.map` takes a measurability proof rather than the
function, so the 14 push-forwards are written `.map (f := g) h`, with `h` from
`Measurable.of_discrete` (on ℕ) or from the hypotheses `hf`, `hg`; `Finset.prod_le_one₀` renamed
`Finset.prod_le_one`; seven `convert` tails also try `rfl` (or `with_reducible_and_instances rfl`)
on leftover goals, and one in `hasDerivAt_reciprocalLog` is closed by `simp [one_div]`; a space is
inserted after `≤`/`<` before a letter, where `import Mathlib` notations would capture it.
The final theorem `solution` is new: it identifies the platform's `proportion`, `quarterRoot` and
`gaussianCDF` with the empirical distribution function of the repository's quarter-root
statistic and the distribution function of `gaussianReal 0 (1/√π)`, and applies the portmanteau
theorem to `source_arithmetic_quarter_gaussian`.
-/

-- ===== backports for Mathlib 0df444a (written for this port) =====
section
theorem Real.tendsto_sin_div_nhdsNE_zero :
    Filter.Tendsto (fun x : ℝ => Real.sin x / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  have h := Real.continuous_sinc.tendsto 0
  rw [Real.sinc_zero] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact Real.sinc_of_ne_zero hx
end

section
open MeasureTheory
open scoped ENNReal

/-- Backport: the uniform measure on a finite set. -/
noncomputable def MeasureTheory.Measure.uniformOfFinset {α : Type*} [MeasurableSpace α]
    (s : Finset α) : Measure α :=
  ((s.card : ℝ≥0∞)⁻¹) • ∑ a ∈ s, Measure.dirac a

theorem MeasureTheory.Measure.uniformOfFinset_apply {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset α) (A : Set α) [DecidablePred (· ∈ A)] :
    Measure.uniformOfFinset s A = ((s.filter (· ∈ A)).card : ℝ≥0∞) / s.card := by
  unfold Measure.uniformOfFinset
  rw [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  simp only [Measure.dirac_apply, Set.indicator_apply, Pi.one_apply]
  rw [Finset.sum_boole, ENNReal.div_eq_inv_mul]
end

-- ===== from lean/Conjectures/PomeranceSarkozyGrowingCutoffs.lean =====
section
namespace PomeranceSarkozy

open Filter Topology
open scoped NNReal

/-- Parameters of the growing arithmetic sample and its independent Poisson model. -/
noncomputable def psL (X : ℕ) : ℝ := Real.log (Real.log X)

noncomputable def psH (X : ℕ) : ℕ := ⌊10 * psL X⌋₊
noncomputable def psY (X : ℕ) : ℕ := ⌊psL X ^ 6⌋₊
noncomputable def psZ (X : ℕ) : ℝ := (X : ℝ) ^ (1 / psL X ^ 6 : ℝ)
noncomputable def psR (X : ℕ) : ℕ := ⌊psL X ^ 3⌋₊
noncomputable def psStart (X : ℕ) : ℕ := ⌈Real.sqrt X⌉₊
noncomputable def psLength (X : ℕ) : ℕ := X + 1 - psStart X

noncomputable def psOffsets (X : ℕ) : Finset ℕ := Finset.Icc 1 (psH X)
noncomputable def psPrimes (X : ℕ) : Finset ℕ := (Finset.Ioc (psY X) ⌊psZ X⌋₊).filter Nat.Prime
noncomputable def psRate (X : ℕ) : ℝ≥0 := ∑ p ∈ psPrimes X, (p : ℝ≥0)⁻¹

theorem psL_tendsto : Tendsto psL atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyMangoldtFloor.lean =====
section
namespace PomeranceSarkozy

open Finset ArithmeticFunction
open scoped BigOperators

/-- The finite convolution underlying the reciprocal-prime estimate:
the divisor-sum logarithm can be counted by its positive multiples. -/
theorem mangoldt_floor_sum_eq (N : ℕ) :
    (∑ j ∈ Finset.range N,Real.log ((j+1:ℕ):ℝ)) =
      ∑ d ∈ Finset.range (N+1),ArithmeticFunction.vonMangoldt d*((N/d:ℕ):ℝ) := by
  have hdiv (j : ℕ) (hj : j∈Finset.range N) :
      (j+1).divisors=(Finset.range (N+1)).filter (fun d => d∣j+1) := by
    ext d
    constructor
    · intro h
      have hh := Nat.mem_divisors.mp h
      have hd := Nat.le_of_dvd (by omega : 0< j+1) hh.1
      have hj' := Finset.mem_range.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hh.1⟩
    · intro h
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp h).2,by omega⟩
  calc
    _ = ∑ j ∈ Finset.range N,∑ d ∈ Finset.range (N+1),if d∣j+1 then ArithmeticFunction.vonMangoldt d else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← vonMangoldt_sum,hdiv j hj,Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [← Finset.sum_filter,Finset.sum_const,Nat.card_multiples,nsmul_eq_mul,mul_comm]

theorem log_nat_factorial_as_sum (N : ℕ) :
    Real.log (N.factorial:ℝ)=∑ j ∈ Finset.range N,Real.log ((j+1:ℕ):ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
      Finset.sum_range_succ,← ih]
    exact add_comm _ _

/-- Exact finite identity for every integer cutoff, including zero. -/
theorem log_factorial_eq_mangoldt_floors (N : ℕ) :
    Real.log (N.factorial:ℝ)=∑ d ∈ Finset.range (N+1),ArithmeticFunction.vonMangoldt d*((N/d:ℕ):ℝ) :=
  (log_nat_factorial_as_sum N).trans (mangoldt_floor_sum_eq N)

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyMangoldtReciprocal.lean =====
section
namespace PomeranceSarkozy

open Finset ArithmeticFunction
open scoped BigOperators

noncomputable def mangoldtReciprocal (N : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (N+1),ArithmeticFunction.vonMangoldt d/(d:ℝ)

private theorem mangoldt_quotient_error (N d : ℕ) :
    0≤ ArithmeticFunction.vonMangoldt d*((N:ℝ)/(d:ℝ)-((N/d:ℕ):ℝ)) ∧
      ArithmeticFunction.vonMangoldt d*((N:ℝ)/(d:ℝ)-((N/d:ℕ):ℝ))≤ ArithmeticFunction.vonMangoldt d := by
  by_cases hd : d=0
  · simp [hd]
  have hd' : (0:ℝ)<(d:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hd)
  have hmod : (((N%d:ℕ):ℝ))<(d:ℝ) := by exact_mod_cast Nat.mod_lt N (Nat.pos_of_ne_zero hd)
  have hsum : (N:ℝ)=(d:ℝ)*((N/d:ℕ):ℝ)+((N%d:ℕ):ℝ) := by
    exact_mod_cast (Nat.div_add_mod N d).symm
  have he : (N:ℝ)/(d:ℝ)-((N/d:ℕ):ℝ)=((N%d:ℕ):ℝ)/(d:ℝ) := by
    field_simp
    linarith
  rw [he]
  have h₀ : (0:ℝ)≤((N%d:ℕ):ℝ)/(d:ℝ) := by positivity
  have h₁ : ((N%d:ℕ):ℝ)/(d:ℝ)≤1 := div_le_one_of_le₀ hmod.le hd'.le
  exact ⟨mul_nonneg vonMangoldt_nonneg h₀,
    (mul_le_mul_of_nonneg_left h₁ vonMangoldt_nonneg).trans_eq (mul_one _)⟩

theorem mangoldt_sum_range_eq_psi (N : ℕ) :
    (∑ d ∈ Finset.range (N+1),ArithmeticFunction.vonMangoldt d)=Chebyshev.psi (N:ℝ) := by
  have he : Finset.range (N+1)=insert 0 (Finset.Ioc 0 N) := by
    ext d
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Ioc]
    omega
  rw [he,Finset.sum_insert (by simp),Chebyshev.psi]
  simp

theorem mangoldtReciprocal_floor_bounds (N : ℕ) :
    0≤(N:ℝ)*mangoldtReciprocal N-Real.log (N.factorial:ℝ) ∧
    (N:ℝ)*mangoldtReciprocal N-Real.log (N.factorial:ℝ)≤ Chebyshev.psi (N:ℝ) := by
  have he : (N:ℝ)*mangoldtReciprocal N-Real.log (N.factorial:ℝ) =
      ∑ d ∈ Finset.range (N+1),ArithmeticFunction.vonMangoldt d*((N:ℝ)/(d:ℝ)-((N/d:ℕ):ℝ)) := by
    unfold mangoldtReciprocal
    rw [Finset.mul_sum,log_factorial_eq_mangoldt_floors,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [he,← mangoldt_sum_range_eq_psi]
  exact ⟨Finset.sum_nonneg (fun d _ => (mangoldt_quotient_error N d).1),
    Finset.sum_le_sum (fun d _ => (mangoldt_quotient_error N d).2)⟩

/-- An effective bounded error for the reciprocally weighted von
Mangoldt sum, needed to control the prime-mean parameter. -/
theorem mangoldtReciprocal_log_bounds (N : ℕ) (hN : 0< N) :
    Real.log (N:ℝ)-1≤ mangoldtReciprocal N ∧
      mangoldtReciprocal N≤ Real.log (N:ℝ)+(Real.log 4+4) := by
  have hn : (0:ℝ)<(N:ℝ) := by exact_mod_cast hN
  have h1 : (1:ℝ)≤(N:ℝ) := by exact_mod_cast hN
  have hlog : 0≤ Real.log (N:ℝ) := Real.log_nonneg h1
  have hπ : 0≤ Real.log (2*Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hl := Stirling.le_log_factorial_stirling (Nat.ne_of_gt hN)
  have hfl : (N:ℝ)*(Real.log (N:ℝ)-1)≤ Real.log (N.factorial:ℝ) := by linarith
  have hfu : Real.log (N.factorial:ℝ)≤(N:ℝ)*Real.log (N:ℝ) := by
    rw [log_nat_factorial_as_sum]
    calc
      _ ≤ ∑ j ∈ Finset.range N,Real.log (N:ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj))
      _ = _ := by simp [nsmul_eq_mul]
  have h0 := (mangoldtReciprocal_floor_bounds N).1
  have h2 := (mangoldtReciprocal_floor_bounds N).2
  have hp := Chebyshev.psi_le_const_mul_self (x:=(N:ℝ)) (le_of_lt hn)
  constructor
  · exact (mul_le_mul_iff_right₀ hn).mp (hfl.trans (sub_nonneg.mp h0))
  · apply (mul_le_mul_iff_right₀ hn).mp
    nlinarith

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozySqrtWeightedPrefix.lean =====
section
namespace PomeranceSarkozy

open Finset
open scoped BigOperators

/-- A nonnegative sequence with square-root cumulative growth has
uniformly bounded reciprocally weighted partial sums. The proof uses
the exact contribution on successive intervals with endpoints 4^k. -/
theorem weighted_prefix_bounded_of_sqrt (c : ℕ→ℝ) (C : ℝ)
    (hc : ∀ n,0≤ c n) (hC : 0≤ C)
    (h : ∀ N,(∑ j ∈ Finset.range (N+1),c j)≤ C*Real.sqrt (N:ℝ)) :
    ∃ B : ℝ,∀ N,(∑ j ∈ Finset.range (N+1),c j/(j:ℝ))≤ B := by
  classical
  let S (N : ℕ) := ∑ j ∈ Finset.range (N+1),c j/(j:ℝ)
  have hmono : Monotone S := by
    intro a b hab
    unfold S
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hab))
      (fun j _ _ => div_nonneg (hc _) (Nat.cast_nonneg _))
  have hblock (r : ℕ) : S (4^(r+1))≤ S (4^r)+2*C*(1/2:ℝ)^r := by
    have h₄ : (4:ℕ)^r≤4^(r+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : (0:ℝ)<((4:ℕ)^r:ℝ) := by positivity
    let I := Finset.Ico ((4:ℕ)^r+1) (4^(r+1)+1)
    have hsub : I⊆Finset.range ((4:ℕ)^(r+1)+1) := by
      intro j hj
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
    have hs : S (4^(r+1))-S (4^r)=∑ j ∈ I,c j/(j:ℝ) := by
      unfold S I
      exact (Finset.sum_Ico_eq_sub (fun j => c j/(j:ℝ)) (Nat.succ_le_succ h₄)).symm
    have hle : (∑ j ∈ I,c j/(j:ℝ))≤(C*Real.sqrt (((4:ℕ)^(r+1):ℕ):ℝ))/((4:ℕ)^r:ℝ) := by
      calc
        _ ≤ ∑ j ∈ I,c j/((4:ℕ)^r:ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' : ((4:ℕ)^r:ℝ)≤(j:ℝ) := by exact_mod_cast
            (Nat.le_of_lt (Finset.mem_Ico.mp hj).1)
          exact div_le_div_of_nonneg_left (hc _) hpos hj'
        _ = (∑ j ∈ I,c j)/((4:ℕ)^r:ℝ) := by simp only [div_eq_mul_inv,Finset.sum_mul]
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ hpos.le
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hc j)).trans (h _)
    have he : C*Real.sqrt (((4:ℕ)^(r+1):ℕ):ℝ)/((4:ℕ)^r:ℝ)=2*C*(1/2:ℝ)^r := by
      have hsq : (4:ℝ)^(r+1)=((2:ℝ)^(r+1))^2 := by
        rw [← pow_mul,Nat.mul_comm,pow_mul]
        norm_num
      have hsqrt : Real.sqrt ((4:ℝ)^(r+1))=(2:ℝ)^(r+1) := by
        rw [hsq,Real.sqrt_sq (by positivity)]
      push_cast
      rw [hsqrt,pow_succ]
      calc
        _ = 2*C*((2:ℝ)^r/4^r) := by ring
        _ = _ := by rw [← div_pow,show (2:ℝ)/4=1/2 by norm_num]
    rw [← hs,he] at hle
    linarith
  have hscaled (r : ℕ) : S (4^r)≤ S 1+4*C*(1-(1/2:ℝ)^r) := by
    induction r with
    | zero => simp
    | succ r hr =>
      calc
        S (4^(r+1))≤ S (4^r)+2*C*(1/2:ℝ)^r := hblock r
        _ ≤ (S 1+4*C*(1-(1/2:ℝ)^r))+2*C*(1/2:ℝ)^r := add_le_add hr le_rfl
        _ = _ := by rw [pow_succ (1/2:ℝ)]; ring
  have hN (N : ℕ) : N≤(4:ℕ)^N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [pow_succ]
      have hp : 0<(4:ℕ)^N := by positivity
      omega
  refine ⟨S 1+4*C,fun N => (hmono (hN N)).trans ((hscaled N).trans ?_)⟩
  have hx : 0≤4*C*(1/2:ℝ)^N := by positivity
  linarith

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyWeightedPrime.lean =====
section
namespace PomeranceSarkozy

open Finset ArithmeticFunction
open scoped BigOperators

noncomputable def primeLogCoeff (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n:ℝ) else 0

noncomputable def primePowerExtra (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n-primeLogCoeff n

noncomputable def primeWeightedReciprocal (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N+1),primeLogCoeff n/(n:ℝ)

private theorem primePowerExtra_nonneg (n : ℕ) : 0≤ primePowerExtra n := by
  unfold primePowerExtra primeLogCoeff
  by_cases h : n.Prime
  · rw [if_pos h,ArithmeticFunction.vonMangoldt_apply_prime h,sub_self]
  · simp [h]

private theorem primeLogCoeff_sum_eq_theta (N : ℕ) :
    (∑ n ∈ Finset.range (N+1),primeLogCoeff n)=Chebyshev.theta (N:ℝ) := by
  have he : Finset.range (N+1)=insert 0 (Finset.Ioc 0 N) := by
    ext n
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Ioc]
    omega
  rw [he,Finset.sum_insert (by simp),Chebyshev.theta,Nat.floor_natCast,Finset.sum_filter]
  simp [primeLogCoeff]

private theorem primePowerExtra_cumulative (N : ℕ) :
    (∑ n ∈ Finset.range (N+1),primePowerExtra n)=
      Chebyshev.psi (N:ℝ)-Chebyshev.theta (N:ℝ) := by
  unfold primePowerExtra
  rw [Finset.sum_sub_distrib,mangoldt_sum_range_eq_psi,primeLogCoeff_sum_eq_theta]

/-- The contribution of prime powers beyond primes to the harmonic
Mangoldt sum stays bounded, using Mathlib's square-root cumulative bound. -/
theorem primePowerExtra_weighted_bounded :
    ∃ B : ℝ,∀ N,(∑ n ∈ Finset.range (N+1),primePowerExtra n/(n:ℝ))≤ B := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine weighted_prefix_bounded_of_sqrt primePowerExtra (max C 0) primePowerExtra_nonneg
    (le_max_right _ _) ?_
  intro N
  rw [primePowerExtra_cumulative]
  exact (hC (N:ℝ)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

theorem mangoldtReciprocal_sub_weighted_primes (N : ℕ) :
    mangoldtReciprocal N-primeWeightedReciprocal N=
      ∑ n ∈ Finset.range (N+1),primePowerExtra n/(n:ℝ) := by
  unfold mangoldtReciprocal primeWeightedReciprocal primePowerExtra
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  exact (sub_div _ _ _).symm

/-- The logarithmically weighted reciprocal prime sum differs from
log N by a bounded amount. This is the step before partial summation. -/
theorem primeWeightedReciprocal_log_bounded :
    ∃ C : ℝ,∀ N : ℕ,0< N→|primeWeightedReciprocal N-Real.log (N:ℝ)|≤ C := by
  obtain ⟨B,hB⟩ := primePowerExtra_weighted_bounded
  refine ⟨max (B+1) (Real.log 4+4),fun N hN => ?_⟩
  have h₁ := hB N
  have h₀ : (0:ℝ)≤∑ n ∈ Finset.range (N+1),primePowerExtra n/(n:ℝ) :=
    Finset.sum_nonneg (fun n _ => div_nonneg (primePowerExtra_nonneg _) (Nat.cast_nonneg _))
  rw [← mangoldtReciprocal_sub_weighted_primes] at h₁ h₀
  obtain ⟨hn₁,hn₂⟩ := mangoldtReciprocal_log_bounds N hN
  apply abs_le.mpr
  exact ⟨(by linarith [le_max_left (B+1) (Real.log 4+4)]),
    (by linarith [le_max_right (B+1) (Real.log 4+4)])⟩

/-- The same bounded error on real arguments, with an explicit
adjustment for the floor. -/
theorem primeWeightedReciprocal_log_real_bounded :
    ∃ C : ℝ,0≤ C ∧ ∀ x : ℝ,2≤ x→|primeWeightedReciprocal ⌊x⌋₊-Real.log x|≤ C := by
  obtain ⟨C,hC⟩ := primeWeightedReciprocal_log_bounded
  refine ⟨max C 0+Real.log 2,add_nonneg (le_max_right _ _) (Real.log_nonneg (by norm_num)),?_⟩
  intro x hx
  let n := ⌊x⌋₊
  have hx₀ : 0≤ x := by linarith
  have hn₀ : 0< n := by
    have hn : (1:ℕ)≤ n := Nat.le_floor (by norm_num; linarith)
    omega
  have hnl : (x:ℝ)/2≤(n:ℝ) := by
    have hi := Nat.lt_floor_add_one x
    change x<(n:ℝ)+1 at hi
    linarith
  have hnr : (n:ℝ)≤ x := Nat.floor_le hx₀
  have hl : Real.log x-Real.log 2≤ Real.log (n:ℝ) := by
    rw [← Real.log_div (by linarith : x≠0) (by norm_num : (2:ℝ)≠0)]
    exact Real.log_le_log (by linarith) hnl
  have hr : Real.log (n:ℝ)≤ Real.log x := Real.log_le_log (by exact_mod_cast hn₀) hnr
  have hd : |Real.log (n:ℝ)-Real.log x|≤ Real.log 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hr)]
    linarith
  exact (abs_sub_le _ (Real.log (n:ℝ)) _).trans
    (add_le_add ((hC n hn₀).trans (le_max_left _ _)) hd)

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyLogKernels.lean =====
section
namespace PomeranceSarkozy

open MeasureTheory
open scoped Interval

noncomputable def reciprocalLog (t : ℝ) : ℝ := (Real.log t)⁻¹
noncomputable def logKernel (t : ℝ) : ℝ := 1/(t*Real.log t)
noncomputable def logSquaredKernel (t : ℝ) : ℝ := 1/(t*(Real.log t)^2)

theorem hasDerivAt_reciprocalLog {t : ℝ} (ht : 1< t) :
    HasDerivAt reciprocalLog (-logSquaredKernel t) t := by
  have hpos : 0< t := zero_lt_one.trans ht
  have hlog := Real.log_pos ht
  have h := (Real.hasDerivAt_log hpos.ne').inv hlog.ne'
  unfold reciprocalLog logSquaredKernel
  convert h using 1 <;> first | (funext x; simp [one_div]; done) | (field_simp; done) | rfl | (funext x; exact one_div _)

theorem hasDerivAt_log_log {t : ℝ} (ht : 1< t) :
    HasDerivAt (fun x : ℝ => Real.log (Real.log x)) (logKernel t) t := by
  have hpos : 0< t := zero_lt_one.trans ht
  have hlog := Real.log_pos ht
  have h := (Real.hasDerivAt_log hlog.ne').comp t (Real.hasDerivAt_log hpos.ne')
  have he : (Real.log t)⁻¹*t⁻¹=logKernel t := by
    unfold logKernel
    rw [one_div,mul_inv_rev]
  change HasDerivAt (fun x : ℝ => Real.log (Real.log x)) ((Real.log t)⁻¹*t⁻¹) t at h
  rw [he] at h
  exact h

theorem logKernel_intervalIntegrable {x : ℝ} (hx : 2≤ x) :
    IntervalIntegrable logKernel volume 2 x := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [Set.uIcc_of_le hx] at ht
  have h1 : 1< t := (by norm_num : (1:ℝ)<2).trans_le ht.1
  have hpos : 0< t := zero_lt_one.trans h1
  have hlog := Real.log_pos h1
  unfold logKernel
  exact (continuousAt_const.div (continuousAt_id.mul (Real.continuousAt_log hpos.ne'))
    (mul_ne_zero hpos.ne' hlog.ne')).continuousWithinAt

theorem logSquaredKernel_intervalIntegrable {x : ℝ} (hx : 2≤ x) :
    IntervalIntegrable logSquaredKernel volume 2 x := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [Set.uIcc_of_le hx] at ht
  have h1 : 1< t := (by norm_num : (1:ℝ)<2).trans_le ht.1
  have hpos : 0< t := zero_lt_one.trans h1
  have hlog := Real.log_pos h1
  unfold logSquaredKernel
  exact (continuousAt_const.div (continuousAt_id.mul ((Real.continuousAt_log hpos.ne').pow 2))
    (mul_ne_zero hpos.ne' (pow_ne_zero _ hlog.ne'))).continuousWithinAt

theorem logKernel_integral {x : ℝ} (hx : 2≤ x) :
    (∫ t in (2:ℝ)..x, logKernel t) =
      Real.log (Real.log x)-Real.log (Real.log 2) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (logKernel_intervalIntegrable hx)
  intro t ht
  rw [Set.uIcc_of_le hx] at ht
  exact hasDerivAt_log_log ((by norm_num : (1:ℝ)<2).trans_le ht.1)

theorem logSquaredKernel_integral {x : ℝ} (hx : 2≤ x) :
    (∫ t in (2:ℝ)..x, logSquaredKernel t) =
      reciprocalLog 2-reciprocalLog x := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t => -reciprocalLog t) (f':=logSquaredKernel)
    (by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      change HasDerivAt (-reciprocalLog) (logSquaredKernel t) t
      simpa only [neg_neg] using (hasDerivAt_reciprocalLog
        ((by norm_num : (1:ℝ)<2).trans_le ht.1)).neg)
    (logSquaredKernel_intervalIntegrable hx)
  linarith

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyMertensAbel.lean =====
section
namespace PomeranceSarkozy

open Finset MeasureTheory
open scoped BigOperators Interval

noncomputable def primeReciprocalSum (x : ℝ) : ℝ :=
  ∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime,(1:ℝ)/(p:ℝ)

theorem weightedPrime_sum_Icc (N : ℕ) :
    (∑ p ∈ Finset.Icc 0 N,primeLogCoeff p/(p:ℝ))=primeWeightedReciprocal N := by
  unfold primeWeightedReciprocal
  congr 1
  ext p
  simp only [Finset.mem_Icc,Finset.mem_range]
  omega

private theorem reciprocalLog_primeCoeff (n : ℕ) :
    reciprocalLog (n:ℝ)*(primeLogCoeff n/(n:ℝ)) =
      if n.Prime then (1:ℝ)/(n:ℝ) else 0 := by
  unfold primeLogCoeff reciprocalLog
  by_cases hn : n.Prime
  · rw [if_pos hn,if_pos hn]
    have h₁ : (1:ℝ)<(n:ℝ) := by exact_mod_cast hn.one_lt
    have hlog := Real.log_pos h₁
    field_simp
  · simp [hn]

/-- The exact Abel-summation formula connecting the bounded-error
weighted prime sum to the unweighted sum of prime reciprocals. -/
theorem primeReciprocalSum_abel {x : ℝ} (hx : 2≤ x) :
    primeReciprocalSum x=reciprocalLog x*primeWeightedReciprocal ⌊x⌋₊+
      ∫ t in Set.Ioc (2:ℝ) x,logSquaredKernel t*primeWeightedReciprocal ⌊t⌋₊ := by
  let c (n : ℕ) := primeLogCoeff n/(n:ℝ)
  have hc₀ : c 0=0 := by simp [c]
  have hc₁ : c 1=0 := by simp [c,primeLogCoeff]
  have hder (t : ℝ) (ht : t∈Set.Icc (2:ℝ) x) :
      deriv reciprocalLog t = -logSquaredKernel t :=
    (hasDerivAt_reciprocalLog ((by norm_num : (1:ℝ)<2).trans_le ht.1)).deriv
  have hdiff (t : ℝ) (ht : t∈Set.Icc (2:ℝ) x) : DifferentiableAt ℝ reciprocalLog t :=
    (hasDerivAt_reciprocalLog ((by norm_num : (1:ℝ)<2).trans_le ht.1)).differentiableAt
  have hint : IntegrableOn (deriv reciprocalLog) (Set.Icc (2:ℝ) x) := by
    have hk := (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mp
      (logSquaredKernel_intervalIntegrable hx)
    refine hk.neg.congr_fun (fun t ht => (hder t ht).symm) measurableSet_Icc
  have ha := sum_mul_eq_sub_integral_mul₁ c (f:=reciprocalLog) hc₀ hc₁ x hdiff hint
  have hl : (∑ k ∈ Finset.Icc 0 ⌊x⌋₊,reciprocalLog (k:ℝ)*c k)=primeReciprocalSum x := by
    unfold c primeReciprocalSum
    simp_rw [reciprocalLog_primeCoeff,Finset.sum_filter]
  have hw (t : ℝ) : (∑ k ∈ Finset.Icc 0 ⌊t⌋₊,c k)=primeWeightedReciprocal ⌊t⌋₊ :=
    weightedPrime_sum_Icc _
  rw [hl,hw] at ha
  have hi : (∫ t in Set.Ioc (2:ℝ) x,deriv reciprocalLog t*∑ k ∈ Finset.Icc 0 ⌊t⌋₊,c k)
      = -(∫ t in Set.Ioc (2:ℝ) x,logSquaredKernel t*primeWeightedReciprocal ⌊t⌋₊) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [hder t ⟨ht.1.le,ht.2⟩,hw,neg_mul]
  rw [hi,sub_neg_eq_add] at ha
  exact ha

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyMertensRemainder.lean =====
section
namespace PomeranceSarkozy

open MeasureTheory
open scoped Interval

noncomputable def mertensCorrection (t : ℝ) : ℝ :=
  logSquaredKernel t*(primeWeightedReciprocal ⌊t⌋₊-Real.log t)

private theorem logSquaredKernel_nonneg_of_gt_one {t : ℝ} (ht : 1< t) :
    0≤ logSquaredKernel t := by
  have hpos : 0< t := zero_lt_one.trans ht
  unfold logSquaredKernel
  positivity

private theorem mertensCorrection_measurable : Measurable mertensCorrection := by
  have hp : Measurable primeWeightedReciprocal := .of_discrete
  have hw := hp.comp (Nat.measurable_floor : Measurable (Nat.floor : ℝ→ℕ))
  have hk : Measurable logSquaredKernel := by
    unfold logSquaredKernel
    fun_prop
  unfold mertensCorrection
  exact hk.mul (hw.sub Real.measurable_log)

private theorem mertensCorrection_integrable_on {x C : ℝ} (hx : 2≤ x)
    (hC : ∀ t : ℝ,2≤ t→|primeWeightedReciprocal ⌊t⌋₊-Real.log t|≤ C) :
    IntegrableOn mertensCorrection (Set.Ioc (2:ℝ) x) := by
  have hK := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp
    (logSquaredKernel_intervalIntegrable hx)
  apply (hK.const_mul C).mono' mertensCorrection_measurable.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hK₀ := logSquaredKernel_nonneg_of_gt_one ((by norm_num : (1:ℝ)<2).trans ht.1)
  unfold mertensCorrection
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hK₀,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC t ht.1.le) hK₀

/-- The accumulated Abel correction is uniformly bounded, because
the kernel with the squared logarithmic denominator is integrable. -/
theorem mertensCorrection_integral_bound {x C : ℝ} (hx : 2≤ x) (hC₀ : 0≤ C)
    (hC : ∀ t : ℝ,2≤ t→|primeWeightedReciprocal ⌊t⌋₊-Real.log t|≤ C) :
    |(∫ t in Set.Ioc (2:ℝ) x,mertensCorrection t)|≤ C*reciprocalLog 2 := by
  have hE := mertensCorrection_integrable_on hx hC
  have hK := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp
    (logSquaredKernel_intervalIntegrable hx)
  calc
    _ ≤ ∫ t in Set.Ioc (2:ℝ) x,|mertensCorrection t| := abs_integral_le_integral_abs
    _ ≤ ∫ t in Set.Ioc (2:ℝ) x,C*logSquaredKernel t := by
      apply integral_mono_ae hE.abs (hK.const_mul C)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hK₀ := logSquaredKernel_nonneg_of_gt_one ((by norm_num : (1:ℝ)<2).trans ht.1)
      unfold mertensCorrection
      rw [abs_mul,abs_of_nonneg hK₀,mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC t ht.1.le) hK₀
    _ = C*(reciprocalLog 2-reciprocalLog x) := by
      rw [integral_const_mul,← intervalIntegral.integral_of_le hx,logSquaredKernel_integral hx]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC₀
      apply sub_le_self
      exact inv_nonneg.mpr (Real.log_nonneg (by linarith))

theorem primeReciprocalSum_expanded {x C : ℝ} (hx : 2≤ x)
    (hC : ∀ t : ℝ,2≤ t→|primeWeightedReciprocal ⌊t⌋₊-Real.log t|≤ C) :
    primeReciprocalSum x=reciprocalLog x*primeWeightedReciprocal ⌊x⌋₊+
      (Real.log (Real.log x)-Real.log (Real.log 2))+
      ∫ t in Set.Ioc (2:ℝ) x,mertensCorrection t := by
  have hE := mertensCorrection_integrable_on hx hC
  have hK := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp (logKernel_intervalIntegrable hx)
  have hi : (∫ t in Set.Ioc (2:ℝ) x,logSquaredKernel t*primeWeightedReciprocal ⌊t⌋₊) =
      (∫ t in Set.Ioc (2:ℝ) x,logKernel t)+(∫ t in Set.Ioc (2:ℝ) x,mertensCorrection t) := by
    rw [← integral_add hK hE]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' : 1< t := (by norm_num : (1:ℝ)<2).trans ht.1
    have hlog := Real.log_pos ht'
    have he : logKernel t=logSquaredKernel t*Real.log t := by
      unfold logKernel logSquaredKernel
      field_simp
    rw [he]
    unfold mertensCorrection
    ring
  rw [primeReciprocalSum_abel hx,hi,← intervalIntegral.integral_of_le hx,logKernel_integral hx]
  ring

/-- Bounded-error reciprocal prime sum, derived from the finite
Mangoldt identity and the explicit Abel kernel bounds. -/
theorem primeReciprocalSum_logLog_bounded :
    ∃ B : ℝ,∀ x : ℝ,2≤ x→|primeReciprocalSum x-Real.log (Real.log x)|≤ B := by
  obtain ⟨C,hC₀,hC⟩ := primeWeightedReciprocal_log_real_bounded
  refine ⟨(1+C*reciprocalLog 2)+|Real.log (Real.log 2)|+C*reciprocalLog 2,fun x hx => ?_⟩
  let A := primeWeightedReciprocal ⌊x⌋₊
  let E := ∫ t in Set.Ioc (2:ℝ) x,mertensCorrection t
  have hlogx : 0< Real.log x := Real.log_pos ((by norm_num : (1:ℝ)<2).trans_le hx)
  have hlog2 : 0< Real.log 2 := Real.log_pos (by norm_num)
  have hw₀ : 0≤ reciprocalLog x := inv_nonneg.mpr hlogx.le
  have hw : reciprocalLog x≤ reciprocalLog 2 := by
    unfold reciprocalLog
    simpa only [one_div] using one_div_le_one_div_of_le hlog2 (Real.log_le_log (by norm_num) hx)
  have hA : |A|≤ C+Real.log x := by
    calc
      _ = |(A-Real.log x)+Real.log x| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hC x hx) (by simp [abs_of_nonneg hlogx.le]))
  have hprod : |reciprocalLog x*A|≤1+C*reciprocalLog 2 := by
    rw [abs_mul,abs_of_nonneg hw₀]
    calc
      _ ≤ reciprocalLog x*(C+Real.log x) := mul_le_mul_of_nonneg_left hA hw₀
      _ = 1+C*reciprocalLog x := by
        have h₁ : reciprocalLog x*Real.log x=1 := inv_mul_cancel₀ hlogx.ne'
        rw [mul_add,h₁]
        ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hw hC₀)
  have hE : |E|≤ C*reciprocalLog 2 := mertensCorrection_integral_bound hx hC₀ hC
  have he : primeReciprocalSum x-Real.log (Real.log x) =
      reciprocalLog x*A+(-Real.log (Real.log 2))+E := by
    have h := primeReciprocalSum_expanded hx hC
    unfold A E
    linarith
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ hE)
  exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add hprod le_rfl)

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyGrowingPrimeMass.lean =====
section
namespace PomeranceSarkozy

open Filter Finset Topology

private theorem psRate_eq_primeReciprocalSum_sub {X : ℕ} (h : psL X ^ 6 ≤ psZ X) :
    (psRate X : ℝ) = primeReciprocalSum (psZ X) - primeReciprocalSum (psL X ^ 6) := by
  let a := ⌊psL X ^ 6⌋₊
  let b := ⌊psZ X⌋₊
  have hab : a ≤ b := Nat.floor_mono h
  have hunion : (Icc 0 a).filter Nat.Prime ∪ (Ioc a b).filter Nat.Prime =
      (Icc 0 b).filter Nat.Prime := by
    ext p
    simp only [mem_union, mem_filter, mem_Icc, mem_Ioc, Nat.zero_le, true_and]
    by_cases hp : p ≤ a
    · simp [hp, hp.trans hab, not_lt.mpr hp]
    · simp [hp, lt_of_not_ge hp]
  have hd : Disjoint ((Icc 0 a).filter Nat.Prime) ((Ioc a b).filter Nat.Prime) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    have hp' := (mem_Icc.mp (mem_filter.mp hp).1).2
    have hq' := (mem_Ioc.mp (mem_filter.mp hq).1).1
    omega
  unfold psRate psPrimes psY primeReciprocalSum
  push_cast
  simp only [one_div]
  change (∑ p ∈ (Ioc a b).filter Nat.Prime, (p : ℝ)⁻¹) =
    (∑ p ∈ (Icc 0 b).filter Nat.Prime, (p : ℝ)⁻¹) -
      ∑ p ∈ (Icc 0 a).filter Nat.Prime, (p : ℝ)⁻¹
  rw [← hunion, sum_union hd, add_sub_cancel_left]

private theorem psPrimeMass_cutoffs : ∀ᶠ X in atTop,
    2 ≤ psL X ^ 6 ∧ psL X ^ 6 ≤ psZ X ∧ 1 ≤ Real.log (psL X) ∧
      Real.log (Real.log (psZ X)) = psL X - 6 * Real.log (psL X) := by
  have hexp := (Real.tendsto_exp_div_pow_atTop 7).comp psL_tendsto
  filter_upwards [psL_tendsto.eventually_ge_atTop (Real.exp 1),
    hexp.eventually_ge_atTop (6 : ℝ), eventually_ge_atTop (2 : ℕ)] with X hL hexpX hX
  have hLpos : 0 < psL X := (Real.exp_pos 1).trans_le hL
  have hLtwo : 2 ≤ psL X := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hYtwo : 2 ≤ psL X ^ 6 := by
    calc
      2 ≤ (2 : ℝ)^6 := by norm_num
      _ ≤ psL X ^ 6 := pow_le_pow_left₀ (by norm_num) hLtwo 6
  have hlogL : 1 ≤ Real.log (psL X) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hL
  have hXreal : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos hXreal
  have hlogZ : Real.log (psZ X) = Real.log (X : ℝ) / psL X ^ 6 := by
    rw [psZ, Real.log_rpow (zero_lt_one.trans hXreal), one_div_mul_eq_div]
  have hlogZ' : Real.log (Real.log (psZ X)) = psL X - 6 * Real.log (psL X) := by
    rw [hlogZ, Real.log_div hlogX.ne' (pow_ne_zero 6 hLpos.ne'), Real.log_pow]
    norm_num [psL]
  have hZpos : 0 < psZ X := Real.rpow_pos_of_pos (zero_lt_one.trans hXreal) _
  have hYle : psL X ^ 6 ≤ psZ X := by
    apply (Real.log_le_log_iff (pow_pos hLpos 6) hZpos).mp
    rw [Real.log_pow, hlogZ]
    norm_num only [Nat.cast_ofNat]
    apply (le_div_iff₀ (pow_pos hLpos 6)).mpr
    change 6 ≤ Real.exp (psL X) / psL X ^ 7 at hexpX
    have hbig := (le_div_iff₀ (pow_pos hLpos 7)).mp hexpX
    rw [psL, Real.exp_log hlogX] at hbig
    calc
      6 * Real.log (psL X) * psL X ^ 6 ≤ 6 * psL X * psL X ^ 6 := by
        gcongr
        linarith [Real.log_le_sub_one_of_pos hLpos]
      _ = 6 * psL X ^ 7 := by ring
      _ ≤ Real.log (X : ℝ) := hbig
  exact ⟨hYtwo, hYle, hlogL, hlogZ'⟩

/-- The growing-window Poisson parameter differs from log log X by O(log log log X). -/
theorem psRate_approx : ∃ C : ℝ, ∀ᶠ X in atTop,
    |(psRate X : ℝ) - psL X| ≤ C * Real.log (psL X) := by
  obtain ⟨B, hB⟩ := primeReciprocalSum_logLog_bounded
  refine ⟨12 + 2 * |B|, ?_⟩
  filter_upwards [psPrimeMass_cutoffs] with X ⟨hY, hYZ, hlogL, hlogZ⟩
  have herrZ := abs_le.mp (hB (psZ X) (hY.trans hYZ))
  have herrY := abs_le.mp (hB (psL X ^ 6) hY)
  rw [hlogZ] at herrZ
  have hlogY : Real.log (psL X ^ 6) = 6 * Real.log (psL X) := by
    simp
  rw [hlogY] at herrY
  have hlogY' : 0 ≤ Real.log (6 * Real.log (psL X)) := Real.log_nonneg (by linarith)
  have hlogY'' : Real.log (6 * Real.log (psL X)) ≤ 6 * Real.log (psL X) := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 6 * Real.log (psL X) by linarith)]
  have hB' : |B| ≤ |B| * Real.log (psL X) := le_mul_of_one_le_right (abs_nonneg B) hlogL
  rw [psRate_eq_primeReciprocalSum_sub hYZ, abs_le]
  constructor <;> nlinarith [le_abs_self B]

/-- A convenient eventual bound for the total incidence mass. -/
theorem psRate_le : ∀ᶠ X in atTop, (psRate X : ℝ) ≤ 2 * psL X := by
  obtain ⟨B, hB⟩ := primeReciprocalSum_logLog_bounded
  filter_upwards [psPrimeMass_cutoffs, psL_tendsto.eventually_ge_atTop B] with X
    ⟨hY, hYZ, hlogL, hlogZ⟩ hLB
  have hZ := (abs_le.mp (hB (psZ X) (hY.trans hYZ))).2
  rw [hlogZ] at hZ
  have hYmass : 0 ≤ primeReciprocalSum (psL X ^ 6) := by
    unfold primeReciprocalSum
    exact sum_nonneg fun p _ => by positivity
  rw [psRate_eq_primeReciprocalSum_sub hYZ]
  linarith

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyBernoulliCharacteristic.lean =====
section
namespace PomeranceSarkozy

open Complex Finset
open scoped BigOperators

noncomputable def centeredBernoulliFactor (p θ : ℝ) : ℂ :=
  (1-(p:ℂ))*Complex.exp ((↑(-θ*p):ℂ)*Complex.I)+
    (p:ℂ)*Complex.exp ((↑(θ*(1-p)):ℂ)*Complex.I)

private theorem phase_norm (x : ℝ) : ‖Complex.exp ((x:ℂ)*Complex.I)‖=1 := by
  rw [Complex.norm_exp]
  simp

theorem norm_centeredBernoulliFactor_le {p : ℝ} (h₀ : 0≤ p) (h₁ : p≤1) (θ : ℝ) :
    ‖centeredBernoulliFactor p θ‖≤1 := by
  unfold centeredBernoulliFactor
  have hp : 0≤1-p := sub_nonneg.mpr h₁
  simp_rw [← Complex.ofReal_one,← Complex.ofReal_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,phase_norm,phase_norm,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hp,Real.norm_of_nonneg h₀]
  linarith

private theorem phase_taylor_error (x : ℝ) (hx : |x|≤1) :
    ‖Complex.exp ((x:ℂ)*Complex.I)-
      (1+(x:ℂ)*Complex.I-(x:ℂ)^2/2)‖≤3*|x|^3 := by
  let z : ℂ := (x:ℂ)*Complex.I
  have hz : ‖z‖=|x| := by unfold z; rw [norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs]
  have he := Complex.norm_exp_sub_sum_le_norm_mul_exp z 3
  have hsum : (∑ m ∈ Finset.range 3,z^m/(m.factorial:ℂ))=
      1+(x:ℂ)*Complex.I-(x:ℂ)^2/2 := by
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one]
    norm_num [z,Complex.I_sq,mul_pow]
    ring
  rw [hsum,hz] at he
  refine he.trans ?_
  rw [mul_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left
    ((Real.exp_le_exp.mpr hx).trans Real.exp_one_lt_three.le) (by positivity)

/-- Quantitative one-coordinate bound, weighted by the actual variance.
The factor is the exact characteristic function of the centered
Bernoulli observation, not a normal approximation assumption. -/
theorem centeredBernoulliFactor_quadratic_error {p θ : ℝ}
    (h₀ : 0≤ p) (h₁ : p≤1) (hθ : |θ|≤1) :
    ‖centeredBernoulliFactor p θ-(1-(↑(θ^2*p*(1-p)/2:ℝ):ℂ))‖ ≤
      3*|θ|^3*(p*(1-p)) := by
  let a := -θ*p
  let b := θ*(1-p)
  let q (x : ℝ) : ℂ := 1+(x:ℂ)*Complex.I-(x:ℂ)^2/2
  have hq : 0≤1-p := sub_nonneg.mpr h₁
  have hq' : 1-p≤1 := by linarith
  have ha : |a|=|θ| *p := by unfold a; rw [abs_mul,abs_neg,abs_of_nonneg h₀]
  have hb : |b|=|θ| *(1-p) := by unfold b; rw [abs_mul,abs_of_nonneg hq]
  have ha₁ : |a|≤1 := by
    rw [ha]; exact (mul_le_mul_of_nonneg_left h₁ (abs_nonneg θ)).trans (by simpa using hθ)
  have hb₁ : |b|≤1 := by
    rw [hb]; exact (mul_le_mul_of_nonneg_left hq' (abs_nonneg θ)).trans (by simpa using hθ)
  have hcenter : (↑(1-p):ℂ)*q a+(p:ℂ)*q b=1-(↑(θ^2*p*(1-p)/2:ℝ):ℂ) := by
    unfold q a b
    push_cast
    ring
  have hrew : centeredBernoulliFactor p θ-(1-(↑(θ^2*p*(1-p)/2:ℝ):ℂ)) =
      (↑(1-p):ℂ)*(Complex.exp ((a:ℂ)*Complex.I)-q a)+
        (p:ℂ)*(Complex.exp ((b:ℂ)*Complex.I)-q b) := by
    rw [← hcenter]
    unfold centeredBernoulliFactor a b
    push_cast
    ring
  rw [hrew]
  calc
    _ ≤ _ := norm_add_le _ _
    _ = (1-p)*‖Complex.exp ((a:ℂ)*Complex.I)-q a‖+
          p*‖Complex.exp ((b:ℂ)*Complex.I)-q b‖ := by
        rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hq,Real.norm_of_nonneg h₀]
    _ ≤ (1-p)*(3*|a|^3)+p*(3*|b|^3) :=
      add_le_add (mul_le_mul_of_nonneg_left (phase_taylor_error a ha₁) hq)
        (mul_le_mul_of_nonneg_left (phase_taylor_error b hb₁) h₀)
    _ ≤ _ := by
      rw [ha,hb]
      have hp₂ : p^2≤ p := by nlinarith [mul_nonneg h₀ hq]
      have hq₂ : (1-p)^2≤1-p := by nlinarith [mul_nonneg h₀ hq]
      have hm := mul_le_mul_of_nonneg_left (show p^2+(1-p)^2≤1 by linarith)
        (show 0≤3*|θ|^3*(p*(1-p)) by positivity)
      convert hm using 1 <;> first | ring | rfl

/-- A finite product estimate for factors in the closed unit disk. -/
theorem norm_prod_sub_prod_le_sum {ι : Type*} (S : Finset ι) (a b : ι→ℂ)
    (ha : ∀ i∈S,‖a i‖≤1) (hb : ∀ i∈S,‖b i‖≤1) :
    ‖(∏ i∈S,a i)-(∏ i∈S,b i)‖≤∑ i∈S,‖a i-b i‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
      have hia := ha i (Finset.mem_insert_self ..)
      have hib := hb i (Finset.mem_insert_self ..)
      have haS j (hj:j∈S) := ha j (Finset.mem_insert_of_mem hj)
      have hbS j (hj:j∈S) := hb j (Finset.mem_insert_of_mem hj)
      rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
      have hprod : ‖∏ j∈S,a j‖≤1 := by
        rw [norm_prod]
        exact Finset.prod_le_one (fun _ _=>norm_nonneg _) haS
      calc
        _ = ‖(a i-b i)*(∏ j∈S,a j)+b i*((∏ j∈S,a j)-(∏ j∈S,b j))‖ := by
          congr 1
          ring
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := by
          rw [norm_mul,norm_mul]
          exact add_le_add
            (mul_le_of_le_one_right (norm_nonneg _) hprod)
            ((mul_le_of_le_one_left (norm_nonneg _) hib).trans (ih haS hbS))

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyBernoulliProduct.lean =====
section
namespace PomeranceSarkozy

open Complex Finset
open scoped BigOperators

theorem centeredBernoulliFactor_normal_error {p θ : ℝ}
    (h₀ : 0≤ p) (h₁ : p≤1) (hθ : |θ|≤1) :
    ‖centeredBernoulliFactor p θ-Complex.exp (↑(-(θ^2*p*(1-p)/2):ℝ):ℂ)‖ ≤
      4*|θ| ^3*(p*(1-p)) := by
  let v := p*(1-p)
  let a := θ^2*v/2
  have hv : 0≤ v := mul_nonneg h₀ (sub_nonneg.mpr h₁)
  have hv₁ : v≤1 := by unfold v; nlinarith [sq_nonneg p]
  have ha : 0≤ a := by unfold a; positivity
  have hθsq : θ^2=|θ|^2 := (sq_abs θ).symm
  have hθ₂ : θ^2≤1 := by
    rw [hθsq]
    exact (pow_le_pow_left₀ (abs_nonneg _) hθ 2).trans_eq (by norm_num)
  have ha₁ : a≤1 := by
    unfold a
    have hb := mul_le_mul hθ₂ hv₁ hv zero_le_one
    linarith
  have he := Real.norm_exp_sub_one_sub_id_le (x:=-a) (by
    rw [Real.norm_eq_abs,abs_neg,abs_of_nonneg ha]; exact ha₁)
  have hreal : ‖(1-(a:ℂ))-Complex.exp ((-a:ℝ):ℂ)‖≤ a^2 := by
    rw [← norm_neg,neg_sub,← Complex.ofReal_exp,← Complex.ofReal_one,← Complex.ofReal_sub,
      ← Complex.ofReal_sub,Complex.norm_real,show Real.exp (-a)-(1-a)=Real.exp (-a)-1-(-a) by ring]
    simpa only [norm_neg,Real.norm_of_nonneg ha] using he
  have h2 : a^2≤|θ| ^3*v := by
    have hv₂ : v^2≤ v := by nlinarith [mul_nonneg hv (sub_nonneg.mpr hv₁)]
    have ht₄ : |θ| ^4≤|θ| ^3 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) hθ
    calc
      _ = |θ| ^4*v^2/4 := by unfold a; rw [hθsq]; ring
      _ ≤ |θ| ^4*v^2 := by linarith [show 0≤|θ| ^4*v^2 by positivity]
      _ ≤ _ := mul_le_mul ht₄ hv₂ (sq_nonneg _) (by positivity)
  rw [show θ^2*p*(1-p)/2=a by unfold a v; ring]
  change ‖centeredBernoulliFactor p θ-Complex.exp ((-a:ℝ):ℂ)‖≤4*|θ| ^3*v
  calc
    _ ≤ ‖centeredBernoulliFactor p θ-(1-(a:ℂ))‖+
        ‖(1-(a:ℂ))-Complex.exp ((-a:ℝ):ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 3*|θ| ^3*v+a^2 := by
      apply add_le_add _ hreal
      have h := centeredBernoulliFactor_quadratic_error h₀ h₁ hθ
      convert h using 2 <;> first | (with_reducible_and_instances rfl) | (unfold a v; push_cast; ring)
    _ ≤ _ := by linarith [h2]

/-- A finite Berry-type Fourier estimate for independent, possibly
non-identical Bernoulli coordinates. It keeps the actual total variance. -/
theorem centeredBernoulliProduct_normal_error {ι : Type*} (S : Finset ι) (p : ι→ℝ)
    (hp : ∀ i∈S,0≤ p i ∧ p i≤1) {θ : ℝ} (hθ : |θ|≤1) :
    ‖(∏ i∈S,centeredBernoulliFactor (p i) θ)-
      Complex.exp (↑(-(θ^2*(∑ i∈S,p i*(1-p i))/2):ℝ):ℂ)‖ ≤
      4*|θ| ^3*(∑ i∈S,p i*(1-p i)) := by
  let v (i : ι) : ℝ := p i*(1-p i)
  let b (i : ι) : ℂ := Complex.exp (↑(-(θ^2*v i/2):ℝ):ℂ)
  have hb (i : ι) (hi : i∈S) : ‖b i‖≤1 := by
    unfold b
    rw [Complex.norm_exp,Complex.ofReal_re,Real.exp_le_one_iff]
    have hv : 0≤ v i := mul_nonneg (hp i hi).1 (sub_nonneg.mpr (hp i hi).2)
    exact neg_nonpos.mpr (by positivity)
  have hB : (∏ i∈S,b i)=Complex.exp (↑(-(θ^2*(∑ i∈S,v i)/2):ℝ):ℂ) := by
    have hsum : (∑ i∈S,-(θ^2*v i/2))= -(θ^2*(∑ i∈S,v i)/2) := by
      rw [Finset.sum_neg_distrib,← Finset.sum_div,← Finset.mul_sum]
    unfold b
    rw [← Complex.exp_sum]
    rw [← hsum]
    congr 1
    exact (map_sum Complex.ofRealHom _ _).symm
  change ‖_ - Complex.exp (↑(-(θ^2*(∑ i∈S,v i)/2):ℝ):ℂ)‖≤_
  rw [← hB]
  refine (norm_prod_sub_prod_le_sum S _ b (fun i hi=>norm_centeredBernoulliFactor_le (hp i hi).1 (hp i hi).2 θ) hb).trans ?_
  change (∑ i∈S,‖centeredBernoulliFactor (p i) θ-b i‖)≤4*|θ| ^3*(∑ i∈S,v i)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := centeredBernoulliFactor_normal_error (hp i hi).1 (hp i hi).2 hθ
  convert h using 2 <;> first | (with_reducible_and_instances rfl) | (unfold b v; push_cast; ring)

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyBoundedCharacteristic.lean =====
section
namespace PomeranceSarkozy

open MeasureTheory
open scoped ENNReal BigOperators

private theorem bounded_phase_norm (x : ℝ) : ‖Complex.exp ((x:ℂ)*Complex.I)‖=1 := by
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,mul_zero,zero_mul,sub_zero,Real.exp_zero]

private theorem phase_taylor_bound (x : ℝ) (hx : |x|≤1) :
    ‖Complex.exp ((x:ℂ)*Complex.I)-(1+(x:ℂ)*Complex.I-(x:ℂ)^2/2)‖≤3*|x| ^3 := by
  let z : ℂ := (x:ℂ)*Complex.I
  have hz : ‖z‖=|x| := by unfold z; rw [norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs]
  have he := Complex.norm_exp_sub_sum_le_norm_mul_exp z 3
  have hsum : (∑ m ∈ Finset.range 3,z^m/(m.factorial:ℂ))=
      1+(x:ℂ)*Complex.I-(x:ℂ)^2/2 := by
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one]
    norm_num [z,Complex.I_sq,mul_pow]
    ring
  rw [hsum,hz] at he
  refine he.trans ?_
  rw [mul_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left
    ((Real.exp_le_exp.mpr hx).trans Real.exp_one_lt_three.le) (by positivity)

/-- Variance-weighted second-order Fourier error for any centered
bounded law, needed when several endpoints share a Poisson coordinate. -/
theorem bounded_centered_charFun_error (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (θ M : ℝ) (_hM : 0≤ M) (hθ : |θ| * M≤1)
    (hBound : ∀ᵐ x ∂μ,|x|≤ M) (hMean : ∫ x : ℝ,x ∂μ=0) :
    ‖charFun μ θ-(1-(↑(θ^2*(∫ x : ℝ,x^2 ∂μ)/2:ℝ):ℂ))‖≤
      3*M*|θ| ^3*(∫ x : ℝ,x^2 ∂μ) := by
  let f (x : ℝ) : ℂ := Complex.exp ((↑(θ*x):ℂ)*Complex.I)
  let a : ℂ := (θ:ℂ)*Complex.I
  let b : ℂ := (θ:ℂ)^2/2
  let g (x : ℝ) : ℂ := 1+a*(x:ℂ)-b*((x^2:ℝ):ℂ)
  have hId : Integrable (fun x : ℝ=>(x:ℂ)) μ :=
    Integrable.of_bound (by fun_prop) M (by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using hBound)
  have hSq : Integrable (fun x : ℝ=>(↑(x^2:ℝ):ℂ)) μ :=
    Integrable.of_bound (by fun_prop) (M^2) (by
      filter_upwards [hBound] with x hx
      rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hSqReal : Integrable (fun x : ℝ=>x^2) μ :=
    Integrable.of_bound (by fun_prop) (M^2) (by
      filter_upwards [hBound] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hf : Integrable f μ := Integrable.of_bound (by unfold f; fun_prop) 1
    (Filter.Eventually.of_forall (fun x=>(bounded_phase_norm (θ*x)).le))
  have hg : Integrable g μ :=
    ((integrable_const (1:ℂ)).add (hId.const_mul a)).sub (hSq.const_mul b)
  have hpoint : ∀ᵐ x ∂μ,‖f x-g x‖≤(3*M*|θ| ^3)*x^2 := by
    filter_upwards [hBound] with x hx
    have hc : |θ*x|≤1 := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans hθ
    have he : g x=1+(↑(θ*x):ℂ)*Complex.I-(↑(θ*x):ℂ)^2/2 := by
      unfold g a b
      push_cast
      ring
    rw [he]
    have h := phase_taylor_bound (θ*x) hc
    refine h.trans ?_
    have hv : |x| ^3≤ M*x^2 := by
      rw [pow_succ,sq_abs,mul_comm (x^2)]
      exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    have hb := mul_le_mul_of_nonneg_left hv (show (0:ℝ)≤3*|θ| ^3 by positivity)
    rw [abs_mul,mul_pow]
    convert hb using 1 <;> first | ring | rfl
  have hF : charFun μ θ=∫ x,f x ∂μ := by
    rw [charFun_apply]
    simp only [Real.inner_apply,f]
    congr 1
    funext x
    rw [mul_comm x θ]
  have hG : (∫ x,g x ∂μ)=1-(↑(θ^2*(∫ x : ℝ,x^2 ∂μ)/2:ℝ):ℂ) := by
    unfold g
    have hi : Integrable (fun x : ℝ=>(1:ℂ)+a*(x:ℂ)) μ :=
      (integrable_const _).add (hId.const_mul a)
    rw [integral_sub hi (hSq.const_mul b),integral_add (integrable_const _) (hId.const_mul a),
      integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,
      integral_complex_ofReal,integral_complex_ofReal,hMean]
    unfold b
    push_cast
    ring
  rw [hF,← hG,← integral_sub hf hg]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := integral_mono_ae (hf.sub hg).norm (hSqReal.const_mul (3*M*|θ| ^3)) hpoint
  rw [integral_const_mul] at h
  exact h

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyBoundedGaussianError.lean =====
section
namespace PomeranceSarkozy

open MeasureTheory Finset
open scoped BigOperators

theorem bounded_centered_charFun_normal_error (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (θ M : ℝ) (hM : 0≤ M) (hθ : |θ| * M≤1) (hθ' : |θ|≤1)
    (hBound : ∀ᵐ x ∂μ,|x|≤ M) (hMean : ∫ x : ℝ,x ∂μ=0) :
    let V := ∫ x : ℝ,x^2 ∂μ
    ‖charFun μ θ-Complex.exp (↑(-(θ^2*V/2):ℝ):ℂ)‖≤
      (3*M+M^2)*|θ| ^3*V := by
  let V := ∫ x : ℝ,x^2 ∂μ
  let a := θ^2*V/2
  have hV : 0≤ V := integral_nonneg (fun _=>sq_nonneg _)
  have hV' : V≤ M^2 := by
    have h := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x : ℝ=>sq_nonneg x))
      (integrable_const (M^2)) (hBound.mono fun x hx=>by
        change x^2≤ M^2
        rw [← sq_abs x]
        exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
    simpa only [integral_const,probReal_univ,one_smul] using h
  have ha : 0≤ a := by unfold a; positivity
  have hθsq : θ^2=|θ|^2 := (sq_abs θ).symm
  have ha' : a≤1 := by
    have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg θ) hM) hθ 2
    rw [mul_pow,sq_abs,one_pow] at h
    unfold a
    linarith [mul_le_mul_of_nonneg_left hV' (sq_nonneg θ)]
  have hEq : ‖(1-(a:ℂ))-Complex.exp ((-a:ℝ):ℂ)‖≤ a^2 := by
    have h := Real.norm_exp_sub_one_sub_id_le (x:=-a) (by
      rw [Real.norm_eq_abs,abs_neg,abs_of_nonneg ha]; exact ha')
    rw [← norm_neg,neg_sub,← Complex.ofReal_exp,← Complex.ofReal_one,← Complex.ofReal_sub,
      ← Complex.ofReal_sub,Complex.norm_real,show Real.exp (-a)-(1-a)=Real.exp (-a)-1-(-a) by ring]
    simpa only [norm_neg,Real.norm_of_nonneg ha] using h
  have hAsq : a^2≤ M^2*|θ| ^3*V := by
    have hV₂ : V^2≤ M^2*V := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hV' hV
    have ht₄ : |θ| ^4≤|θ| ^3 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) hθ'
    calc
      _ = |θ| ^4*V^2/4 := by unfold a; rw [hθsq]; ring
      _ ≤ |θ| ^4*V^2 := by linarith [show 0≤|θ| ^4*V^2 by positivity]
      _ ≤ |θ| ^3*(M^2*V) := mul_le_mul ht₄ hV₂ (sq_nonneg _) (by positivity)
      _ = _ := by ring
  change ‖charFun μ θ-Complex.exp ((-a:ℝ):ℂ)‖≤_
  calc
    _ ≤ ‖charFun μ θ-(1-(a:ℂ))‖+‖(1-(a:ℂ))-Complex.exp ((-a:ℝ):ℂ)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 3*M*|θ| ^3*V+a^2 :=
      add_le_add (bounded_centered_charFun_error μ θ M hM hθ hBound hMean) hEq
    _ ≤ _ := by linarith

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyBoundedArray.lean =====
section
namespace PomeranceSarkozy

open Filter Finset MeasureTheory
open scoped Topology BigOperators

theorem bounded_centered_product_normal_error {ι : Type*}
    (S : Finset ι) (μ : ι→ProbabilityMeasure ℝ) (M θ : ℝ)
    (hM : 0≤ M) (hθ : |θ| * M≤1) (hθ' : |θ|≤1)
    (hBound : ∀ i∈S,∀ᵐ x ∂(μ i:Measure ℝ),|x|≤ M)
    (hMean : ∀ i∈S,(∫ x : ℝ,x ∂(μ i:Measure ℝ))=0) :
    let V := ∑ i∈S,∫ x : ℝ,x^2 ∂(μ i:Measure ℝ)
    ‖(∏ i∈S,charFun (μ i:Measure ℝ) θ)-Complex.exp (↑(-(θ^2*V/2):ℝ):ℂ)‖≤
      (3*M+M^2)*|θ| ^3*V := by
  let v (i : ι) := ∫ x : ℝ,x^2 ∂(μ i:Measure ℝ)
  let b (i : ι) : ℂ := Complex.exp (↑(-(θ^2*v i/2):ℝ):ℂ)
  have hb (i : ι) (_hi : i∈S) : ‖b i‖≤1 := by
    unfold b
    rw [Complex.norm_exp,Complex.ofReal_re,Real.exp_le_one_iff]
    have hv : 0≤ v i := integral_nonneg (fun _=>sq_nonneg _)
    exact neg_nonpos.mpr (by positivity)
  have hB : (∏ i∈S,b i)=Complex.exp (↑(-(θ^2*(∑ i∈S,v i)/2):ℝ):ℂ) := by
    have hsum : (∑ i∈S,-(θ^2*v i/2))= -(θ^2*(∑ i∈S,v i)/2) := by
      rw [Finset.sum_neg_distrib,← Finset.sum_div,← Finset.mul_sum]
    unfold b
    rw [← Complex.exp_sum,← hsum]
    congr 1
    exact (map_sum Complex.ofRealHom _ _).symm
  change ‖_ -Complex.exp (↑(-(θ^2*(∑ i∈S,v i)/2):ℝ):ℂ)‖≤_
  rw [← hB]
  refine (norm_prod_sub_prod_le_sum S _ b (fun _ _=>norm_charFun_le_one _) hb).trans ?_
  change (∑ i∈S,‖charFun (μ i:Measure ℝ) θ-b i‖)≤(3*M+M^2)*|θ| ^3*(∑ i∈S,v i)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi=>bounded_centered_charFun_normal_error
    (μ i:Measure ℝ) θ M hM hθ hθ' (hBound i hi) (hMean i hi))

/-- Scalar Fourier CLT for uniformly bounded, centered row variables.
Unlike the Bernoulli-only version, rows may encode linear combinations
of many endpoint indicators from each independent Poisson coordinate. -/
theorem bounded_centered_array_charFun_tendsto {ι : ℕ→Type*}
    (S : (n : ℕ)→Finset (ι n)) (μ : (n : ℕ)→ι n→ProbabilityMeasure ℝ) (M : ℝ) (hM : 0≤ M)
    (hBound : ∀ n i,i∈S n→∀ᵐ x ∂(μ n i:Measure ℝ),|x|≤ M)
    (hMean : ∀ n i,i∈S n→(∫ x : ℝ,x ∂(μ n i:Measure ℝ))=0)
    (a : ℕ→ℝ) (ha : Tendsto a atTop atTop) {v : ℝ}
    (hv : Tendsto (fun n => (∑ i∈S n,∫ x : ℝ,x^2 ∂(μ n i:Measure ℝ))/(a n)^2) atTop (𝓝 v))
    (t : ℝ) :
    Tendsto (fun n=>∏ i∈S n,charFun (μ n i:Measure ℝ) (t/a n)) atTop
      (𝓝 (Complex.exp (↑(-(t^2*v/2):ℝ):ℂ))) := by
  let V (n : ℕ) : ℝ := ∑ i∈S n,∫ x : ℝ,x^2 ∂(μ n i:Measure ℝ)
  let z (n : ℕ) : ℂ := Complex.exp (↑(-((t/a n)^2*V n/2):ℝ):ℂ)
  let f (n : ℕ) : ℂ := ∏ i∈S n,charFun (μ n i:Measure ℝ) (t/a n)
  let C := 3*M+M^2
  have hinv : Tendsto (fun n => (a n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ha
  have ht : Tendsto (fun n => t/a n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hinv.const_mul t
  have hbound : Tendsto (fun n=>C*|t/a n| ^3*V n) atTop (𝓝 0) := by
    have h := (hv.mul hinv).const_mul (C*|t| ^3)
    simp only [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [ha.eventually_gt_atTop (0:ℝ)] with n hn
    change C*|t| ^3*((V n/(a n)^2)*(a n)⁻¹)=C*|t/a n| ^3*V n
    rw [abs_div,abs_of_nonneg hn.le,div_pow]
    field_simp
  have hz : Tendsto z atTop (𝓝 (Complex.exp (↑(-(t^2*v/2):ℝ):ℂ))) := by
    have h : Tendsto (fun n => -(t^2*(V n/(a n)^2)/2)) atTop (𝓝 (-(t^2*v/2))) :=
      ((hv.const_mul (t^2)).div_const 2).neg
    have h' : Tendsto (fun n => -((t/a n)^2*V n/2)) atTop (𝓝 (-(t^2*v/2))) := by
      refine h.congr (fun n=>?_ )
      rw [div_pow,div_mul_eq_mul_div]
      ring
    exact (Complex.continuous_exp.tendsto _).comp ((Complex.continuous_ofReal.tendsto _).comp h')
  have hfz : Tendsto (fun n=>f n-z n) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ hbound
    have htAbs : Tendsto (fun n=>|t/a n|) atTop (𝓝 0) := by simpa only [abs_zero] using ht.abs
    have htM : Tendsto (fun n=>|t/a n| * M) atTop (𝓝 0) := by simpa only [zero_mul] using htAbs.mul_const M
    filter_upwards [htAbs.eventually_lt_const (by norm_num : (0:ℝ)<1),
      htM.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n hn hm
    exact bounded_centered_product_normal_error (S n) (μ n) M _ hM hm.le hn.le (hBound n) (hMean n)
  simpa only [sub_add_cancel,zero_add] using hfz.add hz

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyIndependentArrayLaw.lean =====
section
namespace PomeranceSarkozy

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal BigOperators

noncomputable def independentArrayScaledLaw {Ω : ℕ → Type*}
    [∀ n,MeasurableSpace (Ω n)] {ι : ℕ → Type*} (S : (n : ℕ) → Finset (ι n))
    (P : (n : ℕ) → Measure (Ω n)) [∀ n,IsProbabilityMeasure (P n)]
    (X : (n : ℕ) → ι n → Ω n → ℝ) (hX : ∀ n i,Measurable (X n i))
    (a : ℕ → ℝ) (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(P n).map (fun ω => (a n)⁻¹*(∑ i∈S n,X n i ω)),
    (Measure.isProbabilityMeasure_map_iff (by
      exact (Measurable.const_mul (Finset.measurable_sum _ (fun i _ => hX n i)) _).aemeasurable)).2 inferInstance⟩

/-- Distributional CLT for a centered, uniformly bounded independent
array on the actual row spaces. The variance may be zero. -/
theorem independent_bounded_array_law_tendsto {Ω : ℕ → Type*}
    [∀ n,MeasurableSpace (Ω n)] {ι : ℕ → Type*} (S : (n : ℕ) → Finset (ι n))
    (P : (n : ℕ) → Measure (Ω n)) [∀ n,IsProbabilityMeasure (P n)]
    (X : (n : ℕ) → ι n → Ω n → ℝ) (hX : ∀ n i,Measurable (X n i))
    (hInd : ∀ n,iIndepFun (X n) (P n))
    (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ n i,i ∈ S n → ∀ᵐ ω ∂P n,|X n i ω| ≤ M)
    (hMean : ∀ n i,i ∈ S n → (∫ ω,X n i ω ∂P n) = 0)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop) (v : ℝ≥0)
    (hv : Tendsto (fun n => (∑ i∈S n,∫ ω,X n i ω^2 ∂P n)/(a n)^2) atTop (𝓝 (v:ℝ))) :
    Tendsto (independentArrayScaledLaw S P X hX a) atTop
      (𝓝 (⟨gaussianReal 0 v,inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  let σ (n : ℕ) (i : ι n) : ProbabilityMeasure ℝ :=
    ⟨(P n).map (X n i),(Measure.isProbabilityMeasure_map_iff (hX n i).aemeasurable).2 inferInstance⟩
  have hBound' (n : ℕ) (i : ι n) (hi : i∈S n) :
      ∀ᵐ x ∂(σ n i:Measure ℝ),|x| ≤ M := by
    change ∀ᵐ x ∂(P n).map (X n i), |x| ≤ M
    exact (ae_map_iff (hX n i).aemeasurable (measurableSet_le (by fun_prop) measurable_const)).mpr
      (hBound n i hi)
  have hMean' (n : ℕ) (i : ι n) (hi : i∈S n) :
      (∫ x : ℝ,x ∂(σ n i:Measure ℝ)) = 0 := by
    change (∫ x : ℝ,x ∂(P n).map (X n i)) = 0
    rw [integral_map (hX n i).aemeasurable (by fun_prop)]
    exact hMean n i hi
  have hVar (n : ℕ) (i : ι n) : (∫ x : ℝ,x^2 ∂(σ n i:Measure ℝ)) = ∫ ω,X n i ω^2 ∂P n := by
    change (∫ x : ℝ,x^2 ∂(P n).map (X n i)) = _
    rw [integral_map (hX n i).aemeasurable (by fun_prop)]
  have hv' : Tendsto (fun n => (∑ i∈S n,∫ x : ℝ,x^2 ∂(σ n i:Measure ℝ))/(a n)^2)
      atTop (𝓝 (v:ℝ)) := by simpa only [hVar] using hv
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  have h := bounded_centered_array_charFun_tendsto S σ M hM hBound' hMean' a ha hv' t
  have hlim : charFun (gaussianReal 0 v) t = Complex.exp (↑(-(t^2*(v:ℝ)/2):ℝ):ℂ) := by
    rw [charFun_gaussianReal]
    congr 1
    push_cast
    ring
  change Tendsto (fun n => charFun (independentArrayScaledLaw S P X hX a n : Measure ℝ) t)
    atTop (𝓝 (charFun (gaussianReal 0 v) t))
  rw [hlim]
  refine h.congr (fun n => ?_)
  have hSum : Measurable (fun ω : Ω n => ∑ i∈S n,X n i ω) :=
    Finset.measurable_sum _ (fun i _ => hX n i)
  change _ = charFun ((P n).map (fun ω => (a n)⁻¹*(∑ i∈S n,X n i ω))) t
  rw [charFun_map_mul_comp hSum.aemeasurable,
    (hInd n).restrict (S n) |>.charFun_map_fun_finsetSum_eq_prod (fun i _ => (hX n i).aemeasurable)]
  rw [Finset.prod_apply,div_eq_inv_mul]
  rfl

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyPoissonAtom.lean =====
section
namespace PomeranceSarkozy

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable def bernoulliNatMass (b : ℝ) (k : ℕ) : ℝ :=
  if k=0 then 1-b else if k=1 then b else 0

noncomputable def poissonNatMass (b : ℝ≥0) (k : ℕ) : ℝ :=
  (poissonMeasure b).real {k}

theorem poissonNatMass_hasSum (b : ℝ≥0) : HasSum (poissonNatMass b) 1 := by
  change HasSum (fun k => (poissonMeasure b).real {k}) 1
  simp_rw [poissonMeasure_real_singleton]
  exact hasSum_one_poissonMeasure b

theorem bernoulliNatMass_hasSum (b : ℝ) : HasSum (bernoulliNatMass b) 1 := by
  have h : bernoulliNatMass b =
      (fun k : ℕ => (if k=0 then 1-b else 0)+(if k=1 then b else 0)) := by
    funext k
    by_cases h₀ : k=0
    · subst k
      norm_num [bernoulliNatMass]
    · simp [bernoulliNatMass,h₀]
  rw [h]
  have h₀ : HasSum (fun k : ℕ => if k=0 then 1-b else 0) (1-b) := hasSum_ite_eq _ _
  have h₁ : HasSum (fun k : ℕ => if k=1 then b else 0) b := hasSum_ite_eq _ _
  simpa using h₀.add h₁

/-- Exact distance to the true Poisson measure. Only the atom at one
has a positive Bernoulli-minus-Poisson discrepancy. -/
theorem bernoulli_poisson_nat_hasSum_l1 (b : ℝ≥0) :
    HasSum (fun k => |bernoulliNatMass (b:ℝ) k - poissonNatMass b k|)
      (2*(b:ℝ)*(1-Real.exp (-(b:ℝ)))) := by
  let d (k : ℕ) := bernoulliNatMass (b:ℝ) k-poissonNatMass b k
  have hzero : HasSum d 0 := by
    simpa [d] using (bernoulliNatMass_hasSum (b:ℝ)).sub (poissonNatMass_hasSum b)
  have hnonpos (k : ℕ) (hk : k≠1) : d k≤0 := by
    by_cases h₀ : k=0
    · subst k
      have h := Real.add_one_le_exp (-(b:ℝ))
      simp [d,bernoulliNatMass,poissonNatMass,poissonMeasure_real_singleton]
      linarith
    · simp [d,bernoulliNatMass,h₀,hk,poissonNatMass,poissonMeasure_real_singleton]
      positivity
  have h₁ : d 1=(b:ℝ)*(1-Real.exp (-(b:ℝ))) := by
    norm_num [d,bernoulliNatMass,poissonNatMass,poissonMeasure_real_singleton]
    ring
  have h₁' : 0≤ d 1 := by
    rw [h₁]
    exact mul_nonneg b.coe_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr b.coe_nonneg)))
  have hpoint (k : ℕ) : |d k|=(if k=1 then 2*d 1 else 0)-d k := by
    by_cases hk : k=1
    · subst k
      rw [if_pos rfl,abs_of_nonneg h₁']
      ring
    · rw [if_neg hk,abs_of_nonpos (hnonpos k hk)]
      ring
  change HasSum (fun k => |d k|) _
  simp_rw [hpoint]
  have hsingle : HasSum (fun k : ℕ => if k=1 then 2*d 1 else 0) (2*d 1) := hasSum_ite_eq _ _
  simpa [h₁,mul_assoc] using hsingle.sub hzero

theorem bernoulli_poisson_nat_l1_le (b : ℝ≥0) :
    (∑' k, |bernoulliNatMass (b:ℝ) k-poissonNatMass b k|)≤2*(b:ℝ)^2 := by
  rw [(bernoulli_poisson_nat_hasSum_l1 b).tsum_eq]
  have h := Real.add_one_le_exp (-(b:ℝ))
  calc
    _ ≤ (2*(b:ℝ))*(b:ℝ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyPoissonMoments.lean =====
section
namespace PomeranceSarkozy

open scoped NNReal
open ProbabilityTheory

private theorem descFactorial_poisson_shift (b : ℝ≥0) (a k : ℕ) :
    ((k+a).descFactorial a:ℝ)*poissonNatMass b (k+a)=(b:ℝ)^a*poissonNatMass b k := by
  have h := Nat.factorial_mul_descFactorial (n:=k+a) (k:=a) (by omega)
  rw [Nat.add_sub_cancel] at h
  have h' : (k.factorial:ℝ)*((k+a).descFactorial a:ℝ)=((k+a).factorial:ℝ) := by
    exact_mod_cast h
  have hk : (k.factorial:ℝ)≠0 := by positivity
  have hk' : ((k+a).factorial:ℝ)≠0 := by positivity
  unfold poissonNatMass
  rw [poissonMeasure_real_singleton,poissonMeasure_real_singleton,pow_add]
  field_simp
  rw [← h']
  ring

set_option maxHeartbeats 1000000 in
/-- All factorial moments of the actual Mathlib Poisson measure.
The initially missing terms vanish, and the positive tail reduces
termwise to another copy of the normalized Poisson series. -/
theorem poisson_descFactorial_hasSum (b : ℝ≥0) (a : ℕ) :
    HasSum (fun k : ℕ => (k.descFactorial a:ℝ)*poissonNatMass b k) ((b:ℝ)^a) := by
  let f : ℕ→ℝ := fun k => (k.descFactorial a:ℝ)*poissonNatMass b k
  have hz : (∑ k ∈ Finset.range a,f k)=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    change (k.descFactorial a:ℝ)*poissonNatMass b k=0
    rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hk),Nat.cast_zero,zero_mul]
  have he : (fun k : ℕ => f (k+a))=fun k => (b:ℝ)^a*poissonNatMass b k :=
    funext (descFactorial_poisson_shift b a)
  change HasSum f ((b:ℝ)^a)
  rw [← hasSum_nat_add_iff' a,hz,sub_zero,he]
  simpa only [mul_one] using (poissonNatMass_hasSum b).mul_left ((b:ℝ)^a)

theorem poisson_mean_hasSum (b : ℝ≥0) :
    HasSum (fun k : ℕ => (k:ℝ)*poissonNatMass b k) (b:ℝ) := by
  simpa [Nat.descFactorial_one] using poisson_descFactorial_hasSum b 1

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyCountableVariation.lean =====
section
namespace PomeranceSarkozy

open scoped ENNReal BigOperators

variable {A B : Type*}

noncomputable def atomicMass (p : A→ℝ) : ℝ≥0∞ := ∑' a,ENNReal.ofReal (p a)

noncomputable def atomicL1 (p q : A→ℝ) : ℝ≥0∞ := ∑' a,ENNReal.ofReal |p a-q a|

theorem pair_atomicMass (p : A→ℝ) (q : B→ℝ)
    (hp : ∀ a,0≤ p a) :
    atomicMass (fun z : A×B => p z.1*q z.2)=atomicMass p*atomicMass q := by
  unfold atomicMass
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.ofReal_mul (hp _),ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]

/-- Finite or countable atomic product bound, expressed in extended
nonnegative reals so no artificial finite truncation is needed. -/
theorem pair_atomicL1_le (p p' : A→ℝ) (q q' : B→ℝ)
    (hp' : ∀ a,0≤ p' a) (hq : ∀ b,0≤ q b)
    (hp'₁ : atomicMass p'=1) (hq₁ : atomicMass q=1) :
    atomicL1 (fun z : A×B => p z.1*q z.2) (fun z => p' z.1*q' z.2)
      ≤ atomicL1 p p'+atomicL1 q q' := by
  have he (z : A×B) :
      ENNReal.ofReal |p z.1*q z.2-p' z.1*q' z.2| ≤
        ENNReal.ofReal |p z.1-p' z.1| * ENNReal.ofReal (q z.2) +
          ENNReal.ofReal (p' z.1) * ENNReal.ofReal |q z.2-q' z.2| := by
    have h : p z.1*q z.2-p' z.1*q' z.2 =
        (p z.1-p' z.1)*q z.2+p' z.1*(q z.2-q' z.2) := by ring
    rw [h,← ENNReal.ofReal_mul (abs_nonneg _),← ENNReal.ofReal_mul (hp' _),
      ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (hq _))
        (mul_nonneg (hp' _) (abs_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    simpa only [abs_mul,abs_of_nonneg (hp' _),abs_of_nonneg (hq _)] using
      abs_add_le ((p z.1-p' z.1)*q z.2) (p' z.1*(q z.2-q' z.2))
  calc
    _ ≤ ∑' z : A×B,(
        ENNReal.ofReal |p z.1-p' z.1| * ENNReal.ofReal (q z.2) +
          ENNReal.ofReal (p' z.1) * ENNReal.ofReal |q z.2-q' z.2|) :=
      ENNReal.tsum_le_tsum he
    _ = _ := by
      rw [ENNReal.tsum_add,ENNReal.tsum_prod',ENNReal.tsum_prod']
      simp_rw [ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_right]
      change atomicL1 p p'*atomicMass q+atomicMass p'*atomicL1 q q'=_
      rw [hq₁,hp'₁,mul_one,one_mul]

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyCountableProduct.lean =====
section
namespace PomeranceSarkozy

open scoped ENNReal BigOperators

variable {A : Type*}

def realTupleMass {n : ℕ} (p : Fin n→A→ℝ) (z : Fin n→A) : ℝ :=
  ∏ i,p i (z i)

theorem realTupleMass_nonneg {n : ℕ} (p : Fin n→A→ℝ)
    (hp : ∀ i a,0≤ p i a) (z : Fin n→A) : 0≤ realTupleMass p z :=
  Finset.prod_nonneg fun _ _ => hp _ _

theorem realTupleMass_cons {n : ℕ} (p : Fin (n+1)→A→ℝ) (z : A×(Fin n→A)) :
    realTupleMass p (Fin.consEquiv (fun _ => A) z) =
      p 0 z.1*realTupleMass (fun i => p i.succ) z.2 := by
  unfold realTupleMass
  rw [Fin.prod_univ_succ]
  simp

theorem realTupleMass_atomicMass {n : ℕ} (p : Fin n→A→ℝ)
    (hp : ∀ i a,0≤ p i a) (hp₁ : ∀ i,atomicMass (p i)=1) :
    atomicMass (realTupleMass p)=1 := by
  induction n with
  | zero =>
    let _ : Unique (Fin 0→A) :=
      { default := Fin.elim0
        uniq := fun a => funext fun i => Fin.elim0 i }
    simp [atomicMass,realTupleMass]
  | succ n ih =>
    calc
      _ = atomicMass (fun z : A×(Fin n→A) => p 0 z.1*realTupleMass (fun i => p i.succ) z.2) := by
        unfold atomicMass
        rw [← (Fin.consEquiv (fun _ => A)).tsum_eq]
        simp_rw [realTupleMass_cons]
      _ = _ := by rw [pair_atomicMass _ _ (hp 0),hp₁,ih _ (fun i => hp i.succ)
        (fun i => hp₁ i.succ),mul_one]

theorem realTupleMass_atomicL1_le {n : ℕ} (p q : Fin n→A→ℝ)
    (hp : ∀ i a,0≤ p i a) (hq : ∀ i a,0≤ q i a)
    (hp₁ : ∀ i,atomicMass (p i)=1) (hq₁ : ∀ i,atomicMass (q i)=1) :
    atomicL1 (realTupleMass p) (realTupleMass q) ≤ ∑ i,atomicL1 (p i) (q i) := by
  induction n with
  | zero => simp [atomicL1,realTupleMass]
  | succ n ih =>
    let pTail := fun i : Fin n => p i.succ
    let qTail := fun i : Fin n => q i.succ
    calc
      _ = atomicL1 (fun z : A×(Fin n→A) => p 0 z.1*realTupleMass pTail z.2)
                   (fun z => q 0 z.1*realTupleMass qTail z.2) := by
        unfold atomicL1
        rw [← (Fin.consEquiv (fun _ => A)).tsum_eq]
        simp_rw [realTupleMass_cons]
        rfl
      _ ≤ atomicL1 (p 0) (q 0) + atomicL1 (realTupleMass pTail) (realTupleMass qTail) :=
        pair_atomicL1_le _ _ _ _ (hq 0) (realTupleMass_nonneg _ (fun i => hp i.succ))
          (hq₁ 0) (realTupleMass_atomicMass _ (fun i => hp i.succ) (fun i => hp₁ i.succ))
      _ ≤ _ := by
        rw [Fin.sum_univ_succ]
        exact add_le_add_right (ih pTail qTail (fun i=>hp i.succ) (fun i=>hq i.succ)
          (fun i=>hp₁ i.succ) (fun i=>hq₁ i.succ)) _

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyPoissonTuple.lean =====
section
namespace PomeranceSarkozy

open scoped NNReal ENNReal BigOperators
open ProbabilityTheory

theorem bernoulliNatMass_nonneg {b : ℝ} (hb : 0≤ b) (hb₁ : b≤1) (k : ℕ) :
    0≤ bernoulliNatMass b k := by
  unfold bernoulliNatMass
  split
  · exact sub_nonneg.mpr hb₁
  · split
    · exact hb
    · rfl

theorem poissonNatMass_nonneg (b : ℝ≥0) (k : ℕ) : 0≤ poissonNatMass b k := by
  unfold poissonNatMass
  rw [poissonMeasure_real_singleton]
  positivity

theorem bernoulliNatMass_atomicMass {b : ℝ} (hb : 0≤ b) (hb₁ : b≤1) :
    atomicMass (bernoulliNatMass b)=1 := by
  unfold atomicMass
  rw [← ENNReal.ofReal_tsum_of_nonneg (bernoulliNatMass_nonneg hb hb₁)
    (bernoulliNatMass_hasSum b).summable, (bernoulliNatMass_hasSum b).tsum_eq,
    ENNReal.ofReal_one]

theorem poissonNatMass_atomicMass (b : ℝ≥0) : atomicMass (poissonNatMass b)=1 := by
  unfold atomicMass
  rw [← ENNReal.ofReal_tsum_of_nonneg (poissonNatMass_nonneg b)
    (poissonNatMass_hasSum b).summable, (poissonNatMass_hasSum b).tsum_eq,ENNReal.ofReal_one]

theorem bernoulli_poisson_atomicL1_le (b : ℝ≥0) :
    atomicL1 (bernoulliNatMass (b:ℝ)) (poissonNatMass b)≤ ENNReal.ofReal (2*(b:ℝ)^2) := by
  unfold atomicL1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _)
    (bernoulli_poisson_nat_hasSum_l1 b).summable]
  exact ENNReal.ofReal_le_ofReal (bernoulli_poisson_nat_l1_le b)

/-- Multicoordinate law comparison using the true Poisson marginals,
including all nonnegative integers in each marginal. -/
theorem bernoulli_poisson_tuple_le {n : ℕ} (b : Fin n→ℝ≥0) (hb : ∀ i,(b i:ℝ)≤1) :
    atomicL1 (realTupleMass (fun i => bernoulliNatMass (b i:ℝ)))
      (realTupleMass (fun i => poissonNatMass (b i))) ≤
      ∑ i,ENNReal.ofReal (2*(b i:ℝ)^2) :=
  (realTupleMass_atomicL1_le _ _
    (fun i => bernoulliNatMass_nonneg (b i).coe_nonneg (hb i))
    (fun i => poissonNatMass_nonneg (b i))
    (fun i => bernoulliNatMass_atomicMass (b i).coe_nonneg (hb i))
    (fun i => poissonNatMass_atomicMass (b i))).trans
      (Finset.sum_le_sum (fun i _ => bernoulli_poisson_atomicL1_le (b i)))

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyPoissonVariance.lean =====
section
namespace PomeranceSarkozy

open scoped NNReal ENNReal BigOperators

private theorem natSquare_descFactorial (k : ℕ) :
    (k:ℝ)^2=(k.descFactorial 2:ℝ)+(k:ℝ) := by
  cases k with
  | zero => norm_num [Nat.descFactorial_succ]
  | succ k =>
    rw [Nat.descFactorial_succ,Nat.descFactorial_one,Nat.succ_sub_one,Nat.cast_mul,Nat.cast_succ]
    ring

theorem poisson_square_hasSum (b : ℝ≥0) :
    HasSum (fun k : ℕ => (k:ℝ)^2*poissonNatMass b k) ((b:ℝ)^2+b) := by
  have he : (fun k : ℕ => (k:ℝ)^2*poissonNatMass b k) =
      fun k : ℕ => (k.descFactorial 2:ℝ)*poissonNatMass b k+(k:ℝ)*poissonNatMass b k := by
    funext k
    rw [natSquare_descFactorial,add_mul]
  rw [he]
  exact (poisson_descFactorial_hasSum b 2).add (poisson_mean_hasSum b)

/-- Centered second moment of the actual Poisson law. -/
theorem poisson_variance_hasSum (b : ℝ≥0) :
    HasSum (fun k : ℕ => ((k:ℝ)-(b:ℝ))^2*poissonNatMass b k) (b:ℝ) := by
  have hm := (poisson_mean_hasSum b).mul_left (2*(b:ℝ))
  have hconst := (poissonNatMass_hasSum b).mul_left ((b:ℝ)^2)
  have hc := ((poisson_square_hasSum b).sub hm).add hconst
  have he : (fun k : ℕ => ((k:ℝ)-(b:ℝ))^2*poissonNatMass b k) =
      (fun k : ℕ => (k:ℝ)^2*poissonNatMass b k -
        2*(b:ℝ)*((k:ℝ)*poissonNatMass b k)+(b:ℝ)^2*poissonNatMass b k) := by
    funext k
    ring
  rw [he]
  convert hc using 1 <;> first | ring | rfl

/-- Poisson survival mass as an extended nonnegative sum. -/
noncomputable def poissonSurvival (b : ℝ≥0) (h : ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, if h< k then ENNReal.ofReal (poissonNatMass b k) else 0

/-- Exact all-threshold survival-sum identity. -/
theorem poissonSurvival_tsum (b : ℝ≥0) :
    (∑' h,poissonSurvival b h)=ENNReal.ofReal (b:ℝ) := by
  unfold poissonSurvival
  rw [ENNReal.tsum_comm]
  have hstep (k : ℕ) :
      (∑' h : ℕ, if h< k then ENNReal.ofReal (poissonNatMass b k) else 0) =
        ENNReal.ofReal ((k:ℝ)*poissonNatMass b k) := by
    rw [tsum_eq_sum (s:=Finset.range k)]
    · simp only [← Finset.mem_range,Finset.sum_ite_mem,Finset.inter_self,Finset.sum_const,
        Finset.card_range,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg k),ENNReal.ofReal_natCast]
    · intro h hh
      exact if_neg (fun hh' => hh (Finset.mem_range.mpr hh'))
  simp_rw [hstep]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k =>
    mul_nonneg (Nat.cast_nonneg k) (poissonNatMass_nonneg b k))
    (poisson_mean_hasSum b).summable,(poisson_mean_hasSum b).tsum_eq]

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyModelThresholdLaw.lean =====
section
namespace PomeranceSarkozy

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal BigOperators

private noncomputable def thresholdIndicator (h : ℕ) : ℕ → ℝ :=
  (Set.Ioi h).indicator (fun _ ↦ 1)

/-- Number of coordinates whose counts exceed their corresponding offsets. -/
noncomputable def thresholdVectorCount (I : Finset ℕ) (x : ↥I → ℕ) : ℝ :=
  ∑ h : ↥I, if (h : ℕ) < x h then 1 else 0

noncomputable def poissonThresholdMean (I : Finset ℕ) (b : ℝ≥0) : ℝ :=
  ∑ h ∈ I, (poissonSurvival b h).toReal

noncomputable def poissonThresholdVariance (I : Finset ℕ) (b : ℝ≥0) : ℝ :=
  ∑ h ∈ I, (poissonSurvival b h).toReal * (1 - (poissonSurvival b h).toReal)

theorem poissonMeasure_Ioi_eq_survival (b : ℝ≥0) (h : ℕ) :
    poissonMeasure b (Set.Ioi h) = poissonSurvival b h := by
  rw [← Measure.tsum_indicator_apply_singleton (poissonMeasure b) (Set.Ioi h) .of_discrete]
  congr 1
  funext k
  simp only [Set.indicator_apply, Set.mem_Ioi, poissonNatMass,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem integral_thresholdIndicator (b : ℝ≥0) (h : ℕ) :
    (∫ k, thresholdIndicator h k ∂poissonMeasure b) = (poissonSurvival b h).toReal := by
  rw [thresholdIndicator, integral_indicator_const 1 .of_discrete, smul_eq_mul, mul_one,
    measureReal_def, poissonMeasure_Ioi_eq_survival]

private theorem integrable_thresholdIndicator (b : ℝ≥0) (h : ℕ) :
    Integrable (thresholdIndicator h) (poissonMeasure b) := by
  unfold thresholdIndicator
  exact (integrable_const _).indicator .of_discrete

private theorem integral_centered_thresholdIndicator (b : ℝ≥0) (h : ℕ) :
    (∫ k, thresholdIndicator h k - (poissonSurvival b h).toReal ∂poissonMeasure b) = 0 := by
  rw [integral_sub (integrable_thresholdIndicator b h) (integrable_const _),
    integral_thresholdIndicator, integral_const, probReal_univ, one_smul, sub_self]

private theorem integral_sq_centered_thresholdIndicator (b : ℝ≥0) (h : ℕ) :
    (∫ k, (thresholdIndicator h k - (poissonSurvival b h).toReal)^2 ∂poissonMeasure b) =
      (poissonSurvival b h).toReal * (1 - (poissonSurvival b h).toReal) := by
  let p := (poissonSurvival b h).toReal
  have e (k : ℕ) : (thresholdIndicator h k - p)^2 =
      (1 - 2*p)*thresholdIndicator h k + p^2 := by
    simp only [thresholdIndicator, Set.indicator_apply, Set.mem_Ioi]
    split <;> ring
  change (∫ k, (thresholdIndicator h k - p)^2 ∂poissonMeasure b) = p*(1-p)
  simp_rw [e]
  rw [integral_add ((integrable_thresholdIndicator b h).const_mul _) (integrable_const _),
    integral_const_mul, integral_thresholdIndicator, integral_const, probReal_univ, one_smul]
  change (1 - 2*p)*p + p^2 = p*(1-p)
  ring

private theorem abs_centered_thresholdIndicator_le_one (b : ℝ≥0) (h k : ℕ) :
    |thresholdIndicator h k - (poissonSurvival b h).toReal| ≤ 1 := by
  have hl : 0 ≤ (poissonSurvival b h).toReal := ENNReal.toReal_nonneg
  have hu : (poissonSurvival b h).toReal ≤ 1 := by
    rw [← poissonMeasure_Ioi_eq_survival]
    exact measureReal_le_one
  apply abs_le.mpr
  simp only [thresholdIndicator, Set.indicator_apply, Set.mem_Ioi]
  split <;> constructor <;> linarith

theorem measurable_thresholdVectorCount (I : Finset ℕ) :
    Measurable (thresholdVectorCount I) := .of_discrete

/-- Law of the centered and scaled threshold count under the actual
product of Poisson measures on the finite window. -/
noncomputable def poissonThresholdScaledLaw (I : Finset ℕ) (b : ℝ≥0) (c a : ℝ) :
    ProbabilityMeasure ℝ :=
  ⟨(Measure.pi (fun _ : ↥I ↦ poissonMeasure b)).map
    (fun x ↦ (thresholdVectorCount I x - c) / a),
    (Measure.isProbabilityMeasure_map_iff
      (((measurable_thresholdVectorCount I).sub_const c).div_const a).aemeasurable).2
      inferInstance⟩

private theorem sum_threshold_centered (I : Finset ℕ) (b : ℝ≥0) (x : ↥I → ℕ) :
    (∑ h : ↥I, (thresholdIndicator h (x h) - (poissonSurvival b h).toReal)) =
      thresholdVectorCount I x - poissonThresholdMean I b := by
  rw [Finset.sum_sub_distrib]
  simp only [thresholdVectorCount, thresholdIndicator, Set.indicator_apply, Set.mem_Ioi,
    poissonThresholdMean]
  rw [Finset.sum_coe_sort I (fun h ↦ (poissonSurvival b h).toReal)]

private theorem poisson_threshold_mean_centered_law_tendsto (I : ℕ → Finset ℕ)
    (b : ℕ → ℝ≥0) (a : ℕ → ℝ) (ha : Tendsto a atTop atTop) (v : ℝ≥0)
    (hv : Tendsto (fun n ↦ poissonThresholdVariance (I n) (b n) / (a n)^2)
      atTop (𝓝 (v : ℝ))) :
    Tendsto (fun n ↦ poissonThresholdScaledLaw (I n) (b n)
      (poissonThresholdMean (I n) (b n)) (a n)) atTop
      (𝓝 (⟨gaussianReal 0 v, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  let P (n : ℕ) := Measure.pi (fun _ : ↥(I n) ↦ poissonMeasure (b n))
  let f (n : ℕ) (h : ↥(I n)) (k : ℕ) :=
    thresholdIndicator h k - (poissonSurvival (b n) h).toReal
  let X (n : ℕ) (h : ↥(I n)) (x : ↥(I n) → ℕ) := f n h (x h)
  let hX : ∀ n h, Measurable (X n h) := fun _ _ ↦ .of_discrete
  have hInd (n : ℕ) : iIndepFun (X n) (P n) :=
    iIndepFun_pi (X := f n) (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have hBound (n : ℕ) (h : ↥(I n)) : ∀ᵐ x ∂P n, |X n h x| ≤ 1 :=
    Eventually.of_forall (fun x ↦ abs_centered_thresholdIndicator_le_one (b n) h (x h))
  have hEval (n : ℕ) (h : ↥(I n)) (g : ℕ → ℝ) :
      (∫ x, g (x h) ∂P n) = ∫ k, g k ∂poissonMeasure (b n) := by
    rw [← (measurePreserving_eval (fun _ : ↥(I n) ↦ poissonMeasure (b n)) h).map_eq,
      integral_map (measurable_pi_apply h).aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  have hMean (n : ℕ) (h : ↥(I n)) : (∫ x, X n h x ∂P n) = 0 := by
    change (∫ x, f n h (x h) ∂P n) = 0
    rw [hEval, integral_centered_thresholdIndicator]
  have hVar (n : ℕ) :
      (∑ h : ↥(I n), ∫ x, X n h x ^ 2 ∂P n) = poissonThresholdVariance (I n) (b n) := by
    unfold poissonThresholdVariance
    rw [← Finset.sum_coe_sort (I n)
      (fun h ↦ (poissonSurvival (b n) h).toReal * (1 - (poissonSurvival (b n) h).toReal))]
    refine Finset.sum_congr rfl (fun h _ ↦ ?_)
    exact (hEval n h (fun k ↦ f n h k ^ 2)).trans
      (integral_sq_centered_thresholdIndicator (b n) h)
  have h := independent_bounded_array_law_tendsto (fun n ↦ Finset.univ : (n : ℕ) → Finset ↥(I n))
    P X hX hInd 1 zero_le_one (fun n h _ ↦ hBound n h) (fun n h _ ↦ hMean n h) a ha v (by
      simpa only [hVar] using hv)
  refine h.congr (fun n ↦ ?_)
  apply Subtype.ext
  change (P n).map (fun x ↦ (a n)⁻¹ * (∑ h : ↥(I n), X n h x)) =
    (P n).map (fun x ↦ (thresholdVectorCount (I n) x - poissonThresholdMean (I n) (b n)) / a n)
  congr 1
  funext x
  change (a n)⁻¹ * (∑ h : ↥(I n), (thresholdIndicator h (x h) -
    (poissonSurvival (b n) h).toReal)) = _
  rw [sum_threshold_centered, div_eq_mul_inv, mul_comm]

/-- Gaussian weak limit for the finite Poisson threshold count. The
deterministic center can differ from the exact mean by a lower-order term. -/
theorem poisson_threshold_scaledLaw_tendsto (I : ℕ → Finset ℕ)
    (b : ℕ → ℝ≥0) (c a : ℕ → ℝ) (ha : Tendsto a atTop atTop) (v : ℝ≥0)
    (hc : Tendsto (fun n ↦ (poissonThresholdMean (I n) (b n) - c n) / a n) atTop (𝓝 0))
    (hv : Tendsto (fun n ↦ poissonThresholdVariance (I n) (b n) / (a n)^2)
      atTop (𝓝 (v : ℝ))) :
    Tendsto (fun n ↦ poissonThresholdScaledLaw (I n) (b n) (c n) (a n)) atTop
      (𝓝 (⟨gaussianReal 0 v, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  let d (n : ℕ) := (poissonThresholdMean (I n) (b n) - c n) / a n
  let M (n : ℕ) := poissonThresholdScaledLaw (I n) (b n) (poissonThresholdMean (I n) (b n)) (a n)
  have hM := poisson_threshold_mean_centered_law_tendsto I b a ha v hv
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  have h := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hM t
  have he : Tendsto (fun r : ℝ ↦ Complex.exp ((↑(r * t) : ℂ) * Complex.I)) (𝓝 0)
      (𝓝 1) := by
    have hcont : Continuous (fun r : ℝ ↦ Complex.exp ((↑(r * t) : ℂ) * Complex.I)) := by
      fun_prop
    have hzero : Complex.exp ((↑((0 : ℝ) * t) : ℂ) * Complex.I) = 1 := by simp
    rw [← hzero]
    exact hcont.continuousAt
  refine (show Tendsto (fun n ↦ charFun (M n : Measure ℝ) t *
    Complex.exp ((↑(d n * t) : ℂ) * Complex.I)) atTop
    (𝓝 (charFun (gaussianReal 0 v) t)) from by
      simpa only [M, d, Function.comp_def, ProbabilityMeasure.coe_mk, mul_one] using h.mul (he.comp hc)).congr
      (fun n ↦ ?_)
  have hMap : (poissonThresholdScaledLaw (I n) (b n) (c n) (a n) : Measure ℝ) =
      (M n : Measure ℝ).map (· + d n) := by
    let g (x : ↥(I n) → ℕ) :=
      (thresholdVectorCount (I n) x - poissonThresholdMean (I n) (b n)) / a n
    change (Measure.pi (fun _ : ↥(I n) ↦ poissonMeasure (b n))).map
        (fun x ↦ (thresholdVectorCount (I n) x - c n) / a n) =
      ((Measure.pi (fun _ : ↥(I n) ↦ poissonMeasure (b n))).map g).map (· + d n)
    rw [Measure.map_map (by fun_prop) Measurable.of_discrete]
    congr 1
    funext x
    dsimp [g, d]
    rw [← add_div]
    ring
  rw [hMap, charFun_map_add_const]
  simp [mul_comm]

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyPoissonDifferenceChar.lean =====
section
namespace PomeranceSarkozy

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory

/-- The actual product of the two Poisson draws, pushed forward
by their real difference. -/
noncomputable def poissonDifferenceLaw (b : ℝ≥0) : Measure ℝ :=
  (Po(ℝ,b).prod Po(ℝ,b)).map (fun x : ℝ×ℝ => x.1-x.2)

theorem poissonDifferenceLaw_isProbabilityMeasure (b : ℝ≥0) :
    IsProbabilityMeasure (poissonDifferenceLaw b) := by
  unfold poissonDifferenceLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

theorem charFun_poissonDifferenceLaw (b : ℝ≥0) (t : ℝ) :
    charFun (poissonDifferenceLaw b) t=
      Complex.exp (↑(2*(b:ℝ)*(Real.cos t-1)) : ℂ) := by
  let μ := Po(ℝ,b)
  let μp := μ.prod μ
  let A (x : ℝ×ℝ) := x.1
  let B (x : ℝ×ℝ) := -x.2
  have hAB : A ⟂ᵢ[μp] B := indepFun_prod measurable_id (by fun_prop)
  have hA : μp.map A=μ := measurePreserving_fst.map_eq
  have hB : μp.map B=μ.map ((-1:ℝ)*·) := by
    have hm : MeasurePreserving (Prod.snd : ℝ×ℝ→ℝ) μp μ := measurePreserving_snd
    change μp.map (fun x : ℝ×ℝ => -x.2)=_
    simp_rw [← neg_one_mul (Prod.snd _)]
    rw [show (fun x : ℝ×ℝ => (-1:ℝ)*x.2)=((-1:ℝ)*·)∘Prod.snd from rfl,
      ← Measure.map_map (by fun_prop) measurable_snd,hm.map_eq]
  unfold poissonDifferenceLaw
  change charFun (μp.map (fun x => A x+B x)) t=_
  rw [hAB.charFun_map_fun_add_eq_mul (by fun_prop) (by fun_prop),Pi.mul_apply,hA,hB,charFun_map_mul]
  simp only [μ,neg_one_mul,charFun_map_cast_poissonMeasure,← Complex.exp_add]
  congr 1
  push_cast
  have hc := Complex.two_cos (t:ℂ)
  rw [← Complex.ofReal_cos] at hc
  rw [← Complex.ofReal_cos]
  calc
    _ = (b:ℂ)*(Complex.exp ((t:ℂ)*Complex.I)+Complex.exp (-(t:ℂ)*Complex.I)-2) := by ring
    _ = _ := by rw [← hc]; ring

/-- On the natural square-root scale, the Poisson difference
characteristic functions converge to those of variance two. -/
theorem poissonDifference_charFun_tendsto (b : ℕ→ℝ≥0)
    (hb : Tendsto (fun n => (b n:ℝ)) atTop atTop) (t : ℝ) :
    Tendsto (fun n => charFun ((poissonDifferenceLaw (b n)).map
      (fun x => (Real.sqrt (b n:ℝ))⁻¹*x)) t) atTop
      (𝓝 (Complex.exp (↑(-t^2):ℂ))) := by
  simp_rw [charFun_map_mul,charFun_poissonDifferenceLaw]
  have hs : Tendsto (fun n => Real.sqrt (b n:ℝ)) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hb
  by_cases ht : t=0
  · subst t
    simp
  let u (n : ℕ) := (Real.sqrt (b n:ℝ))⁻¹*t/2
  have hu : Tendsto u atTop (𝓝 0) := by
    unfold u
    simpa only [zero_mul,zero_div,Function.comp_apply] using
      ((tendsto_inv_atTop_zero.comp hs).mul_const t).div_const 2
  have hun : Tendsto u atTop (𝓝[≠] 0) := by
    rw [nhdsWithin]
    refine tendsto_inf.2 ⟨hu,?_⟩
    rw [tendsto_principal]
    filter_upwards [hb.eventually_gt_atTop (0:ℝ)] with n hn
    change u n≠0
    unfold u
    exact div_ne_zero (mul_ne_zero (inv_ne_zero (Real.sqrt_ne_zero'.mpr hn)) ht) (by norm_num)
  have hr := Real.tendsto_sin_div_nhdsNE_zero.comp hun
  have hlim : Tendsto (fun n => -t^2*(Real.sin (u n)/u n)^2) atTop (𝓝 (-t^2)) := by
    simpa only [one_pow,mul_one,Function.comp_apply] using (hr.pow 2).const_mul (-t^2)
  have hlim' : Tendsto (fun n => 2*(b n:ℝ)*(Real.cos ((Real.sqrt (b n:ℝ))⁻¹*t)-1))
      atTop (𝓝 (-t^2)) := by
    refine hlim.congr' ?_
    filter_upwards [hb.eventually_gt_atTop (0:ℝ)] with n hn
    let s := Real.sqrt (b n:ℝ)
    have hsne : s≠0 := (Real.sqrt_pos.mpr hn).ne'
    have hsq : s^2=(b n:ℝ) := Real.sq_sqrt hn.le
    have harg : (Real.sqrt (b n:ℝ))⁻¹*t=2*u n := by unfold u; ring
    rw [harg,Real.cos_two_mul_eq_one_sub,← hsq]
    change -t^2*(Real.sin (u n)/(s⁻¹*t/2))^2=_
    field_simp
    ring
  exact (Complex.continuous_exp.tendsto _).comp ((Complex.continuous_ofReal.tendsto _).comp hlim')

noncomputable def normalizedPoissonDifference (b : ℝ≥0) : ProbabilityMeasure ℝ :=
  letI := poissonDifferenceLaw_isProbabilityMeasure b
  ⟨(poissonDifferenceLaw b).map (fun x => (Real.sqrt (b:ℝ))⁻¹*x),
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance⟩

/-- The exact normalized difference converges weakly to N(0,2). -/
theorem normalizedPoissonDifference_tendsto (b : ℕ→ℝ≥0)
    (hb : Tendsto (fun n => (b n:ℝ)) atTop atTop) :
    Tendsto (fun n => normalizedPoissonDifference (b n)) atTop
      (𝓝 (⟨gaussianReal 0 2,inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 (fun t => ?_)
  change Tendsto (fun n => charFun ((poissonDifferenceLaw (b n)).map
    (fun x => (Real.sqrt (b n:ℝ))⁻¹*x)) t) atTop (𝓝 (charFun (gaussianReal 0 2) t))
  convert poissonDifference_charFun_tendsto b hb t using 2
  rw [charFun_gaussianReal]
  push_cast
  ring

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyPoissonDifferenceMoment.lean =====
section
namespace PomeranceSarkozy

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

private theorem poissonNatMass_formula (b : ℝ≥0) (n : ℕ) :
    poissonNatMass b n=Real.exp (-(b:ℝ))*(b:ℝ)^n/(n.factorial:ℝ) := by
  exact poissonMeasure_real_singleton b n

theorem poisson_real_mean (b : ℝ≥0) : ∫ x : ℝ,x ∂Po(ℝ,b)=(b:ℝ) := by
  rw [integral_map (by fun_prop) (by fun_prop),integral_poissonMeasure]
  simp_rw [← poissonNatMass_formula,smul_eq_mul,mul_comm (poissonNatMass _ _)]
  exact (poisson_mean_hasSum b).tsum_eq

theorem poisson_real_memLp (b : ℝ≥0) : MemLp (id : ℝ→ℝ) 2 Po(ℝ,b) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop : AEStronglyMeasurable (id : ℝ→ℝ) Po(ℝ,b))]
  change Integrable (fun x : ℝ=>x^2) ((poissonMeasure b).map (Nat.cast : ℕ→ℝ))
  rw [integrable_map_measure (by fun_prop) (by fun_prop),integrable_poissonMeasure_iff]
  have h := (poisson_square_hasSum b).summable
  convert h using 1
  funext n
  rw [Function.comp_apply,Real.norm_of_nonneg (sq_nonneg _),poissonNatMass_formula,mul_comm]

theorem poisson_real_variance (b : ℝ≥0) : Var[(id : ℝ→ℝ);Po(ℝ,b)]=(b:ℝ) := by
  rw [variance_eq_integral (by fun_prop : AEMeasurable (id : ℝ→ℝ) Po(ℝ,b))]
  change ∫ x : ℝ,(x-(∫ y : ℝ,y ∂Po(ℝ,b)))^2 ∂Po(ℝ,b)=_
  rw [poisson_real_mean]
  rw [integral_map (by fun_prop) (by fun_prop),integral_poissonMeasure]
  simp_rw [← poissonNatMass_formula,smul_eq_mul,mul_comm (poissonNatMass _ _)]
  exact (poisson_variance_hasSum b).tsum_eq

/-- The normalized Poisson difference has exact second moment two at
every positive rate. In particular its absolute values are uniformly
integrable along any positive-rate sequence. -/
theorem normalizedPoissonDifference_secondMoment (b : ℝ≥0) (hb : 0< b) :
    ∫ x : ℝ,x^2 ∂(normalizedPoissonDifference b : Measure ℝ)=2 := by
  let μ := Po(ℝ,b)
  let ρ := μ.prod μ
  let A := (Prod.fst : ℝ×ℝ→ℝ)
  let B := (Prod.snd : ℝ×ℝ→ℝ)
  let d (x : ℝ×ℝ) := A x - B x
  have hA : MeasurePreserving A ρ μ := measurePreserving_fst
  have hB : MeasurePreserving B ρ μ := measurePreserving_snd
  have mA : MemLp A 2 ρ := (poisson_real_memLp b).comp_measurePreserving hA
  have mB : MemLp B 2 ρ := (poisson_real_memLp b).comp_measurePreserving hB
  have hd : Measurable d := hA.measurable.sub hB.measurable
  have hMeanA : ∫ x,A x ∂ρ=(b:ℝ) := by
    have h := integral_map hA.measurable.aemeasurable
      (by fun_prop : AEStronglyMeasurable (id : ℝ→ℝ) (ρ.map A))
    rw [hA.map_eq] at h
    exact h.symm.trans (poisson_real_mean b)
  have hMeanB : ∫ x,B x ∂ρ=(b:ℝ) := by
    have h := integral_map hB.measurable.aemeasurable
      (by fun_prop : AEStronglyMeasurable (id : ℝ→ℝ) (ρ.map B))
    rw [hB.map_eq] at h
    exact h.symm.trans (poisson_real_mean b)
  have hMean : ∫ x,d x ∂ρ=0 := by
    unfold d
    rw [integral_sub (mA.integrable (by simp)) (mB.integrable (by simp)),hMeanA,hMeanB,sub_self]
  have hAB : A ⟂ᵢ[ρ] B := indepFun_prod (X:=id) (Y:=id) measurable_id measurable_id
  have hvA : Var[A;ρ]=(b:ℝ) := by
    rw [← variance_id_map hA.measurable.aemeasurable,hA.map_eq,poisson_real_variance]
  have hvB : Var[B;ρ]=(b:ℝ) := by
    rw [← variance_id_map hB.measurable.aemeasurable,hB.map_eq,poisson_real_variance]
  have hv : Var[d;ρ]=2*(b:ℝ) := by
    unfold d
    rw [variance_fun_sub mA mB,hAB.covariance_eq_zero mA mB,hvA,hvB]
    ring
  have hsq : ∫ x,(d x)^2 ∂ρ=2*(b:ℝ) := by
    rw [variance_eq_integral hd.aemeasurable,hMean] at hv
    simpa only [sub_zero] using hv
  have hb' : (0:ℝ)<(b:ℝ) := by exact_mod_cast hb
  have hs : 0< Real.sqrt (b:ℝ) := Real.sqrt_pos.mpr hb'
  change ∫ x : ℝ,x^2 ∂((ρ.map d).map (fun x : ℝ=>(Real.sqrt (b:ℝ))⁻¹*x))=2
  rw [integral_map (by fun_prop) (by fun_prop),integral_map hd.aemeasurable (by fun_prop)]
  simp_rw [mul_pow]
  rw [integral_const_mul,hsq,inv_pow,Real.sq_sqrt hb'.le]
  field_simp

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyWeakAbsoluteMoment.lean =====
section
namespace PomeranceSarkozy

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

private noncomputable def clippedAbs (M : ℝ) (hM : 0≤ M) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min |x| M,continuous_abs.min continuous_const⟩ (2*M) (by
      intro x y
      rw [Real.dist_eq]
      have hx₀ : 0≤ min |x| M := le_min (abs_nonneg _) hM
      have hy₀ : 0≤ min |y| M := le_min (abs_nonneg _) hM
      have hx₁ : min |x| M≤ M := min_le_right _ _
      have hy₁ : min |y| M≤ M := min_le_right _ _
      change |min |x| M-min |y| M|≤2*M
      exact abs_le.mpr ⟨by linarith,by linarith⟩)

private theorem clippedAbs_error (μ : ProbabilityMeasure ℝ) (M : ℝ) (hM : 0< M)
    (h₂ : Integrable (fun x : ℝ=>x^2) (μ:Measure ℝ)) :
    |(∫ x : ℝ,|x| ∂(μ:Measure ℝ))-(∫ x,clippedAbs M hM.le x ∂(μ:Measure ℝ))|≤
      (∫ x : ℝ,x^2 ∂(μ:Measure ℝ))/M := by
  let f := clippedAbs M hM.le
  have hf : Integrable f (μ:Measure ℝ) := f.integrable (μ:Measure ℝ)
  have h₁ : Integrable (fun x : ℝ=>|x|) (μ:Measure ℝ) := by
    apply (h₂.add (integrable_const (1:ℝ))).mono' (by fun_prop)
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    change |x|≤ x^2+1
    have hx := sq_nonneg (|x| - 1/2)
    rw [sub_sq,sq_abs] at hx
    linarith
  have hdiff : 0≤(∫ x : ℝ,|x| ∂(μ:Measure ℝ))-(∫ x,f x ∂(μ:Measure ℝ)) := by
    apply sub_nonneg.mpr (integral_mono hf h₁ ?_)
    intro x
    exact min_le_left _ _
  change |(∫ x : ℝ,|x| ∂(μ:Measure ℝ))-(∫ x,f x ∂(μ:Measure ℝ))|≤_
  rw [abs_of_nonneg hdiff,← integral_sub h₁ hf,← integral_div]
  apply integral_mono (h₁.sub hf) (h₂.div_const M)
  intro x
  change |x|-min |x| M≤ x^2/M
  by_cases h : |x|≤ M
  · rw [min_eq_left h,sub_self]
    positivity
  · rw [min_eq_right (le_of_not_ge h)]
    have hh := mul_le_mul_of_nonneg_left (le_of_not_ge h) (abs_nonneg x)
    rw [← sq_abs x]
    apply (le_div_iff₀ hM).mpr
    nlinarith [sq_nonneg M]

/-- Bounded second moments upgrade weak convergence to convergence of
absolute first moments, by clipping and an explicit reciprocal tail bound. -/
theorem weak_absolute_moment_tendsto {μ : ℕ→ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (h : Tendsto μ atTop (𝓝 ν)) (C : ℝ) (hC : 0≤ C)
    (hν : Integrable (fun x : ℝ=>x^2) (ν:Measure ℝ))
    (hνC : (∫ x : ℝ,x^2 ∂(ν:Measure ℝ))≤ C)
    (hμ : ∀ᶠ n : ℕ in atTop,
      Integrable (fun x : ℝ=>x^2) (μ n:Measure ℝ) ∧
      (∫ x : ℝ,x^2 ∂(μ n:Measure ℝ))≤ C) :
    Tendsto (fun n => ∫ x : ℝ,|x| ∂(μ n:Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ,|x| ∂(ν:Measure ℝ))) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let M := 1+8*(C+1)/ε
  have hM : 0< M := by dsimp [M]; positivity
  have ht : C/M<ε/4 := by
    apply (div_lt_iff₀ hM).mpr
    have hMe : (ε/4)*M=ε/4+2*(C+1) := by unfold M; field_simp; ring
    rw [hMe]
    linarith
  let f := clippedAbs M hM.le
  have hf := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) f
  filter_upwards [hμ,(Metric.tendsto_nhds.1 hf) (ε/4) (by positivity)] with n hn hn'
  rw [Real.dist_eq] at hn' ⊢
  have h₁ := (clippedAbs_error (μ n) M hM hn.1).trans
    (div_le_div_of_nonneg_right hn.2 hM.le)
  have h₃ := (clippedAbs_error ν M hM hν).trans
    (div_le_div_of_nonneg_right hνC hM.le)
  have ha := abs_sub_le (∫ x : ℝ,|x| ∂(μ n:Measure ℝ)) (∫ x,f x ∂(μ n:Measure ℝ))
    (∫ x : ℝ,|x| ∂(ν:Measure ℝ))
  have hb := abs_sub_le (∫ x,f x ∂(μ n:Measure ℝ)) (∫ x,f x ∂(ν:Measure ℝ))
    (∫ x : ℝ,|x| ∂(ν:Measure ℝ))
  rw [abs_sub_comm (∫ x,f x ∂(ν:Measure ℝ)) (∫ x : ℝ,|x| ∂(ν:Measure ℝ))] at hb
  change |(∫ x : ℝ,|x| ∂(μ n:Measure ℝ))-(∫ x,f x ∂(μ n:Measure ℝ))|≤ C/M at h₁
  change |(∫ x : ℝ,|x| ∂(ν:Measure ℝ))-(∫ x,f x ∂(ν:Measure ℝ))|≤ C/M at h₃
  linarith

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyGaussianAbsolute.lean =====
section
namespace PomeranceSarkozy

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ProbabilityTheory

private theorem gaussian_weighted_half_integral :
    ∫ x : ℝ in Ioi 0,x*Real.exp (-(1/4:ℝ)*x^2)=2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hc := integral_mul_cexp_neg_mul_sq (b:= (1/4:ℂ)) (by norm_num)
  push_cast
  convert hc using 1; norm_num

private theorem gaussian_weighted_abs_integral :
    ∫ x : ℝ,|x| * Real.exp (-(1/4:ℝ)*x^2)=4 := by
  let f (x : ℝ) := |x| * Real.exp (-(1/4:ℝ)*x^2)
  change ∫ x : ℝ,f x=4
  have hf : Integrable f := by
    unfold f
    have h := (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)).norm
    simpa only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)] using h
  have hpos : ∫ x : ℝ in Ioi 0,f x=2 := by
    rw [← gaussian_weighted_half_integral]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    unfold f
    rw [abs_of_pos hx]
  have hneg : ∫ x : ℝ in Iic 0,f x=2 := calc
    _ = ∫ x : ℝ in Ioi 0,f (-x) := by simpa only [neg_zero] using (integral_comp_neg_Ioi 0 f).symm
    _ = ∫ x : ℝ in Ioi 0,f x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      simp only [f,abs_neg,neg_sq]
    _ = _ := hpos
  rw [← integral_add_compl (s:=Ioi 0) measurableSet_Ioi hf,compl_Ioi,hpos,hneg]
  norm_num

theorem centered_gaussian_two_absolute_moment :
    ∫ x : ℝ,|x| ∂gaussianReal 0 2=2/Real.sqrt Real.pi := by
  have hπ := Real.pi_pos
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (2:ℝ≥0)≠0)]
  have he (x : ℝ) : gaussianPDFReal 0 2 x • |x| =
      (Real.sqrt (4*Real.pi))⁻¹*(|x| * Real.exp (-(1/4:ℝ)*x^2)) := by
    unfold gaussianPDFReal
    rw [smul_eq_mul]
    push_cast
    have h₁ : 2*Real.pi*2=4*Real.pi := by ring
    have h₂ : -(x-0)^2/(2*2)= -(1/4:ℝ)*x^2 := by ring
    rw [h₁,h₂]
    ring
  simp_rw [he]
  rw [integral_const_mul,gaussian_weighted_abs_integral,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
  have hs : Real.sqrt (4:ℝ)=2 := by rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [hs]
  field_simp; ring

/-- The absolute first moment converges to the exact Gaussian
constant, justified by the uniform second moment rather than weak
convergence alone. -/
theorem normalizedPoissonDifference_abs_moment_tendsto (b : ℕ→ℝ≥0)
    (hb : Tendsto (fun n => (b n:ℝ)) atTop atTop) :
    Tendsto (fun n => ∫ x : ℝ,|x| ∂(normalizedPoissonDifference (b n):Measure ℝ))
      atTop (𝓝 (2/Real.sqrt Real.pi)) := by
  rw [← centered_gaussian_two_absolute_moment]
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 2,inferInstance⟩
  have hv : Integrable (fun x : ℝ=>x^2) (ν:Measure ℝ) := by
    have h := memLp_id_gaussianReal (μ:=0) (v:=2) 2
    exact (memLp_two_iff_integrable_sq (by fun_prop)).mp h
  have hv₂ : ∫ x : ℝ,x^2 ∂(ν:Measure ℝ)=2 := by
    have h := variance_fun_id_gaussianReal (μ:=0) (v:=2)
    rw [variance_eq_integral (by fun_prop),integral_id_gaussianReal] at h
    change ∫ x : ℝ,x^2 ∂gaussianReal 0 2=2
    simpa only [sub_zero,NNReal.coe_ofNat] using h
  refine weak_absolute_moment_tendsto (normalizedPoissonDifference_tendsto b hb) 2 (by norm_num) hv hv₂.le ?_
  filter_upwards [hb.eventually_gt_atTop (0:ℝ)] with n hn
  have h := normalizedPoissonDifference_secondMoment (b n) (by exact_mod_cast hn)
  refine ⟨?_,h.le⟩
  by_contra! hni
  rw [integral_undef hni] at h
  norm_num at h

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyTailCross.lean =====
section
namespace PomeranceSarkozy

open scoped ENNReal BigOperators

noncomputable def survivalAtoms (p : ℕ→ℝ≥0∞) (h : ℕ) : ℝ≥0∞ :=
  ∑' k,if h< k then p k else 0

noncomputable def lowerAtoms (p : ℕ→ℝ≥0∞) (h : ℕ) : ℝ≥0∞ :=
  ∑' k,if k≤ h then p k else 0

theorem lower_add_survival (p : ℕ→ℝ≥0∞) (h : ℕ) :
    lowerAtoms p h+survivalAtoms p h=∑' k,p k := by
  unfold lowerAtoms survivalAtoms
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro k
  by_cases he : k≤ h
  · simp [he,not_lt.mpr he]
  · simp [he,lt_of_not_ge he]

/-- A tail-product sum equals the expected positive difference for
independent draws: the inner threshold interval has length k-l.
This works before any normal approximation or passage to an integral. -/
theorem tail_cross_tsum (p q : ℕ→ℝ≥0∞) :
    (∑' h,survivalAtoms p h*lowerAtoms q h) =
      ∑' k,∑' l,((k-l:ℕ):ℝ≥0∞)*(p k*q l) := by
  let f (h k l : ℕ) := if l≤ h ∧ h< k then p k*q l else 0
  have hterm (h : ℕ) : survivalAtoms p h*lowerAtoms q h=∑' k,∑' l,f h k l := by
    unfold survivalAtoms lowerAtoms
    rw [← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro k
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro l
    by_cases hk : h< k <;> by_cases hl : l≤ h <;> simp [f,hk,hl]
  have hinner (k l : ℕ) :
      (∑' h,f h k l)=((k-l:ℕ):ℝ≥0∞)*(p k*q l) := by
    rw [tsum_eq_sum (s:=Finset.Ico l k)]
    · have he (h : ℕ) (hh : h∈Finset.Ico l k) : f h k l=p k*q l :=
        if_pos (Finset.mem_Ico.mp hh)
      rw [Finset.sum_congr rfl he,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]
    · intro h hh
      exact if_neg (fun hh' => hh (Finset.mem_Ico.mpr hh'))
  calc
    _ = ∑' h,∑' k,∑' l,f h k l := by simp_rw [hterm]
    _ = ∑' k,∑' h,∑' l,f h k l := ENNReal.tsum_comm
    _ = ∑' k,∑' l,∑' h,f h k l := by
      apply tsum_congr
      intro k
      exact ENNReal.tsum_comm
    _ = _ := by simp_rw [hinner]

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyModelThresholdMoment.lean =====
section
namespace PomeranceSarkozy

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

/-- Summing the variance of all threshold indicators counts half the distance
between two independent draws. Here both sides are unnormalized masses. -/
private theorem twice_tail_cross (p : ℕ → ℝ≥0∞) :
    (∑' h, survivalAtoms p h * lowerAtoms p h) +
      (∑' h, survivalAtoms p h * lowerAtoms p h) =
    ∑' k : ℕ, ∑' l : ℕ, ENNReal.ofReal |(k : ℝ) - l| * (p k * p l) := by
  let f (k l : ℕ) := ((k - l : ℕ) : ℝ≥0∞) * (p k * p l)
  rw [tail_cross_tsum]
  change (∑' k, ∑' l, f k l) + (∑' k, ∑' l, f k l) = _
  conv_lhs => rhs; rw [ENNReal.tsum_comm]
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro k
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro l
  dsimp only [f]
  rw [mul_comm (p l) (p k), ← add_mul]
  congr 1
  rcases le_total l k with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, add_zero,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)), ← Nat.cast_sub h,
      ENNReal.ofReal_natCast]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_add,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),
      ← Nat.cast_sub h, ENNReal.ofReal_natCast]

private theorem poisson_difference_abs_lintegral (b : ℝ≥0) :
    (∫⁻ x : ℝ, ENNReal.ofReal |x| ∂poissonDifferenceLaw b) =
    ∑' k : ℕ, ∑' l : ℕ, ENNReal.ofReal |(k : ℝ) - l| *
      (ENNReal.ofReal (poissonNatMass b k) * ENNReal.ofReal (poissonNatMass b l)) := by
  let μ := poissonMeasure b
  change (∫⁻ x : ℝ, ENNReal.ofReal |x|
    ∂(((μ.map (Nat.cast : ℕ → ℝ)).prod (μ.map (Nat.cast : ℕ → ℝ))).map
      (fun z : ℝ × ℝ => z.1 - z.2))) = _
  rw [lintegral_map (by fun_prop) (by fun_prop),
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    lintegral_map (by fun_prop) (by fun_prop), lintegral_countable', ENNReal.tsum_prod']
  apply tsum_congr
  intro k
  apply tsum_congr
  intro l
  change ENNReal.ofReal |(k : ℝ) - l| * (μ.prod μ) {(k, l)} = _
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  change _ = _ * (ENNReal.ofReal (μ.real {k}) * ENNReal.ofReal (μ.real {l}))
  rw [ofReal_measureReal (measure_ne_top _ _), ofReal_measureReal (measure_ne_top _ _)]

/-- The normalized Poisson difference has absolute first moment exactly twice
the normalized total variance of its one-dimensional threshold indicators. -/
theorem poisson_threshold_variance_moment (b : ℝ≥0) :
    (∑' h, (poissonSurvival b h).toReal * (1 - (poissonSurvival b h).toReal)) /
      Real.sqrt (b : ℝ) =
      (∫ x : ℝ, |x| ∂(normalizedPoissonDifference b : Measure ℝ)) / 2 := by
  let p (k : ℕ) := ENNReal.ofReal (poissonNatMass b k)
  have hmass : ∑' k, p k = 1 := poissonNatMass_atomicMass b
  have hsplit (h : ℕ) : lowerAtoms p h + survivalAtoms p h = 1 :=
    (lower_add_survival p h).trans hmass
  have hu (h : ℕ) : survivalAtoms p h ≤ 1 := (le_add_self).trans_eq (hsplit h)
  have hl (h : ℕ) : lowerAtoms p h ≤ 1 := (le_self_add).trans_eq (hsplit h)
  have hu' (h : ℕ) : survivalAtoms p h ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hu h)
  have hl' (h : ℕ) : lowerAtoms p h ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hl h)
  let S := ∑' h, survivalAtoms p h * lowerAtoms p h
  have hS : S ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := ENNReal.ofReal (b : ℝ)) ENNReal.ofReal_ne_top
    rw [← poissonSurvival_tsum]
    exact ENNReal.tsum_le_tsum (fun h => mul_le_of_le_one_right zero_le (hl h))
  have hreal : S.toReal =
      ∑' h, (poissonSurvival b h).toReal * (1 - (poissonSurvival b h).toReal) := by
    rw [show S = ∑' h, survivalAtoms p h * lowerAtoms p h from rfl,
      ENNReal.tsum_toReal_eq (fun h => ENNReal.mul_ne_top (hu' h) (hl' h))]
    apply tsum_congr
    intro h
    have hs := congrArg ENNReal.toReal (hsplit h)
    rw [ENNReal.toReal_add (hl' h) (hu' h), ENNReal.toReal_one] at hs
    rw [ENNReal.toReal_mul]
    change _ = (survivalAtoms p h).toReal * (1 - (survivalAtoms p h).toReal)
    congr 1
    linarith
  have habs : (∫ x : ℝ, |x| ∂poissonDifferenceLaw b) = S.toReal + S.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ abs_nonneg) (by fun_prop),
      poisson_difference_abs_lintegral]
    change (∑' k : ℕ, ∑' l : ℕ, ENNReal.ofReal |(k : ℝ) - l| * (p k * p l)).toReal = _
    rw [← twice_tail_cross, ENNReal.toReal_add hS hS]
  change _ = (∫ x : ℝ, |x| ∂(poissonDifferenceLaw b).map
    (fun x : ℝ => (Real.sqrt (b : ℝ))⁻¹ * x)) / 2
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp_rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  rw [integral_const_mul, habs, ← hreal]
  ring

theorem poisson_threshold_variance_tsum_tendsto (b : ℕ → ℝ≥0)
    (hb : Tendsto (fun n => (b n : ℝ)) atTop atTop) :
    Tendsto (fun n => (∑' h, (poissonSurvival (b n) h).toReal *
      (1 - (poissonSurvival (b n) h).toReal)) / Real.sqrt (b n : ℝ))
      atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
  simp_rw [poisson_threshold_variance_moment]
  convert (normalizedPoissonDifference_abs_moment_tendsto b hb).div_const 2 using 1
  congr 1
  ring

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyModelThresholdTails.lean =====
section
namespace PomeranceSarkozy

open scoped NNReal ENNReal BigOperators

/-- Survival probabilities are bounded by the mass of the full Poisson law. -/
theorem poissonSurvival_le_one (b : ℝ≥0) (h : ℕ) : poissonSurvival b h ≤ 1 := by
  calc
    poissonSurvival b h ≤ ∑' k, ENNReal.ofReal (poissonNatMass b k) := by
      apply ENNReal.tsum_le_tsum
      intro k
      by_cases hk : h < k <;> simp [hk]
    _ = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (poissonNatMass_nonneg b)
        (poissonNatMass_hasSum b).summable, (poissonNatMass_hasSum b).tsum_eq, ENNReal.ofReal_one]

private theorem poissonSurvival_ne_top (b : ℝ≥0) (h : ℕ) : poissonSurvival b h ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (poissonSurvival_le_one b h)

theorem poissonSurvival_toReal_le_one (b : ℝ≥0) (h : ℕ) :
    (poissonSurvival b h).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (poissonSurvival_le_one b h)

theorem poissonSurvival_toReal_summable (b : ℝ≥0) :
    Summable fun h => (poissonSurvival b h).toReal := by
  apply ENNReal.summable_toReal
  rw [poissonSurvival_tsum]
  exact ENNReal.ofReal_ne_top

theorem poissonSurvival_toReal_tsum (b : ℝ≥0) :
    (∑' h, (poissonSurvival b h).toReal) = (b : ℝ) := by
  rw [← ENNReal.tsum_toReal_eq (poissonSurvival_ne_top b), poissonSurvival_tsum,
    ENNReal.toReal_ofReal b.coe_nonneg]

/-- Above twice the mean, the expected excess is bounded by the variance divided by the mean. -/
theorem poissonSurvival_tail_tsum_le_one (b : ℝ≥0) (H : ℕ) (hb : 0 < b)
    (hH : 2 * (b : ℝ) ≤ (H : ℝ)) : (∑' j : ℕ, poissonSurvival b (H + 1 + j)) ≤ 1 := by
  have hbReal : 0 < (b : ℝ) := hb
  unfold poissonSurvival
  rw [ENNReal.tsum_comm]
  have hcount (k : ℕ) :
      (∑' j : ℕ, if H + 1 + j < k then ENNReal.ofReal (poissonNatMass b k) else 0) =
        ENNReal.ofReal ((↑(k - (H + 1)) : ℝ) * poissonNatMass b k) := by
    have hlt (j : ℕ) : H + 1 + j < k ↔ j < k - (H + 1) := by omega
    simp_rw [hlt]
    rw [tsum_eq_sum (s := Finset.range (k - (H + 1)))]
    · simp only [← Finset.mem_range, Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    · intro j hj
      exact if_neg fun hj' => hj (Finset.mem_range.mpr hj')
  simp_rw [hcount]
  calc
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) - b)^2 * poissonNatMass b k * (b : ℝ)⁻¹) := by
      apply ENNReal.tsum_le_tsum
      intro k
      apply ENNReal.ofReal_le_ofReal
      have hexcess : (↑(k - (H + 1)) : ℝ) ≤ ((k : ℝ) - b)^2 / (b : ℝ) := by
        by_cases hk : k ≤ H + 1
        · simp [Nat.sub_eq_zero_of_le hk, div_nonneg (sq_nonneg _) hbReal.le]
        · have hkReal : ((H + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hk))
          have hgap : (b : ℝ) ≤ (k : ℝ) - b := by push_cast at hkReal; linarith
          have hcutoff : (b : ℝ) ≤ ((H + 1 : ℕ) : ℝ) := by push_cast; linarith
          rw [Nat.cast_sub (by omega), le_div_iff₀ hbReal]
          calc
            _ ≤ ((k : ℝ) - b) * (b : ℝ) := by gcongr
            _ ≤ ((k : ℝ) - b)^2 := by rw [sq]; gcongr; linarith
      rw [← mul_right_comm, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hexcess (poissonNatMass_nonneg b k)
    _ = 1 := by
      have hmoment := (poisson_variance_hasSum b).mul_right ((b : ℝ)⁻¹)
      have hnonneg (k : ℕ) : 0 ≤ ((k : ℝ) - b)^2 * poissonNatMass b k * (b : ℝ)⁻¹ :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (poissonNatMass_nonneg b k)) (inv_nonneg.mpr hbReal.le)
      rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hmoment.summable,
        hmoment.tsum_eq, mul_inv_cancel₀ hbReal.ne', ENNReal.ofReal_one]

private theorem tsum_eq_zero_add_sum_Icc_add_tail {f : ℕ → ℝ} (hf : Summable f) (H : ℕ) :
    (∑' h, f h) = f 0 + (∑ h ∈ Finset.Icc 1 H, f h) + ∑' j, f (H + 1 + j) := by
  rw [← hf.sum_add_tsum_nat_add (H + 1), Nat.range_succ_eq_Icc_zero]
  have hinsert : insert 0 (Finset.Icc 1 H) = Finset.Icc 0 H := by
    ext h
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [← hinsert, Finset.sum_insert (by simp)]
  simp only [Nat.add_comm (H + 1)]

private theorem poissonSurvival_tail_toReal_tsum_le_one (b : ℝ≥0) (H : ℕ) (hb : 0 < b)
    (hH : 2 * (b : ℝ) ≤ (H : ℝ)) :
    (∑' j : ℕ, (poissonSurvival b (H + 1 + j)).toReal) ≤ 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun j => poissonSurvival_ne_top b (H + 1 + j))]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (poissonSurvival_tail_tsum_le_one b H hb hH)

/-- Omitting threshold zero and truncating above twice the mean changes the shifted
survival mean by at most one. -/
theorem poissonSurvival_truncated_mean_bound (b : ℝ≥0) (H : ℕ) (hb : 0 < b)
    (hH : 2 * (b : ℝ) ≤ (H : ℝ)) :
    |1 + (∑ h ∈ Finset.Icc 1 H, (poissonSurvival b h).toReal) - (b : ℝ)| ≤ 1 := by
  have hsplit := tsum_eq_zero_add_sum_Icc_add_tail (poissonSurvival_toReal_summable b) H
  rw [poissonSurvival_toReal_tsum] at hsplit
  have htail := poissonSurvival_tail_toReal_tsum_le_one b H hb hH
  have htail_nonneg : 0 ≤ ∑' j : ℕ, (poissonSurvival b (H + 1 + j)).toReal :=
    tsum_nonneg fun _ => ENNReal.toReal_nonneg
  have hzero := poissonSurvival_toReal_le_one b 0
  have hzero_nonneg : 0 ≤ (poissonSurvival b 0).toReal := ENNReal.toReal_nonneg
  rw [abs_le]
  constructor <;> linarith

private theorem poissonSurvival_variance_nonneg (b : ℝ≥0) (h : ℕ) :
    0 ≤ (poissonSurvival b h).toReal * (1 - (poissonSurvival b h).toReal) :=
  mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (poissonSurvival_toReal_le_one b h))

private theorem poissonSurvival_variance_le (b : ℝ≥0) (h : ℕ) :
    (poissonSurvival b h).toReal * (1 - (poissonSurvival b h).toReal) ≤
      (poissonSurvival b h).toReal := by
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (sub_le_self 1 ENNReal.toReal_nonneg) (ENNReal.toReal_nonneg (a := poissonSurvival b h))

theorem poissonSurvival_variance_summable (b : ℝ≥0) :
    Summable fun h => (poissonSurvival b h).toReal * (1 - (poissonSurvival b h).toReal) :=
  Summable.of_nonneg_of_le (poissonSurvival_variance_nonneg b) (poissonSurvival_variance_le b)
    (poissonSurvival_toReal_summable b)

/-- The finite Bernoulli variance sum differs from the full sum by at most two. -/
theorem poissonSurvival_truncated_variance_bound (b : ℝ≥0) (H : ℕ) (hb : 0 < b)
    (hH : 2 * (b : ℝ) ≤ (H : ℝ)) :
    |(∑' h, (poissonSurvival b h).toReal * (1 - (poissonSurvival b h).toReal)) -
      (∑ h ∈ Finset.Icc 1 H, (poissonSurvival b h).toReal * (1 - (poissonSurvival b h).toReal))| ≤ 2 := by
  let f (h : ℕ) := (poissonSurvival b h).toReal * (1 - (poissonSurvival b h).toReal)
  change |(∑' h, f h) - ∑ h ∈ Finset.Icc 1 H, f h| ≤ 2
  have hf : Summable f := poissonSurvival_variance_summable b
  have hfTail : Summable fun j => f (H + 1 + j) := by
    simpa only [Nat.add_comm (H + 1)] using (summable_nat_add_iff (H + 1) (f := f)).mpr hf
  have hsTail : Summable fun j => (poissonSurvival b (H + 1 + j)).toReal := by
    simpa only [Nat.add_comm (H + 1)] using
      (summable_nat_add_iff (H + 1)).mpr (poissonSurvival_toReal_summable b)
  have htail : (∑' j, f (H + 1 + j)) ≤ 1 :=
    (hfTail.tsum_le_tsum (fun j => poissonSurvival_variance_le b (H + 1 + j)) hsTail).trans
      (poissonSurvival_tail_toReal_tsum_le_one b H hb hH)
  have htail_nonneg : 0 ≤ ∑' j, f (H + 1 + j) :=
    tsum_nonneg fun j => poissonSurvival_variance_nonneg b (H + 1 + j)
  have hzero : f 0 ≤ 1 := (poissonSurvival_variance_le b 0).trans (poissonSurvival_toReal_le_one b 0)
  have hzero_nonneg : 0 ≤ f 0 := poissonSurvival_variance_nonneg b 0
  rw [tsum_eq_zero_add_sum_Icc_add_tail hf H, abs_le]
  constructor <;> linarith

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyModelThresholdVariance.lean =====
section
namespace PomeranceSarkozy

open Filter
open scoped NNReal Topology

/-- Leading variance of the indicators with offsets from 1 through H. -/
theorem model_threshold_variance_tendsto (b : ℕ → ℝ≥0) (H : ℕ → ℕ)
    (hb : Tendsto (fun n => (b n : ℝ)) atTop atTop)
    (hH : ∀ᶠ n in atTop, 2 * (b n : ℝ) ≤ H n) :
    Tendsto (fun n => (∑ h ∈ Finset.Icc 1 (H n),
      (poissonSurvival (b n) h).toReal * (1 - (poissonSurvival (b n) h).toReal)) /
      Real.sqrt (b n : ℝ)) atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
  let v (n h : ℕ) := (poissonSurvival (b n) h).toReal *
    (1 - (poissonSurvival (b n) h).toReal)
  let tail (n : ℕ) := (∑' h, v n h) - ∑ h ∈ Finset.Icc 1 (H n), v n h
  have hs : Tendsto (fun n => Real.sqrt (b n : ℝ)) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hb
  have ht : Tendsto (fun n => tail n / Real.sqrt (b n : ℝ)) atTop (𝓝 0) := by
    have hbound : Tendsto (fun n => (2 : ℝ) / Real.sqrt (b n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hs
    apply squeeze_zero_norm' _ hbound
    filter_upwards [hb.eventually_gt_atTop 0, hH] with n hn hh
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right
      (poissonSurvival_truncated_variance_bound (b n) (H n) (by exact_mod_cast hn) hh)
      (Real.sqrt_nonneg _)
  have h := (poisson_threshold_variance_tsum_tendsto b hb).sub ht
  rw [sub_zero] at h
  refine h.congr (fun n => ?_)
  dsimp only [tail, v, Pi.sub_apply]
  ring

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyGrowingModelGaussian.lean =====
section
namespace PomeranceSarkozy

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

private theorem psRate_sub_psL_div_rpow_tendsto {p : ℝ} (hp : 0 < p) :
    Tendsto (fun X => ((psRate X : ℝ) - psL X) / psL X ^ p) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := psRate_approx
  have hlog : Tendsto (fun X => Real.log (psL X) / psL X ^ p) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp psL_tendsto
  have hbound := hlog.const_mul C
  rw [mul_zero] at hbound
  apply squeeze_zero_norm' _ hbound
  filter_upwards [hC, psL_tendsto.eventually_ge_atTop 1] with X hX hL
  have hpX := Real.rpow_nonneg (zero_le_one.trans hL) p
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hpX, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hX hpX

private theorem psRate_div_psL_tendsto :
    Tendsto (fun X => (psRate X : ℝ) / psL X) atTop (𝓝 1) := by
  have hdiff : Tendsto (fun X => ((psRate X : ℝ) - psL X) / psL X) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using psRate_sub_psL_div_rpow_tendsto (show (0 : ℝ) < 1 by norm_num)
  have h := hdiff.add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [psL_tendsto.eventually_gt_atTop 0] with X hL
  rw [sub_div, div_self hL.ne', sub_add_cancel]

private theorem psRate_tendsto : Tendsto (fun X => (psRate X : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ (psL_tendsto.const_mul_atTop (show (0 : ℝ) < 1/2 by norm_num))
  filter_upwards [psRate_div_psL_tendsto.eventually (Ioi_mem_nhds (show (1 : ℝ)/2 < 1 by norm_num)),
    psL_tendsto.eventually_gt_atTop 0] with X hratio hL
  exact (le_div_iff₀ hL).mp (le_of_lt hratio)

private theorem psH_ge_two_psRate : ∀ᶠ X in atTop, 2 * (psRate X : ℝ) ≤ (psH X : ℝ) := by
  filter_upwards [psRate_le, psL_tendsto.eventually_ge_atTop 1] with X hrate hL
  have hfloor := Nat.lt_floor_add_one (10 * psL X)
  change 10 * psL X < (psH X : ℝ) + 1 at hfloor
  linarith

private theorem psGaussian_scale_tendsto :
    Tendsto (fun X => psL X ^ (1/4 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (show (0 : ℝ) < 1/4 by norm_num)).comp psL_tendsto

private theorem growing_model_threshold_centering :
    Tendsto (fun X => (poissonThresholdMean (psOffsets X) (psRate X) - (psL X - 1)) /
      psL X ^ (1/4 : ℝ)) atTop (𝓝 0) := by
  have htail : Tendsto (fun X => (1 + poissonThresholdMean (psOffsets X) (psRate X) -
      (psRate X : ℝ)) / psL X ^ (1/4 : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop psGaussian_scale_tendsto)
    filter_upwards [psRate_tendsto.eventually_gt_atTop 0, psH_ge_two_psRate,
      psL_tendsto.eventually_ge_atTop 0] with X hb hH hL
    have hscale := Real.rpow_nonneg hL (1/4 : ℝ)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hscale]
    exact div_le_div_of_nonneg_right
      (poissonSurvival_truncated_mean_bound (psRate X) (psH X) (by exact_mod_cast hb) hH) hscale
  have h := htail.add (psRate_sub_psL_div_rpow_tendsto (show (0 : ℝ) < 1/4 by norm_num))
  rw [add_zero] at h
  refine h.congr (fun X => ?_)
  rw [← add_div]
  congr 1
  ring

private theorem growing_model_threshold_variance :
    Tendsto (fun X => poissonThresholdVariance (psOffsets X) (psRate X) /
      (psL X ^ (1/4 : ℝ))^2) atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
  have hvar : Tendsto (fun X => poissonThresholdVariance (psOffsets X) (psRate X) /
      Real.sqrt (psRate X : ℝ)) atTop (𝓝 (1 / Real.sqrt Real.pi)) :=
    model_threshold_variance_tendsto psRate psH psRate_tendsto psH_ge_two_psRate
  have hsqrt (X : ℕ) := Real.sqrt_div (psRate X).coe_nonneg (psL X)
  have hsqrtRatio : Tendsto (fun X => Real.sqrt (psRate X : ℝ) / Real.sqrt (psL X)) atTop (𝓝 1) := by
    simpa only [hsqrt, Real.sqrt_one] using psRate_div_psL_tendsto.sqrt
  have h := hvar.mul hsqrtRatio
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [psRate_tendsto.eventually_gt_atTop 0, psL_tendsto.eventually_gt_atTop 0] with X hb hL
  have hscale : (psL X ^ (1/4 : ℝ))^2 = Real.sqrt (psL X) := by
    rw [← Real.rpow_mul_natCast hL.le (1/4 : ℝ) 2, Real.sqrt_eq_rpow]
    congr 1
    norm_num
  rw [hscale]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hb), ne_of_gt (Real.sqrt_pos.mpr hL)]

/-- The growing-window independent Poisson model, with the count centered at
`log log X - 1` and divided by `(log log X)^(1/4)`, converges weakly to the
centered Gaussian with variance `1 / sqrt π`. -/
theorem growing_model_threshold_gaussian :
    Tendsto (fun X => poissonThresholdScaledLaw (psOffsets X) (psRate X) (psL X - 1)
      (psL X ^ (1/4 : ℝ))) atTop
      (𝓝 (⟨gaussianReal 0 (Real.toNNReal (1 / Real.sqrt Real.pi)), inferInstance⟩ :
        ProbabilityMeasure ℝ)) := by
  refine poisson_threshold_scaledLaw_tendsto psOffsets psRate (fun X => psL X - 1)
    (fun X => psL X ^ (1/4 : ℝ)) psGaussian_scale_tendsto _ growing_model_threshold_centering ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  exact growing_model_threshold_variance

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozySourceSample.lean =====
section
namespace PomeranceSarkozy

open Filter MeasureTheory
open scoped ENNReal Topology Classical

/-- The uniform probability on an inhabited finite set of natural numbers. -/
noncomputable def sourceFinsetSample (S : Finset ℕ) (hS : S.Nonempty) : ProbabilityMeasure ℕ :=
  ⟨Measure.uniformOfFinset S, ⟨by
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self (by exact_mod_cast hS.card_pos.ne') (ENNReal.natCast_ne_top _)⟩⟩

theorem sourceFinsetSample_real (S : Finset ℕ) (hS : S.Nonempty) (A : Set ℕ) :
    (sourceFinsetSample S hS : Measure ℕ).real A = ((S.filter fun n ↦ n ∈ A).card : ℝ) / S.card := by
  rw [measureReal_def]
  change (Measure.uniformOfFinset S A).toReal = _
  rw [Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- Uniform on the positive integers up to X, with a singleton at X = 0. -/
noncomputable def sourceFullSample (X : ℕ) : ProbabilityMeasure ℕ :=
  sourceFinsetSample (Finset.Icc 1 (max X 1)) (Finset.nonempty_Icc.mpr (le_max_right _ _))

theorem sourceFullSample_real {X : ℕ} (hX : 0 < X) (A : Set ℕ) :
    (sourceFullSample X : Measure ℕ).real A =
      (((Finset.Icc 1 X).filter fun n ↦ n ∈ A).card : ℝ) / X := by
  rw [sourceFullSample, sourceFinsetSample_real, max_eq_left hX, Nat.card_Icc]
  simp

theorem ceil_sqrt_le_nat (X : ℕ) : ⌈Real.sqrt (X : ℝ)⌉₊ ≤ X := by
  apply Nat.ceil_le.mpr
  rcases X with _ | X
  · simp
  · apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    have hx : 1 ≤ ((X + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 X
    nlinarith

/-- The arithmetic window of the proof, including both endpoints. -/
noncomputable def sourceWindowSample (X : ℕ) : ProbabilityMeasure ℕ :=
  sourceFinsetSample (Finset.Icc ⌈Real.sqrt (X : ℝ)⌉₊ X)
    (Finset.nonempty_Icc.mpr (ceil_sqrt_le_nat X))

theorem sourceWindowSample_real (X : ℕ) (A : Set ℕ) :
    (sourceWindowSample X : Measure ℕ).real A =
      (((Finset.Icc ⌈Real.sqrt (X : ℝ)⌉₊ X).filter fun n ↦ n ∈ A).card : ℝ) /
        (X + 1 - ⌈Real.sqrt (X : ℝ)⌉₊ : ℕ) := by
  rw [sourceWindowSample, sourceFinsetSample_real, Nat.card_Icc]

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyWindowWeakTransfer.lean =====
section
namespace PomeranceSarkozy

open Filter MeasureTheory
open scoped Topology ENNReal

/-- An event comparison transports a weak limit even when the two row
statistics live on different sample spaces. -/
theorem weak_limit_of_event_error {U V : ℕ → ProbabilityMeasure ℝ}
    {Z : ProbabilityMeasure ℝ} (hV : Tendsto V atTop (𝓝 Z))
    (herr : ∀ A : Set ℝ, MeasurableSet A →
      Tendsto (fun X ↦ (U X : Measure ℝ).real A - (V X : Measure ℝ).real A)
        atTop (𝓝 0)) :
    Tendsto U atTop (𝓝 Z) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  apply limsup_measure_closed_le_of_forall_tendsto_measure
  intro A hA hbd
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hV hbd
  have hv := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  have hu : Tendsto (fun X ↦ (U X : Measure ℝ).real A) atTop (𝓝 ((Z : Measure ℝ).real A)) := by
    simpa only [Function.comp_def, ← measureReal_def, sub_add_cancel, zero_add] using
      (herr A hA).add hv
  have he (p : ProbabilityMeasure ℝ) : ENNReal.ofReal ((p : Measure ℝ).real A) =
      (p : Measure ℝ) A := ofReal_measureReal (measure_ne_top _ _)
  simpa only [he] using ENNReal.tendsto_ofReal hu

/-- Perturbation in probability transports a weak limit for rows with
varying sample spaces and measures. -/
theorem weak_limit_of_row_perturbation {Ω : ℕ → Type*} [∀ X, MeasurableSpace (Ω X)]
    (P : (X : ℕ) → ProbabilityMeasure (Ω X)) (f g : (X : ℕ) → Ω X → ℝ)
    (hf : ∀ X, Measurable (f X)) (hg : ∀ X, Measurable (g X))
    {Z : ProbabilityMeasure ℝ}
    (hfZ : Tendsto (fun X ↦ (P X).map (f := (f X)) (hf X).aemeasurable) atTop (𝓝 Z))
    (herr : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun X ↦ (P X : Measure (Ω X)) {w | δ < dist (f X w) (g X w)}) atTop (𝓝 0)) :
    Tendsto (fun X ↦ (P X).map (f := (g X)) (hg X).aemeasurable) atTop (𝓝 Z) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  have hthick := tendsto_measure_cthickening_of_isClosed (μ := (Z : Measure ℝ))
    ⟨1, zero_lt_one, measure_ne_top _ _⟩ hF
  apply ge_of_tendsto (hthick.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] (0 : ℝ)) _)
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  let Fδ := Metric.cthickening δ F
  let err (X : ℕ) := (P X : Measure (Ω X)) {w | δ < dist (f X w) (g X w)}
  let good (X : ℕ) := ((P X).map (f := (f X)) (hf X).aemeasurable : Measure ℝ) Fδ
  have hle (X : ℕ) : ((P X).map (f := (g X)) (hg X).aemeasurable : Measure ℝ) F ≤ (good + err) X := by
    change ((P X : Measure (Ω X)).map (g X)) F ≤
      ((P X : Measure (Ω X)).map (f X)) Fδ + err X
    rw [Measure.map_apply (hg X) hF.measurableSet,
      Measure.map_apply (hf X) Metric.isClosed_cthickening.measurableSet]
    refine (measure_mono ?_).trans (measure_union_le (f X ⁻¹' Fδ) _)
    intro w hw
    by_cases he : δ < dist (f X w) (g X w)
    · exact Or.inr he
    · exact Or.inl (Metric.mem_cthickening_of_dist_le _ _ _ _ hw (le_of_not_gt he))
  refine (limsup_le_limsup (.of_forall hle)).trans ?_
  rw [ENNReal.limsup_add_of_right_tendsto_zero (herr δ hδ)]
  exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hfZ Metric.isClosed_cthickening

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyRestoreSample.lean =====
section
namespace PomeranceSarkozy

open Filter MeasureTheory
open scoped Topology Classical

theorem sourceWindow_ceil_sqrt_fraction :
    Tendsto (fun X : ℕ ↦ (⌈Real.sqrt (X : ℝ)⌉₊ : ℝ) / X) atTop (𝓝 0) := by
  have hx : Tendsto (fun X : ℕ ↦ (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := (Real.tendsto_sqrt_atTop.comp hx).inv_tendsto_atTop
  have hi := hx.inv_tendsto_atTop
  apply squeeze_zero' (Eventually.of_forall (fun _ ↦ by positivity))
    (g := fun X : ℕ ↦ (Real.sqrt (X : ℝ))⁻¹ + (X : ℝ)⁻¹)
  · filter_upwards [eventually_ge_atTop 1] with X hX
    have hXp : 0 < (X : ℝ) := by exact_mod_cast hX
    have hp := Real.sqrt_pos.2 hXp
    have he : Real.sqrt (X : ℝ) / X = (Real.sqrt (X : ℝ))⁻¹ := by
      field_simp
      nlinarith [Real.sq_sqrt hXp.le]
    calc
      _ ≤ (Real.sqrt (X : ℝ) + 1) / X :=
        div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le hXp.le
      _ = _ := by rw [add_div, he, one_div]
  · simpa only [Function.comp_def, Pi.inv_apply, zero_add] using hs.add hi

/-- The uniform probabilities of any event on the full sample and the upper
window differ by at most the discarded fraction, uniformly in the event. -/
theorem sourceFullSample_window_error {X : ℕ} (hX : 0 < X) (A : Set ℕ) :
    |(sourceFullSample X : Measure ℕ).real A - (sourceWindowSample X : Measure ℕ).real A| ≤
      (⌈Real.sqrt (X : ℝ)⌉₊ : ℝ) / X := by
  rw [sourceFullSample_real hX, sourceWindowSample_real]
  let s := ⌈Real.sqrt (X : ℝ)⌉₊
  let N := X + 1 - s
  let U := (Finset.Icc 1 X).filter fun n ↦ n ∈ A
  let W := (Finset.Icc s X).filter fun n ↦ n ∈ A
  change |(U.card : ℝ) / X - (W.card : ℝ) / N| ≤ (s : ℝ) / X
  have hsX : s ≤ X := ceil_sqrt_le_nat X
  have hs : 0 < s := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hX))
  have hNX : N ≤ X := by dsimp [N]; omega
  have hN : 0 < N := by dsimp [N]; omega
  have hXs : X ≤ N + s := by dsimp [N]; omega
  have hWU : W ⊆ U := by
    intro n hn
    obtain ⟨hi, h⟩ := Finset.mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs.trans_le hlo, hhi⟩, h⟩
  have hwf := Finset.card_le_card hWU
  have hwN : W.card ≤ N := (Finset.card_filter_le ..).trans_eq (Nat.card_Icc ..)
  have hu : U ⊆ W ∪ Finset.range s := by
    intro n hn
    by_cases h : n < s
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr h)
    · obtain ⟨hi, ha⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_of_not_gt h, (Finset.mem_Icc.mp hi).2⟩, ha⟩)
  have huw : U.card ≤ W.card + s := by
    simpa only [Finset.card_range] using
      (Finset.card_le_card hu).trans (Finset.card_union_le W (Finset.range s))
  have xp : 0 < (X : ℝ) := by exact_mod_cast hX
  have np : 0 < (N : ℝ) := by exact_mod_cast hN
  have nle : (N : ℝ) ≤ X := by exact_mod_cast hNX
  have xle : (X : ℝ) ≤ N + s := by exact_mod_cast hXs
  have wl : (W.card : ℝ) ≤ U.card := by exact_mod_cast hwf
  have wn : (W.card : ℝ) ≤ N := by exact_mod_cast hwN
  have ul : (U.card : ℝ) ≤ W.card + s := by exact_mod_cast huw
  rw [abs_le]
  constructor
  · apply (le_sub_iff_add_le).mpr
    rw [add_comm, ← le_sub_iff_add_le, sub_neg_eq_add, ← add_div]
    apply (div_le_div_iff₀ np xp).mpr
    calc
      (W.card : ℝ) * X = W.card * N + W.card * (X - N) := by ring
      _ ≤ U.card * N + N * (s : ℝ) := by
        gcongr
        linarith
      _ = (U.card + (s : ℝ)) * N := by ring
  · calc
      (U.card : ℝ) / X - W.card / N ≤ (W.card + (s : ℝ)) / X - W.card / X := by
        gcongr
      _ = _ := by ring

theorem sourceFullSample_window_event_error (A : ℕ → Set ℕ) :
    Tendsto (fun X ↦ (sourceFullSample X : Measure ℕ).real (A X) -
      (sourceWindowSample X : Measure ℕ).real (A X)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _)
    _ sourceWindow_ceil_sqrt_fraction
  filter_upwards [eventually_ge_atTop 1] with X hX
  exact sourceFullSample_window_error hX (A X)

theorem sourceFullSample_weak_limit_of_window (f : ℕ → ℕ → ℝ) {Z : ProbabilityMeasure ℝ}
    (h : Tendsto (fun X ↦ (sourceWindowSample X).map (f := (f X)) Measurable.of_discrete.aemeasurable) atTop (𝓝 Z)) :
    Tendsto (fun X ↦ (sourceFullSample X).map (f := (f X)) Measurable.of_discrete.aemeasurable) atTop (𝓝 Z) := by
  apply weak_limit_of_event_error h
  intro A hA
  simpa only [measureReal_def, ProbabilityMeasure.map_apply' _ Measurable.of_discrete.aemeasurable hA]
    using sourceFullSample_window_event_error fun X ↦ f X ⁻¹' A

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyOffsets.lean =====
section
namespace PomeranceSarkozy

open Finset

/-- The number of distinct prime divisors, with Mathlib's convention at zero. -/
def distinctPrimeCount (m : ℕ) : ℕ := m.primeFactors.card

/-- The exact counting function in Erdős–Pomerance–Sárközy, §3. -/
def sourceG (n : ℕ) : ℕ :=
  ((Icc 1 n).filter fun m => n < m + distinctPrimeCount m).card

def sourceOffsetEvents (n : ℕ) : Finset ℕ :=
  (range n).filter fun h => h < distinctPrimeCount (n-h)

theorem mem_sourceOffsetEvents {n h : ℕ} :
    h ∈ sourceOffsetEvents n ↔ h < n ∧ h < distinctPrimeCount (n-h) := by
  simp [sourceOffsetEvents]

theorem sourceG_eq_offset_card (n : ℕ) : sourceG n = (sourceOffsetEvents n).card := by
  unfold sourceG
  refine Finset.card_bij (fun m _ => n-m) ?_ ?_ ?_
  · intro m hm
    obtain ⟨⟨hm₁,hm₂⟩,hm₃⟩ := Finset.mem_filter.mp hm |>.imp_left Finset.mem_Icc.mp
    rw [mem_sourceOffsetEvents]
    have he : n-(n-m)=m := by omega
    rw [he]
    omega
  · intro m hm m' hm' he
    have h₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    have h₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1).2
    omega
  · intro h hh
    obtain ⟨hh₁,hh₂⟩ := mem_sourceOffsetEvents.mp hh
    refine ⟨n-h,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩,?_⟩
    omega

theorem distinctPrimeCount_pos {n : ℕ} (hn : 1 < n) : 0 < distinctPrimeCount n := by
  apply Finset.card_pos.mpr
  refine ⟨n.minFac,Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,?_⟩⟩
  omega

theorem sourceG_eq_one_add_positive_offsets {n : ℕ} (hn : 1 < n) :
    sourceG n = 1 + ((sourceOffsetEvents n).erase 0).card := by
  have hzero : 0∈sourceOffsetEvents n := mem_sourceOffsetEvents.mpr
    ⟨by omega,by simpa using distinctPrimeCount_pos hn⟩
  have hp := Finset.card_pos.mpr ⟨0,hzero⟩
  rw [sourceG_eq_offset_card,Finset.card_erase_of_mem hzero]
  omega

def restrictedPrimeCount (P : Finset ℕ) (m : ℕ) : ℕ :=
  (P∩m.primeFactors).card

theorem restrictedPrimeCount_le (P : Finset ℕ) (m : ℕ) :
    restrictedPrimeCount P m ≤ distinctPrimeCount m :=
  Finset.card_le_card Finset.inter_subset_right

def truncatedOffsets (P : Finset ℕ) (n H : ℕ) : Finset ℕ :=
  (Icc 1 H).filter fun h => h < n ∧ h < restrictedPrimeCount P (n-h)

def thresholdBand (P : Finset ℕ) (n H B : ℕ) : Finset ℕ :=
  (Icc 1 H).filter fun h =>
    h < n ∧ restrictedPrimeCount P (n-h) ≤ h ∧ h < restrictedPrimeCount P (n-h)+B

theorem truncatedOffsets_subset (P : Finset ℕ) (n H : ℕ) :
    truncatedOffsets P n H ⊆ (sourceOffsetEvents n).erase 0 := by
  intro h hh
  obtain ⟨hi,hN,hW⟩ := Finset.mem_filter.mp hh
  exact Finset.mem_erase.mpr ⟨by have := (Finset.mem_Icc.mp hi).1; omega,
    mem_sourceOffsetEvents.mpr ⟨hN,hW.trans_le (restrictedPrimeCount_le P _)⟩⟩

/-- Exact finite form of the near-threshold comparison in written §3.
The only omissions on a good sample are in the explicit threshold band. -/
theorem positiveOffset_difference_subset_band (P : Finset ℕ) (n H B : ℕ)
    (hTail : ∀ h ∈ (sourceOffsetEvents n).erase 0,h≤ H)
    (hSmall : ∀ h ∈ Icc 1 H, h < n →
      distinctPrimeCount (n-h) ≤ restrictedPrimeCount P (n-h)+B) :
    ((sourceOffsetEvents n).erase 0 \ truncatedOffsets P n H) ⊆ thresholdBand P n H B := by
  intro h hm
  obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp hm
  obtain ⟨hN,hω⟩ := mem_sourceOffsetEvents.mp (Finset.mem_erase.mp he).2
  have hI : h∈Icc 1 H := Finset.mem_Icc.mpr
    ⟨by have := (Finset.mem_erase.mp he).1; omega,hTail h he⟩
  have hle : restrictedPrimeCount P (n-h) ≤ h := by
    by_contra! hlt
    exact hn (Finset.mem_filter.mpr ⟨hI,hN,hlt⟩)
  exact Finset.mem_filter.mpr ⟨hI,hN,hle,hω.trans_le (hSmall h hI hN)⟩

theorem sourceG_truncation_bounds (P : Finset ℕ) {n : ℕ} (hn : 1 < n) (H B : ℕ)
    (hTail : ∀ h ∈ (sourceOffsetEvents n).erase 0,h≤ H)
    (hSmall : ∀ h ∈ Icc 1 H,h < n →
      distinctPrimeCount (n-h) ≤ restrictedPrimeCount P (n-h)+B) :
    1+(truncatedOffsets P n H).card ≤ sourceG n ∧
      sourceG n ≤ 1+(truncatedOffsets P n H).card+(thresholdBand P n H B).card := by
  rw [sourceG_eq_one_add_positive_offsets hn]
  have hs := truncatedOffsets_subset P n H
  have hc := Finset.card_le_card hs
  have he := Finset.card_le_card (positiveOffset_difference_subset_band P n H B hTail hSmall)
  rw [Finset.card_sdiff_of_subset hs] at he
  omega

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozySourceNormalization.lean =====
section
namespace PomeranceSarkozy

open Filter MeasureTheory
open scoped ENNReal Topology

private theorem window_loglog_bounds {X n : ℕ} (hX : 1 < (X : ℝ))
    (hn₀ : ⌈Real.sqrt (X : ℝ)⌉₊ ≤ n) (hn₁ : n ≤ X) :
    Real.log (Real.log X) - Real.log 2 ≤ Real.log (Real.log n) ∧
      Real.log (Real.log n) ≤ Real.log (Real.log X) := by
  have hXpos : 0 < (X : ℝ) := zero_lt_one.trans hX
  have hsqrt : Real.sqrt (X : ℝ) ≤ (n : ℝ) := Nat.ceil_le.mp hn₀
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos hX
  have hlogsqrt : Real.log (Real.sqrt (X : ℝ)) = Real.log (X : ℝ) / 2 := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hXpos]
    ring
  have hlognlo : Real.log (X : ℝ) / 2 ≤ Real.log (n : ℝ) := by
    rw [← hlogsqrt]
    exact Real.log_le_log (Real.sqrt_pos.2 hXpos) hsqrt
  have hlogn : 0 < Real.log (n : ℝ) := (half_pos hlogX).trans_le hlognlo
  constructor
  · rw [← Real.log_div hlogX.ne' (by norm_num)]
    exact Real.log_le_log (half_pos hlogX) hlognlo
  · exact Real.log_le_log hlogn (Real.log_le_log ((Real.sqrt_pos.2 hXpos).trans_le hsqrt)
      (Nat.cast_le.mpr hn₁))

/-- Uniform bound on the change of center and scale when the original
normalized value stays bounded. -/
private theorem quarterNormalization_dist_le {a x y c R : ℝ}
    (hc : 0 ≤ c) (hx : 0 < x - c) (hy : x - c ≤ y) (hyx : y ≤ x)
    (hf : |(a - x) / x ^ (1 / 4 : ℝ)| ≤ R) :
    dist ((a - x) / x ^ (1 / 4 : ℝ)) ((a - y) / y ^ (1 / 4 : ℝ)) ≤
      R * (c / (x - c)) + c / (x - c) ^ (1 / 4 : ℝ) := by
  have hypos : 0 < y := hx.trans_le hy
  have hxpos : 0 < x := hypos.trans_le hyx
  have hq : 0 ≤ (1 / 4 : ℝ) := by norm_num
  have hxq := Real.rpow_pos_of_pos hxpos (1 / 4 : ℝ)
  have hyq := Real.rpow_pos_of_pos hypos (1 / 4 : ℝ)
  have hxy : 0 ≤ x - y := sub_nonneg.mpr hyx
  have hscale_nonneg : 0 ≤ x ^ (1 / 4 : ℝ) / y ^ (1 / 4 : ℝ) - 1 := by
    apply sub_nonneg.mpr
    rw [le_div_iff₀ hyq, one_mul]
    exact Real.rpow_le_rpow hypos.le hyx hq
  have hshift : x - y ≤ c := by linarith
  have hscale : x ^ (1 / 4 : ℝ) / y ^ (1 / 4 : ℝ) - 1 ≤ c / (x - c) := by
    calc
      _ ≤ x / y - 1 := by
        apply sub_le_sub_right
        rw [← Real.div_rpow hxpos.le hypos.le]
        apply Real.rpow_le_self_of_one_le _ (by norm_num)
        simpa only [one_mul] using (le_div_iff₀ hypos).mpr (by simpa using hyx)
      _ = (x - y) / y := by rw [sub_div, div_self hypos.ne']
      _ ≤ c / y := div_le_div_of_nonneg_right hshift hypos.le
      _ ≤ c / (x - c) := div_le_div_of_nonneg_left hc hx hy
  calc
    _ = |((a - x) / x ^ (1 / 4 : ℝ)) * (x ^ (1 / 4 : ℝ) / y ^ (1 / 4 : ℝ) - 1) +
        (x - y) / y ^ (1 / 4 : ℝ)| := by
          rw [dist_comm, Real.dist_eq]
          congr 1
          field_simp [hxq.ne', hyq.ne']
          ring
    _ ≤ |(a - x) / x ^ (1 / 4 : ℝ)| * (x ^ (1 / 4 : ℝ) / y ^ (1 / 4 : ℝ) - 1) +
        (x - y) / y ^ (1 / 4 : ℝ) := by
          simpa only [abs_mul, abs_of_nonneg hscale_nonneg,
            abs_of_nonneg (div_nonneg hxy hyq.le)] using
              (abs_add_le (((a - x) / x ^ (1 / 4 : ℝ)) *
                (x ^ (1 / 4 : ℝ) / y ^ (1 / 4 : ℝ) - 1)) ((x - y) / y ^ (1 / 4 : ℝ)))
    _ ≤ _ := add_le_add
      ((mul_le_mul_of_nonneg_right hf hscale_nonneg).trans
        (mul_le_mul_of_nonneg_left hscale ((abs_nonneg _).trans hf)))
      ((div_le_div_of_nonneg_right hshift hyq.le).trans
        (div_le_div_of_nonneg_left hc (Real.rpow_pos_of_pos hx _)
          (Real.rpow_le_rpow hx.le hy hq)))

/-- On the upper arithmetic window, replacing the sample-size center and
quarter-root scale by the pointwise center and scale preserves the weak limit. -/
theorem sourceWindow_normalization_weak_limit (Z : ProbabilityMeasure ℝ)
    (h : Tendsto (fun X : ℕ ↦ (sourceWindowSample X).map (f := (fun n : ℕ ↦
      ((sourceG n : ℝ) - Real.log (Real.log X)) / Real.log (Real.log X) ^ (1 / 4 : ℝ))) Measurable.of_discrete.aemeasurable)
      atTop (𝓝 Z)) :
    Tendsto (fun X : ℕ ↦ (sourceWindowSample X).map (f := (fun n : ℕ ↦
      ((sourceG n : ℝ) - Real.log (Real.log n)) / Real.log (Real.log n) ^ (1 / 4 : ℝ))) Measurable.of_discrete.aemeasurable)
      atTop (𝓝 Z) := by
  let L (n : ℕ) := Real.log (Real.log n)
  let f (X n : ℕ) := ((sourceG n : ℝ) - L X) / L X ^ (1 / 4 : ℝ)
  let g (_ n : ℕ) := ((sourceG n : ℝ) - L n) / L n ^ (1 / 4 : ℝ)
  let ν (X : ℕ) := (sourceWindowSample X).map (f := (f X)) Measurable.of_discrete.aemeasurable
  let W (X : ℕ) := Finset.Icc ⌈Real.sqrt (X : ℝ)⌉₊ X
  let c := Real.log 2
  have hc : 0 ≤ c := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hν : Tendsto ν atTop (𝓝 Z) := h
  have hcompact : IsCompact (closure (Set.range ν)) :=
    hν.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.subset_insert Z _) hν.isCompact_insert_range.isClosed)
  have htight := isTightMeasureSet_of_isCompact_closure hcompact
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hLc : Tendsto (fun X ↦ L X - c) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-c) hL
  have hW (X : ℕ) : (sourceWindowSample X : Measure ℕ) ((W X : Set ℕ)ᶜ) = 0 := by
    change Measure.uniformOfFinset (W X) ((W X : Set ℕ)ᶜ) = 0
    rw [Measure.uniformOfFinset_apply]
    simp
  refine weak_limit_of_row_perturbation (Ω := fun _ ↦ ℕ) sourceWindowSample f g
    (fun _ ↦ .of_discrete) (fun _ ↦ .of_discrete) hν ?_
  intro δ hδ
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  obtain ⟨K, hK, hmass⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight η hη
  obtain ⟨R, hR⟩ := hK.bddAbove_image (continuous_abs : Continuous (fun x : ℝ ↦ |x|)).continuousOn
  have herr : Tendsto (fun X ↦ R * (c / (L X - c)) + c / (L X - c) ^ (1 / 4 : ℝ))
      atTop (𝓝 0) := by
    have hq := (tendsto_rpow_atTop (by norm_num : 0 < (1 / 4 : ℝ))).comp hLc
    simpa only [Function.comp_apply, mul_zero, zero_add] using
      ((tendsto_const_nhds.div_atTop hLc).const_mul R).add (tendsto_const_nhds.div_atTop hq)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1,
    hLc.eventually_gt_atTop 0, herr.eventually_lt_const hδ] with X hX hpos hclose
  have hsub : {n | δ < dist (f X n) (g X n)} ⊆ (W X : Set ℕ)ᶜ ∪ (f X) ⁻¹' Kᶜ := by
    intro n hn
    by_cases hnW : n ∈ W X
    · right
      intro hnK
      obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hnW
      obtain ⟨hy, hyx⟩ := window_loglog_bounds hX hnlo hnhi
      have hf : |f X n| ≤ R := hR (Set.mem_image_of_mem abs hnK)
      exact (not_lt_of_ge ((quarterNormalization_dist_le hc hpos hy hyx hf).trans hclose.le)) hn
    · exact Or.inl hnW
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hW, zero_add, ← (sourceWindowSample X).map_apply' Measurable.of_discrete.aemeasurable
    hK.isClosed.measurableSet.compl]
  exact hmass _ ⟨ν X, Set.mem_range_self X, rfl⟩

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozySourceProbability.lean =====
section
namespace PomeranceSarkozy

open Filter MeasureTheory
open scoped Asymptotics ENNReal Topology

private theorem counting_proportion_le_add_of_tail_imp {p q : ℕ → Prop}
    [DecidablePred p] [DecidablePred q] {N : ℕ} (hN : ∀ n ≥ N, p n → q n) (X : ℕ) :
    (((Finset.Icc 1 X).filter p).card : ℝ) / X ≤
      (((Finset.Icc 1 X).filter q).card : ℝ) / X + (N : ℝ) / X := by
  have hcard :
      ((Finset.Icc 1 X).filter p).card ≤ ((Finset.Icc 1 X).filter q).card + N := by
    have hsub : (Finset.Icc 1 X).filter p ⊆ (Finset.Icc 1 X).filter q ∪ Finset.range N := by
      intro n hn
      obtain ⟨hin, hp⟩ := Finset.mem_filter.mp hn
      by_cases hlarge : N ≤ n
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hin, hN n hlarge hp⟩)
      · exact Finset.mem_union_right _ (Finset.mem_range.mpr (lt_of_not_ge hlarge))
    refine (Finset.card_le_card hsub).trans ?_
    simpa only [Finset.card_range] using
      (Finset.card_union_le ((Finset.Icc 1 X).filter q) (Finset.range N))
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg X)

private theorem tendsto_cutoff_div (N : ℕ) :
    Tendsto (fun X : ℕ ↦ (N : ℝ) / X) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- An eventual implication transfers a zero-density bound. The finitely many earlier
indices contribute at most the cutoff divided by the sample size. -/
theorem tendsto_counting_proportion_of_eventually_imp {p q : ℕ → Prop}
    [DecidablePred p] [DecidablePred q] (hpq : ∀ᶠ n in atTop, p n → q n)
    (hq : Tendsto (fun X : ℕ ↦ (((Finset.Icc 1 X).filter q).card : ℝ) / X) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ ↦ (((Finset.Icc 1 X).filter p).card : ℝ) / X) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hpq
  refine squeeze_zero (fun X ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg X)) ?_
    (by simpa only [add_zero] using hq.add (tendsto_cutoff_div N))
  exact counting_proportion_le_add_of_tail_imp hN

open scoped Classical in
/-- A square-root error estimate on a density-one set implies the empirical
convergence in probability for the literal source counting function. -/
theorem source_sqrt_converges_in_probability_of_density_one (s : Set ℕ)
    (hDensity : Tendsto (fun X : ℕ ↦
      (((Finset.Icc 1 X).filter fun n ↦ n ∉ s).card : ℝ) / X) atTop (𝓝 0))
    (hEstimate : (fun n : ℕ ↦ (sourceG n : ℝ) - Real.log (Real.log n)) =o[atTop ⊓ 𝓟 s]
      (fun n : ℕ ↦ Real.sqrt (Real.log (Real.log n)))) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun X : ℕ ↦ (((Finset.Icc 1 X).filter fun n ↦
      ε < |((sourceG n : ℝ) - Real.log (Real.log n)) / Real.sqrt (Real.log (Real.log n))|).card : ℝ) /
      X) atTop (𝓝 0) := by
  have hsmall := hEstimate.tendsto_div_nhds_zero
  have hzero : |(0 : ℝ)| < ε := by simpa only [abs_zero] using hε
  have hnear := hsmall.abs.eventually (gt_mem_nhds hzero)
  refine tendsto_counting_proportion_of_eventually_imp ?_ hDensity
  filter_upwards [eventually_inf_principal.mp hnear] with n hn hbad hs
  exact lt_asymm hbad (hn hs)

open scoped Classical in
/-- A weak limit for the quarter-root normalization forces the square-root
exceedance proportions to tend to zero. -/
theorem source_sqrt_converges_in_probability_of_quarter_weak_limit
    {μ : ProbabilityMeasure ℝ}
    (hQuarter : Tendsto (fun X : ℕ ↦ (sourceFullSample X).map (f := (fun n : ℕ ↦
      ((sourceG n : ℝ) - Real.log (Real.log n)) / Real.log (Real.log n) ^ (1 / 4 : ℝ))) Measurable.of_discrete.aemeasurable)
      atTop (𝓝 μ)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun X : ℕ ↦ (((Finset.Icc 1 X).filter fun n ↦
      ε < |((sourceG n : ℝ) - Real.log (Real.log n)) / Real.sqrt (Real.log (Real.log n))|).card : ℝ) /
      X) atTop (𝓝 0) := by
  let L (n : ℕ) := Real.log (Real.log n)
  let f (n : ℕ) := ((sourceG n : ℝ) - L n) / L n ^ (1 / 4 : ℝ)
  let p (n : ℕ) := ε < |((sourceG n : ℝ) - L n) / Real.sqrt (L n)|
  let ν (X : ℕ) := (sourceFullSample X).map (f := f) Measurable.of_discrete.aemeasurable
  change Tendsto (fun X : ℕ ↦ (((Finset.Icc 1 X).filter p).card : ℝ) / X) atTop (𝓝 0)
  have hc : IsCompact (closure (Set.range ν)) :=
    hQuarter.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.subset_insert μ _) hQuarter.isCompact_insert_range.isClosed)
  have ht := isTightMeasureSet_of_isCompact_closure hc
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hscale : Tendsto (fun n ↦ L n ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1 / 4 : ℝ))).comp hL
  refine tendsto_order.mpr ⟨fun δ hδ ↦ Eventually.of_forall (fun X ↦
    hδ.trans_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg X))), ?_⟩
  intro δ hδ
  have hδhalf : 0 < δ / 2 := half_pos hδ
  obtain ⟨K, hK, hmass⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal (δ / 2)) (ENNReal.ofReal_pos.mpr hδhalf)
  obtain ⟨R, hR⟩ := hK.bddAbove_image (continuous_abs : Continuous (fun x : ℝ ↦ |x|)).continuousOn
  have hpoint : ∀ᶠ n in atTop, p n → n ∈ f ⁻¹' Kᶜ := by
    filter_upwards [hL.eventually_gt_atTop 0, hscale.eventually_ge_atTop (R / ε)]
      with n hn hRscale hbad hmem
    have hroot : Real.sqrt (L n) = L n ^ (1 / 4 : ℝ) * L n ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn]
      congr 1
      norm_num
    have hscale_pos : 0 < L n ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn _
    have hRε : R ≤ ε * L n ^ (1 / 4 : ℝ) := by
      simpa only [mul_comm] using (div_le_iff₀ hε).mp hRscale
    change ε < |((sourceG n : ℝ) - L n) / Real.sqrt (L n)| at hbad
    rw [hroot, ← div_div, abs_div, abs_of_pos hscale_pos] at hbad
    exact (not_lt_of_ge (hR (Set.mem_image_of_mem abs hmem)))
      (hRε.trans_lt ((lt_div_iff₀ hscale_pos).mp hbad))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hpoint
  have htail (X : ℕ) (hX : 0 < X) :
      (((Finset.Icc 1 X).filter fun n ↦ n ∈ f ⁻¹' Kᶜ).card : ℝ) / X ≤ δ / 2 := by
    have hbound : (ν X : Measure ℝ) Kᶜ ≤ ENNReal.ofReal (δ / 2) :=
      hmass _ ⟨ν X, Set.mem_range_self X, rfl⟩
    rw [← sourceFullSample_real hX (f ⁻¹' Kᶜ), measureReal_def]
    rw [← (sourceFullSample X).map_apply' Measurable.of_discrete.aemeasurable
      hK.isClosed.measurableSet.compl]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
      (ENNReal.toReal_ofReal hδhalf.le)
  filter_upwards [eventually_gt_atTop (0 : ℕ), (tendsto_cutoff_div N).eventually_lt_const hδhalf]
    with X hX hcutoff
  exact (counting_proportion_le_add_of_tail_imp hN X).trans_lt (by linarith [htail X hX])

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyPrimeCategorical.lean =====
section
namespace PomeranceSarkozy

open Finset
open scoped BigOperators

variable {A : Type*}

def bernoulliAtoms (H : ℕ) (b : ℚ) (S : Finset A) : ℚ :=
  b^S.card*(1-b)^(H-S.card)

def categoricalAtoms (H : ℕ) (b : ℚ) (S : Finset A) : ℚ :=
  if S.card=0 then 1-(H:ℚ)*b else if S.card=1 then b else 0

theorem one_sub_mul_le_one_sub_pow (b : ℚ) (_hb : 0≤ b) (hb₁ : b≤1) (n : ℕ) :
    1-(n:ℚ)*b ≤ (1-b)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hb₁)
    rw [pow_succ,Nat.cast_succ]
    have hp : 0≤(n:ℚ)*b^2 := by positivity
    nlinarith

theorem bernoulliAtoms_sum (I : Finset A) (b : ℚ) :
    (∑ S ∈ I.powerset,bernoulliAtoms I.card b S)=1 := by
  unfold bernoulliAtoms
  rw [Finset.sum_pow_mul_eq_add_pow]
  simp

theorem categoricalAtoms_sum (I : Finset A) (b : ℚ) :
    (∑ S ∈ I.powerset,categoricalAtoms I.card b S)=1 := by
  classical
  unfold categoricalAtoms
  have hsplit (S : Finset A) :
      (if S.card=0 then 1-(I.card:ℚ)*b else if S.card=1 then b else 0) =
        (if S.card=0 then 1-(I.card:ℚ)*b else 0)+(if S.card=1 then b else 0) := by
    by_cases h : S.card=0 <;> simp_all
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
    ← Finset.powersetCard_eq_filter,← Finset.powersetCard_eq_filter,
    Finset.powersetCard_zero,Finset.sum_singleton,Finset.sum_const,Finset.card_powersetCard,
    Nat.choose_one_right,nsmul_eq_mul]
  ring

/-- A one-prime categorical law is within H(H-1)b² in total
variation of the independent Bernoulli law on the same coordinates. -/
theorem categorical_bernoulli_l1 (I : Finset A) (b : ℚ)
    (hb : 0≤ b) (hb₁ : b≤1) :
    (∑ S ∈ I.powerset, |categoricalAtoms I.card b S-bernoulliAtoms I.card b S|) ≤
      2*(I.card:ℚ)*((I.card-1:ℕ):ℚ)*b^2 := by
  classical
  let d (S : Finset A) := categoricalAtoms I.card b S-bernoulliAtoms I.card b S
  have hsum : (∑ S ∈ I.powerset,d S)=0 := by
    simp [d,Finset.sum_sub_distrib,categoricalAtoms_sum,bernoulliAtoms_sum]
  have hnonpos (S : Finset A) (h : S.card≠1) : d S≤0 := by
    unfold d categoricalAtoms bernoulliAtoms
    by_cases h₀ : S.card=0
    · simpa [h₀,sub_nonpos] using one_sub_mul_le_one_sub_pow b hb hb₁ I.card
    · rw [if_neg h₀,if_neg h]
      have hh : 0≤ b^S.card*(1-b)^(I.card-S.card) :=
        mul_nonneg (pow_nonneg hb _) (pow_nonneg (sub_nonneg.mpr hb₁) _)
      linarith
  have hsingle (S : Finset A) (h : S.card=1) : 0≤ d S := by
    unfold d categoricalAtoms bernoulliAtoms
    simp [h]
    have hp : (1-b)^(I.card-1)≤1 :=
      pow_le_one₀ (sub_nonneg.mpr hb₁) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hp hb]
  have habs (S : Finset A) : |d S|=2*(if S.card=1 then d S else 0)-d S := by
    by_cases h : S.card=1
    · rw [if_pos h,abs_of_nonneg (hsingle S h)]; ring
    · rw [if_neg h,abs_of_nonpos (hnonpos S h)]; ring
  change (∑ S ∈ I.powerset,|d S|) ≤ _
  simp_rw [habs]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hsum,sub_zero,← Finset.sum_filter,
    ← Finset.powersetCard_eq_filter]
  have hsingle' : (∑ S ∈ I.powersetCard 1,d S) =
      (I.card:ℚ)*(b-b*(1-b)^(I.card-1)) := by
    trans ∑ _S ∈ I.powersetCard 1,(b-b*(1-b)^(I.card-1))
    · apply Finset.sum_congr rfl
      intro S hS
      have hc := (Finset.mem_powersetCard.mp hS).2
      simp only [d,categoricalAtoms,bernoulliAtoms,hc,one_ne_zero,ite_false,ite_true,pow_one]
    · simp [Finset.card_powersetCard,nsmul_eq_mul]; ring
  rw [hsingle']
  have he := mul_le_mul_of_nonneg_left (one_sub_mul_le_one_sub_pow b hb hb₁ (I.card-1)) hb
  have hh : b-b*(1-b)^(I.card-1)≤((I.card-1:ℕ):ℚ)*b^2 := by nlinarith
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left hh (show 0≤2*(I.card:ℚ) by positivity)

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyBonferroniKernel.lean =====
section
namespace PomeranceSarkozy

open Finset

def truncatedAlternatingChoose (d r : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (r+1),(-1:ℤ)^k*(d.choose k:ℤ)

theorem truncatedAlternatingChoose_zero (r : ℕ) :
    truncatedAlternatingChoose 0 r=1 := by
  unfold truncatedAlternatingChoose
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
    simp
  · simp

/-- Exact deterministic error inequality for a truncated
inclusion-exclusion sum on a set of size d. -/
theorem truncatedAlternatingChoose_error (d r : ℕ) :
    |truncatedAlternatingChoose d r-(if d=0 then 1 else 0)| ≤ (d.choose (r+1):ℤ) := by
  cases d with
  | zero => simp [truncatedAlternatingChoose_zero]
  | succ d =>
    unfold truncatedAlternatingChoose
    rw [Int.alternating_sum_range_choose_eq_choose]
    simp only [Nat.succ_ne_zero,ite_false,sub_zero,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    have hd : d.choose r ≤ (d+1).choose (r+1) := by rw [Nat.choose_succ_succ']; omega
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hd

theorem powerset_truncated_alternating (S : Finset ℕ) (r : ℕ) :
    (∑ T ∈ S.powerset with T.card≤ r,(-1:ℤ)^T.card) = truncatedAlternatingChoose S.card r := by
  classical
  have hf : S.powerset.filter (fun T => T.card≤ r) =
      S.powerset.filter (fun T => T.card∈Finset.range (r+1)) := by
    ext T
    simp
  rw [hf,← Finset.sum_fiberwise_eq_sum_filter]
  unfold truncatedAlternatingChoose
  apply Finset.sum_congr rfl
  intro k _
  have hset : S.powerset.filter (fun T => T.card=k) = S.powersetCard k := by
    ext T
    simp
  rw [hset]
  have hmod : (∑ T ∈ S.powersetCard k,(-1:ℤ)^T.card) =
      ∑ T ∈ S.powersetCard k,(-1:ℤ)^k :=
    Finset.sum_congr rfl (fun T ht => by rw [(Finset.mem_powersetCard.mp ht).2])
  rw [hmod,Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard,mul_comm]

theorem powerset_truncated_alternating_error (S : Finset ℕ) (r : ℕ) :
    |(∑ T ∈ S.powerset with T.card≤ r,(-1:ℤ)^T.card)-(if S=∅ then 1 else 0)| ≤
      (S.card.choose (r+1):ℤ) := by
  rw [powerset_truncated_alternating]
  simpa only [Finset.card_eq_zero] using truncatedAlternatingChoose_error S.card r

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyAtomKernel.lean =====
section
namespace PomeranceSarkozy

open Finset
open Classical
variable {A : Type*} [DecidableEq A]

omit [DecidableEq A] in
theorem generic_powerset_truncated_alternating (S : Finset A) (r : ℕ) :
    (∑ T ∈ S.powerset with T.card≤ r,(-1:ℤ)^T.card) = truncatedAlternatingChoose S.card r := by
  have hf : S.powerset.filter (fun T => T.card≤ r) =
      S.powerset.filter (fun T => T.card∈Finset.range (r+1)) := by
    ext T
    simp
  rw [hf,← Finset.sum_fiberwise_eq_sum_filter]
  unfold truncatedAlternatingChoose
  apply Finset.sum_congr rfl
  intro k _
  have hset : S.powerset.filter (fun T => T.card=k) = S.powersetCard k := by
    ext T
    simp
  rw [hset]
  have hmod : (∑ T ∈ S.powersetCard k,(-1:ℤ)^T.card) =
      ∑ T ∈ S.powersetCard k,(-1:ℤ)^k :=
    Finset.sum_congr rfl (fun T ht => by rw [(Finset.mem_powersetCard.mp ht).2])
  rw [hmod,Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard,mul_comm]

def signedAtomKernel (I S B : Finset A) (r : ℕ) : ℤ :=
  ∑ T ∈ ((I\S).powerset.filter fun T => T.card≤ r),
    if S∪T ⊆ B then (-1:ℤ)^T.card else 0

def atomRemainderKernel (I S B : Finset A) (r : ℕ) : ℤ :=
  ∑ T ∈ (I\S).powersetCard (r+1),if S∪T ⊆ B then 1 else 0

theorem signedAtomKernel_of_subset (I S B : Finset A) (r : ℕ)
    (hB : B⊆I) (hS : S⊆B) :
    signedAtomKernel I S B r = truncatedAlternatingChoose (B\S).card r := by
  unfold signedAtomKernel
  rw [← Finset.sum_filter]
  have hf : (((I\S).powerset.filter (fun T => T.card≤ r)).filter (fun T => S∪T⊆B)) =
      (B\S).powerset.filter (fun T => T.card≤ r) := by
    ext T
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.union_subset_iff,hS,true_and]
    constructor
    · rintro ⟨⟨hI,hcard⟩,hTB⟩
      exact ⟨Finset.subset_sdiff.mpr ⟨hTB,(Finset.subset_sdiff.mp hI).2⟩,hcard⟩
    · rintro ⟨hBS,hcard⟩
      obtain ⟨hTB,hd⟩ := Finset.subset_sdiff.mp hBS
      exact ⟨⟨Finset.subset_sdiff.mpr ⟨hTB.trans hB,hd⟩,hcard⟩,hTB⟩
  rw [hf,generic_powerset_truncated_alternating]

theorem atomRemainderKernel_of_subset (I S B : Finset A) (r : ℕ)
    (hB : B⊆I) (hS : S⊆B) :
    atomRemainderKernel I S B r = ((B\S).card.choose (r+1):ℤ) := by
  unfold atomRemainderKernel
  rw [← Finset.sum_filter]
  have h : (((I\S).powersetCard (r+1)).filter (fun T => S∪T⊆B)) =
      (B\S).powersetCard (r+1) := by
    ext T
    simp only [Finset.mem_filter,Finset.mem_powersetCard,Finset.union_subset_iff,hS,true_and]
    constructor
    · rintro ⟨⟨hI,hcard⟩,hTB⟩
      exact ⟨Finset.subset_sdiff.mpr ⟨hTB,(Finset.subset_sdiff.mp hI).2⟩,hcard⟩
    · rintro ⟨hBS,hcard⟩
      obtain ⟨hTB,hd⟩ := Finset.subset_sdiff.mp hBS
      exact ⟨⟨Finset.subset_sdiff.mpr ⟨hTB.trans hB,hd⟩,hcard⟩,hTB⟩
  rw [h,Finset.sum_const,Finset.card_powersetCard,nsmul_one]

/-- Exact pointwise error for recovering a single atom from a
truncated family of inclusion indicators. -/
theorem signedAtomKernel_error (I S B : Finset A) (r : ℕ) (hB : B⊆I) :
    |signedAtomKernel I S B r-(if B=S then 1 else 0)| ≤ atomRemainderKernel I S B r := by
  by_cases hS : S⊆B
  · rw [signedAtomKernel_of_subset I S B r hB hS,
      atomRemainderKernel_of_subset I S B r hB hS]
    have hiff : (B\S).card=0 ↔ B=S := by
      rw [Finset.card_eq_zero,Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h => le_antisymm h hS,fun he => he.le⟩
    simpa only [hiff] using truncatedAlternatingChoose_error (B\S).card r
  · have hs (T : Finset A) : ¬ S∪T⊆B :=
      fun h => hS (Finset.union_subset_iff.mp h).1
    have hb : B≠S := fun h => hS h.ge
    simp [signedAtomKernel,atomRemainderKernel,hs,hb]

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyAtomLaw.lean =====
section
namespace PomeranceSarkozy

open Finset
open Classical
variable {A : Type*} [DecidableEq A]

def lawInclusion (I : Finset A) (p : Finset A→ℚ) (T : Finset A) : ℚ :=
  ∑ B ∈ I.powerset,if T⊆B then p B else 0

def recoverAtom (I : Finset A) (p : Finset A→ℚ) (S : Finset A) (r : ℕ) : ℚ :=
  ∑ T ∈ (I\S).powerset with T.card≤ r,(-1:ℚ)^T.card*lawInclusion I p (S∪T)

def recoverRemainder (I : Finset A) (p : Finset A→ℚ) (S : Finset A) (r : ℕ) : ℚ :=
  ∑ T ∈ (I\S).powersetCard (r+1),lawInclusion I p (S∪T)

theorem recoverAtom_as_pointwise (I : Finset A) (p : Finset A→ℚ) (S : Finset A) (r : ℕ) :
    recoverAtom I p S r = ∑ B ∈ I.powerset,p B*(signedAtomKernel I S B r:ℚ) := by
  unfold recoverAtom lawInclusion signedAtomKernel
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s:=(I\S).powerset.filter (fun T => T.card≤ r))]
  apply Finset.sum_congr rfl
  intro B _
  rw [Int.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  by_cases h : S∪T⊆B <;> simp [h,mul_comm]

theorem recoverRemainder_as_pointwise (I : Finset A) (p : Finset A→ℚ) (S : Finset A) (r : ℕ) :
    recoverRemainder I p S r = ∑ B ∈ I.powerset,p B*(atomRemainderKernel I S B r:ℚ) := by
  unfold recoverRemainder lawInclusion atomRemainderKernel
  rw [Finset.sum_comm (s:=(I\S).powersetCard (r+1))]
  apply Finset.sum_congr rfl
  intro B _
  rw [Int.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  by_cases h : S∪T⊆B <;> simp [h]

/-- A fixed sample atom is recovered up to the exact next-rank inclusion
mass. This is Bonferroni with no asymptotic approximation. -/
theorem recoverAtom_error (I : Finset A) (p : Finset A→ℚ) (S : Finset A) (r : ℕ)
    (hp : ∀ B∈I.powerset,0≤ p B) (hS : S⊆I) :
    |recoverAtom I p S r - p S| ≤ recoverRemainder I p S r := by
  have hs : (∑ B ∈ I.powerset,p B*(if B=S then (1:ℚ) else 0)) = p S := by
    simp_rw [mul_ite,mul_one,mul_zero]
    rw [Finset.sum_ite_eq',if_pos (Finset.mem_powerset.mpr hS)]
  rw [recoverAtom_as_pointwise,recoverRemainder_as_pointwise,← hs,← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro B hB
  rw [abs_mul,abs_of_nonneg (hp B hB)]
  apply mul_le_mul_of_nonneg_left _ (hp B hB)
  have he := signedAtomKernel_error I S B r (Finset.mem_powerset.mp hB)
  exact_mod_cast he

/-- The direct comparison between two atom masses, under a bound on
each of their truncated inclusion probabilities. -/
theorem recoverAtom_compare (I : Finset A) (p q : Finset A→ℚ) (S : Finset A) (r : ℕ)
    (hp : ∀ B∈I.powerset,0≤ p B) (hq : ∀ B∈I.powerset,0≤ q B)
    (hS : S⊆I) (ε : ℚ)
    (he : ∀ T ∈ ((I\S).powerset.filter fun T => T.card≤ r),
      |lawInclusion I p (S∪T)-lawInclusion I q (S∪T)|≤ε) :
    |p S-q S| ≤ (recoverRemainder I p S r + recoverRemainder I q S r) +
      (((I\S).powerset.filter fun T => T.card≤ r).card:ℚ)*ε := by
  have hb : |recoverAtom I p S r-recoverAtom I q S r| ≤
      (((I\S).powerset.filter fun T => T.card≤ r).card:ℚ)*ε := by
    unfold recoverAtom
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ T ∈ (I\S).powerset with T.card≤ r,ε := by
        apply Finset.sum_le_sum
        intro T hT
        rw [abs_mul,abs_pow]
        simp only [abs_neg,abs_one,one_pow,one_mul]
        exact he T hT
      _ = _ := by simp [nsmul_eq_mul]
  have hp' := recoverAtom_error I p S r hp hS
  have hq' := recoverAtom_error I q S r hq hS
  have hjoin : p S-q S = (p S-recoverAtom I p S r) +
      (recoverAtom I p S r-recoverAtom I q S r) + (recoverAtom I q S r-q S) := by ring
  rw [hjoin]
  refine (abs_add_le _ _).trans ?_
  have hstep := abs_add_le (p S-recoverAtom I p S r)
    (recoverAtom I p S r-recoverAtom I q S r)
  rw [abs_sub_comm (p S) (recoverAtom I p S r)] at hstep
  linarith

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozySubsetPairs.lean =====
section
namespace PomeranceSarkozy

open Finset
open Classical
variable {A : Type*} [DecidableEq A]

abbrev DisjointExtensionPair (I : Finset A) :=
  Σ S : ↥I.powerset,↥(I\S.val).powerset

abbrev NestedSubsetPair (I : Finset A) :=
  Σ T : ↥I.powerset,↥T.val.powerset

/-- An extension pair (S,U) with disjoint U is exactly an outer
subset T=S∪U together with an inner subset S. -/
def disjointExtensionEquiv (I : Finset A) : DisjointExtensionPair I ≃ NestedSubsetPair I where
  toFun q := by
    rcases q with ⟨S,U⟩
    have hS := Finset.mem_powerset.mp S.property
    have hU := (Finset.subset_sdiff.mp (Finset.mem_powerset.mp U.property)).1
    exact ⟨⟨S.val∪U.val,Finset.mem_powerset.mpr (Finset.union_subset hS hU)⟩,
      ⟨S.val,Finset.mem_powerset.mpr Finset.subset_union_left⟩⟩
  invFun q := by
    rcases q with ⟨T,S⟩
    have hT := Finset.mem_powerset.mp T.property
    have hS := Finset.mem_powerset.mp S.property
    exact ⟨⟨S.val,Finset.mem_powerset.mpr (hS.trans hT)⟩,
      ⟨T.val\S.val,Finset.mem_powerset.mpr (by
        intro x hx
        have hh := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨hT hh.1,hh.2⟩)⟩⟩
  left_inv q := by
    rcases q with ⟨S,U⟩
    have hd := (Finset.subset_sdiff.mp (Finset.mem_powerset.mp U.property)).2
    have h : (S.val∪U.val)\S.val=U.val := by
      ext x
      simp only [Finset.mem_sdiff,Finset.mem_union]
      constructor
      · intro hx
        exact hx.1.resolve_left hx.2
      · intro hx
        exact ⟨Or.inr hx,fun hy => (Finset.disjoint_left.mp hd) hx hy⟩
    let V : ↥(I\S.val).powerset := ⟨(S.val∪U.val)\S.val,by rw [h]; exact U.property⟩
    change (⟨S,V⟩ : DisjointExtensionPair I) = ⟨S,U⟩
    exact congrArg (Sigma.mk S) (Subtype.ext h)
  right_inv q := by
    rcases q with ⟨T,S⟩
    have hS := Finset.mem_powerset.mp S.property
    have h : S.val∪(T.val\S.val)=T.val := by rw [Finset.union_comm,Finset.sdiff_union_of_subset hS]
    let V : ↥I.powerset := ⟨S.val∪(T.val\S.val),by rw [h]; exact T.property⟩
    let W : ↥V.val.powerset := ⟨S.val,Finset.mem_powerset.mpr Finset.subset_union_left⟩
    change (⟨V,W⟩ : NestedSubsetPair I) = ⟨T,S⟩
    refine Sigma.ext (Subtype.ext h) ?_
    apply (Subtype.heq_iff_coe_eq (by
      intro x
      change x ∈ (S.val ∪ (T.val \ S.val)).powerset ↔ x ∈ T.val.powerset
      rw [h])).mpr
    rfl


/-- Sum reindexing behind the (2^{|T|}) count of extensions in the
finite total-variation proof. -/
theorem sum_disjointExtensions (I : Finset A) (w : Finset A→Finset A→ℚ) :
    (∑ S ∈ I.powerset,∑ U ∈ (I\S).powerset,w (S∪U) S) =
      ∑ T ∈ I.powerset,∑ S ∈ T.powerset,w T S := by
  have h := Fintype.sum_equiv (disjointExtensionEquiv I)
    (fun q : DisjointExtensionPair I => w (q.1.val∪q.2.val) q.1.val)
    (fun q : NestedSubsetPair I => w q.1.val q.2.val) (by intro q; rcases q; rfl)
  rw [Fintype.sum_sigma,Fintype.sum_sigma] at h
  calc
    _ = ∑ S : ↥I.powerset,∑ U : ↥(I\S.val).powerset,w (S.val∪U.val) S.val := by
      rw [← Finset.sum_coe_sort I.powerset]
      apply Fintype.sum_congr
      intro S
      exact (Finset.sum_coe_sort (I\S.val).powerset (fun U => w (S.val∪U) S.val)).symm
    _ = ∑ T : ↥I.powerset,∑ S : ↥T.val.powerset,w T.val S.val := h
    _ = _ := by
      rw [← Finset.sum_coe_sort I.powerset]
      apply Fintype.sum_congr
      intro T
      exact Finset.sum_coe_sort T.val.powerset (w T.val)

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyTruncationSums.lean =====
section
namespace PomeranceSarkozy

open Finset
open Classical
variable {A : Type*} [DecidableEq A]

def smallSubsets (I : Finset A) (R : ℕ) : Finset (Finset A) :=
  I.powerset.filter fun S => S.card≤ R

theorem disjointExtension_card {I S U : Finset A} (h : U ∈ (I\S).powerset) :
    (S∪U).card=S.card+U.card :=
  Finset.card_union_of_disjoint ((Finset.subset_sdiff.mp (Finset.mem_powerset.mp h)).2.symm)

theorem truncatedExtension_sum (I : Finset A) (R : ℕ) (ε : ℚ) :
    (∑ S ∈ smallSubsets I R,
      (((I\S).powerset.filter fun T => T.card≤ R-S.card).card:ℚ)*ε) =
      ∑ T ∈ smallSubsets I R,(2:ℚ)^T.card*ε := by
  calc
    _ = ∑ S ∈ I.powerset,∑ U ∈ (I\S).powerset,if (S∪U).card≤ R then ε else 0 := by
      unfold smallSubsets
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S _
      by_cases hS : S.card≤ R
      · rw [if_pos hS,← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro U hU
        have hcard := disjointExtension_card hU
        have hiff : U.card≤ R-S.card ↔ (S∪U).card≤ R := by omega
        simp only [hiff]
      · rw [if_neg hS]
        symm
        apply Finset.sum_eq_zero
        intro U hU
        have hcard := disjointExtension_card hU
        exact if_neg (by omega)
    _ = ∑ T ∈ I.powerset,∑ S ∈ T.powerset,if T.card≤ R then ε else 0 :=
       sum_disjointExtensions I (fun T _ => if T.card≤ R then ε else 0)
    _ = _ := by
      unfold smallSubsets
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro T _
      by_cases h : T.card≤ R
      · simp [h,Finset.card_powerset,nsmul_eq_mul,Nat.cast_pow]
      · simp [h]

theorem lawInclusion_nonneg (I : Finset A) (p : Finset A→ℚ)
    (hp : ∀ B∈I.powerset,0≤ p B) (T : Finset A) :
    0≤ lawInclusion I p T := by
  unfold lawInclusion
  apply Finset.sum_nonneg
  intro B hB
  split
  · exact hp B hB
  · rfl

theorem recoverRemainder_sum_bound (I : Finset A) (p : Finset A→ℚ) (R : ℕ)
    (hp : ∀ B∈I.powerset,0≤ p B) :
    (∑ S ∈ smallSubsets I R,recoverRemainder I p S (R-S.card)) ≤
      (2:ℚ)^(R+1)*∑ T ∈ I.powersetCard (R+1),lawInclusion I p T := by
  calc
    _ = ∑ S ∈ I.powerset,∑ U ∈ (I\S).powerset,
          if (S∪U).card=R+1 ∧ S.card≤ R then lawInclusion I p (S∪U) else 0 := by
      unfold smallSubsets
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S _
      by_cases hS : S.card≤ R
      · rw [if_pos hS,recoverRemainder,Finset.powersetCard_eq_filter,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro U hU
        have hcard := disjointExtension_card hU
        have hiff : U.card=R-S.card+1 ↔ (S∪U).card=R+1 := by omega
        simp only [hiff,hS,and_true]
      · simp [hS]
    _ = ∑ T ∈ I.powerset,∑ S ∈ T.powerset,
            if T.card=R+1 ∧ S.card≤ R then lawInclusion I p T else 0 :=
      sum_disjointExtensions I (fun T S => if T.card=R+1 ∧ S.card≤ R then lawInclusion I p T else 0)
    _ ≤ ∑ T ∈ I.powerset,if T.card=R+1 then (2:ℚ)^(R+1)*lawInclusion I p T else 0 := by
      apply Finset.sum_le_sum
      intro T _
      by_cases hT : T.card=R+1
      · rw [if_pos hT]
        calc
          _ ≤ ∑ S ∈ T.powerset,lawInclusion I p T := by
            apply Finset.sum_le_sum
            intro S _
            split
            · rfl
            · exact lawInclusion_nonneg I p hp T
          _ = _ := by simp [Finset.card_powerset,hT,nsmul_eq_mul,Nat.cast_pow]
      · simp [hT]
    _ = _ := by rw [← Finset.sum_filter,← Finset.powersetCard_eq_filter,Finset.mul_sum]

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyFiniteTotalVariation.lean =====
section
namespace PomeranceSarkozy

open Finset
open Classical
variable {A : Type*} [DecidableEq A]

def largeSubsets (I : Finset A) (R : ℕ) : Finset (Finset A) :=
  I.powerset.filter fun S => ¬S.card≤ R

set_option maxHeartbeats 600000 in
theorem largeAtomMass_le (I : Finset A) (p : Finset A→ℚ) (R : ℕ)
    (hp : ∀ S∈I.powerset,0≤ p S) :
    (∑ S ∈ largeSubsets I R,p S) ≤
      ∑ T ∈ I.powersetCard (R+1),lawInclusion I p T := by
  unfold lawInclusion largeSubsets
  rw [Finset.sum_comm (s:=I.powersetCard (R+1)),Finset.sum_filter]
  apply Finset.sum_le_sum
  intro S hS
  by_cases hR : S.card≤ R
  · simp only [not_true_eq_false,hR,ite_false]
    apply Finset.sum_nonneg
    intro T _
    split
    · exact hp S hS
    · rfl
  · rw [if_pos hR]
    obtain ⟨T,hTS,hCard⟩ := Finset.exists_subset_card_eq
      (show R+1≤ S.card from Nat.succ_le_of_lt (Nat.lt_of_not_ge hR))
    have hTI : T∈I.powersetCard (R+1) :=
      Finset.mem_powersetCard.mpr ⟨hTS.trans (Finset.mem_powerset.mp hS),hCard⟩
    calc
      _ = (if T⊆S then p S else (0:ℚ)) := by rw [if_pos hTS]
      _ ≤ _ := Finset.single_le_sum (s:=I.powersetCard (R+1))
        (f:=fun U : Finset A => if U⊆S then p S else (0:ℚ)) (fun U _ => by
        split
        · exact hp S hS
        · rfl) hTI

set_option maxHeartbeats 1000000 in
/-- Quantitative finite total-variation transfer by truncated
inclusion-exclusion. The left side is twice total variation when the
input weights are probability laws. -/
theorem truncated_inclusion_total_variation (I : Finset A) (p q : Finset A→ℚ)
    (R : ℕ) (ε : ℚ)
    (hp : ∀ S∈I.powerset,0≤ p S) (hq : ∀ S∈I.powerset,0≤ q S)
    (hinc : ∀ T∈smallSubsets I R,|lawInclusion I p T-lawInclusion I q T|≤ε) :
    (∑ S ∈ I.powerset,|p S-q S|) ≤
      (∑ T ∈ smallSubsets I R,(2:ℚ)^T.card*ε) +
      ((2:ℚ)^(R+1)+1) *
        ((∑ T ∈ I.powersetCard (R+1),lawInclusion I p T) +
          (∑ T ∈ I.powersetCard (R+1),lawInclusion I q T)) := by
  have hf :
      (∑ S ∈ smallSubsets I R,|p S-q S|) ≤
        ∑ S ∈ smallSubsets I R,((recoverRemainder I p S (R-S.card) +
            recoverRemainder I q S (R-S.card)) +
          (((I\S).powerset.filter fun T => T.card≤ R-S.card).card:ℚ)*ε) := by
    apply Finset.sum_le_sum
    intro S hS
    obtain ⟨hSI,hSR⟩ := Finset.mem_filter.mp hS
    apply recoverAtom_compare I p q S _ hp hq (Finset.mem_powerset.mp hSI) ε
    intro U hU
    obtain ⟨hUI,hUR⟩ := Finset.mem_filter.mp hU
    have hUsub := (Finset.subset_sdiff.mp (Finset.mem_powerset.mp hUI)).1
    have hcard := disjointExtension_card hUI
    exact hinc _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset (Finset.mem_powerset.mp hSI) hUsub),by omega⟩)
  have hl :
      (∑ S ∈ largeSubsets I R,|p S-q S|) ≤
        (∑ S ∈ largeSubsets I R,p S) + ∑ S ∈ largeSubsets I R,q S := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro S hS
    have hSI : S∈I.powerset := (Finset.mem_filter.mp hS).1
    have hh := abs_sub_le (p S) 0 (q S)
    simpa [abs_of_nonneg (hp S hSI),abs_of_nonneg (hq S hSI)] using hh
  have hs :
      (∑ S ∈ smallSubsets I R,|p S-q S|)+(∑ S ∈ largeSubsets I R,|p S-q S|) =
        ∑ S ∈ I.powerset,|p S-q S| :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  rw [← hs]
  simp only [Finset.sum_add_distrib,truncatedExtension_sum] at hf
  have he₁ := recoverRemainder_sum_bound I p R hp
  have he₂ := recoverRemainder_sum_bound I q R hq
  have ht₁ := largeAtomMass_le I p R hp
  have ht₂ := largeAtomMass_le I q R hq
  rw [add_mul,mul_add,one_mul]
  linarith

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyFiniteSieve.lean =====
section
namespace PomeranceSarkozy

open Finset
open Classical

def primeTailSamples (P : Finset ℕ) (L X h a : ℕ) : Finset ℕ :=
  (Icc L X).filter fun n => h < n ∧ a ≤ restrictedPrimeCount P (n-h)

def multipleSamples (L X h d : ℕ) : Finset ℕ :=
  (Icc L X).filter fun n => h < n ∧ d∣n-h

theorem selectedPrimeProduct_dvd {S : Finset ℕ} {m : ℕ} (h : S⊆m.primeFactors) :
    (∏ p ∈ S,p) ∣ m :=
  (Finset.prod_dvd_prod_of_subset S m.primeFactors id h).trans (Nat.prod_primeFactors_dvd m)

theorem primeTail_witness {P : Finset ℕ} {L X h a n : ℕ}
    (hn : n∈primeTailSamples P L X h a) :
    ∃ S ∈ P.powersetCard a,n∈multipleSamples L X h (∏ p ∈ S,p) := by
  obtain ⟨hnI,hnH,hnω⟩ := Finset.mem_filter.mp hn
  obtain ⟨S,hSub,hCard⟩ := Finset.exists_subset_card_eq hnω
  exact ⟨S,Finset.mem_powersetCard.mpr ⟨hSub.trans Finset.inter_subset_left,hCard⟩,
    Finset.mem_filter.mpr ⟨hnI,hnH,selectedPrimeProduct_dvd (hSub.trans Finset.inter_subset_right)⟩⟩

theorem multipleSamples_card_le (L X h d : ℕ) (hd : 0 < d) :
    (multipleSamples L X h d).card ≤ X/d := by
  have he : (Icc 1 (X/d)).card = X/d := by simp
  rw [← he]
  apply Finset.card_le_card_of_injOn (fun n : ℕ => (n-h)/d)
  · intro n hn
    obtain ⟨hnI,hnH,hnD⟩ := Finset.mem_filter.mp hn
    have hN : n ≤ X := (Finset.mem_Icc.mp hnI).2
    have hdiv : d≤ n-h := Nat.le_of_dvd (Nat.sub_pos_of_lt hnH) hnD
    have hlo : 1≤(n-h)/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hdiv)
    have hup := Nat.div_le_div_right ((Nat.sub_le n h).trans hN) (c:=d)
    exact Finset.mem_Icc.mpr ⟨hlo,hup⟩
  · intro n hn n' hn' heq
    obtain ⟨_,hN,hD⟩ := Finset.mem_filter.mp hn
    obtain ⟨_,hN',hD'⟩ := Finset.mem_filter.mp hn'
    have hmul := congrArg (fun y : ℕ => y*d) heq
    rw [Nat.div_mul_cancel hD,Nat.div_mul_cancel hD'] at hmul
    omega

/-- Finite witness-union bound for an arbitrary shifted sample interval.
The endpoint uses actual prime factors and exact quotient floors. -/
theorem shifted_prime_tail_count (P : Finset ℕ) (hP : ∀ p∈P,p.Prime) (L X h a : ℕ) :
    (primeTailSamples P L X h a).card ≤ ∑ S ∈ P.powersetCard a,X/(∏ p ∈ S,p) := by
  let f (S : Finset ℕ) := multipleSamples L X h (∏ p ∈ S,p)
  have hsub : primeTailSamples P L X h a ⊆ (P.powersetCard a).biUnion f := by
    intro n hn
    exact Finset.mem_biUnion.mpr (primeTail_witness hn)
  calc
    _ ≤ ((P.powersetCard a).biUnion f).card := Finset.card_le_card hsub
    _ ≤ ∑ S ∈ P.powersetCard a,(f S).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum (fun S hS => by
      apply multipleSamples_card_le
      apply Finset.prod_pos
      intro p hp
      exact (hP p ((Finset.mem_powersetCard.mp hS).1 hp)).pos)

/-- The same arithmetic bound in rational form before the factorial
symmetric-sum estimate. -/
theorem shifted_prime_tail_reciprocal (P : Finset ℕ) (hP : ∀ p∈P,p.Prime) (L X h a : ℕ) :
    ((primeTailSamples P L X h a).card:ℚ) ≤
      (X:ℚ)*∑ S ∈ P.powersetCard a,∏ p ∈ S,(p:ℚ)⁻¹ := by
  have hn := shifted_prime_tail_count P hP L X h a
  calc
    _ ≤ ((∑ S ∈ P.powersetCard a,X/(∏ p ∈ S,p):ℕ):ℚ) := by exact_mod_cast hn
    _ = ∑ S ∈ P.powersetCard a,((X/(∏ p ∈ S,p):ℕ):ℚ) := Nat.cast_sum _ _
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro S hS
      let d := ∏ p∈S,p
      have hd : 0 < d := Finset.prod_pos (fun p hp => (hP p ((Finset.mem_powersetCard.mp hS).1 hp)).pos)
      have hrd : 0 < (d:ℚ) := by exact_mod_cast hd
      have he : (d:ℚ) = ∏ p ∈ S,(p:ℚ) := by dsimp [d]; exact Nat.cast_prod _ _
      change ((X/d:ℕ):ℚ)≤(X:ℚ)*(∏ p ∈ S,(p:ℚ)⁻¹)
      rw [Finset.prod_inv_distrib,← he,← div_eq_mul_inv]
      apply (le_div_iff₀ hrd).mpr
      exact_mod_cast Nat.div_mul_le_self X d

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyFactorialTail.lean =====
section
namespace PomeranceSarkozy

open Finset
open Classical

variable {A : Type*} [DecidableEq A]

abbrev MarkedSubset (P : Finset A) (a : ℕ) :=
  Σ T : ↥(P.powersetCard (a+1)),↥T.val

abbrev ExtendableSubset (P : Finset A) (a : ℕ) :=
  Σ S : ↥(P.powersetCard a),↥(P \ S.val)

/-- Marking one chosen element and removing it is exactly the same as
choosing a smaller subset and one new element. -/
def markEraseEquiv (P : Finset A) (a : ℕ) : MarkedSubset P a ≃ ExtendableSubset P a where
  toFun q := by
    obtain ⟨T,i⟩ := q
    have hT := Finset.mem_powersetCard.mp T.property
    let S : ↥(P.powersetCard a) := ⟨T.val.erase i.val,Finset.mem_powersetCard.mpr
      ⟨(Finset.erase_subset _ _).trans hT.1,by rw [Finset.card_erase_of_mem i.property,hT.2]; omega⟩⟩
    exact ⟨S,⟨i.val,Finset.mem_sdiff.mpr ⟨hT.1 i.property,Finset.notMem_erase _ _⟩⟩⟩
  invFun q := by
    obtain ⟨S,i⟩ := q
    have hS := Finset.mem_powersetCard.mp S.property
    have hi := Finset.mem_sdiff.mp i.property
    let T : ↥(P.powersetCard (a+1)) := ⟨insert i.val S.val,Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset_iff.mpr ⟨hi.1,hS.1⟩,by rw [Finset.card_insert_of_notMem hi.2,hS.2]⟩⟩
    exact ⟨T,⟨i.val,Finset.mem_insert_self _ _⟩⟩
  left_inv q := by
    rcases q with ⟨T,i⟩
    have h : insert i.val (T.val.erase i.val)=T.val := Finset.insert_erase i.property
    apply Sigma.ext (Subtype.ext h)
    apply (Subtype.heq_iff_coe_eq (by intro x; simp [h])).mpr
    rfl
  right_inv q := by
    rcases q with ⟨S,i⟩
    have h : (insert i.val S.val).erase i.val=S.val :=
      Finset.erase_insert (Finset.mem_sdiff.mp i.property).2
    apply Sigma.ext (Subtype.ext h)
    apply (Subtype.heq_iff_coe_eq (by intro x; simp [h])).mpr
    rfl

def weightedSubsets (P : Finset A) (w : A → ℚ) (a : ℕ) : ℚ :=
  ∑ T ∈ P.powersetCard a,∏ i ∈ T,w i

theorem weightedSubsets_step_identity (P : Finset A) (w : A → ℚ) (a : ℕ) :
    (a+1:ℕ)*weightedSubsets P w (a+1) =
      ∑ S ∈ P.powersetCard a,(∑ i ∈ P\S,w i)*(∏ i ∈ S,w i) := by
  have he := Fintype.sum_equiv (markEraseEquiv P a)
    (fun q : MarkedSubset P a => ∏ i ∈ q.1.val,w i)
    (fun q : ExtendableSubset P a => w q.2.val*(∏ i ∈ q.1.val,w i)) (by
      intro q
      rcases q with ⟨T,i⟩
      change (∏ j ∈ T.val,w j) = w i.val*(∏ j ∈ T.val.erase i.val,w j)
      rw [← Finset.prod_erase_mul _ _ i.property,mul_comm])
  simp only [Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at he
  -- Convert the two outer subtype sums using their underlying finite sets.
  calc
    _ = ∑ T : ↥(P.powersetCard (a+1)), (T.val.card:ℚ)*(∏ i ∈ T.val,w i) := by
      unfold weightedSubsets
      rw [Finset.mul_sum,← Finset.sum_coe_sort (P.powersetCard (a+1))]
      apply Fintype.sum_congr
      intro T
      rw [(Finset.mem_powersetCard.mp T.property).2]
    _ = ∑ S : ↥(P.powersetCard a),∑ i : ↥(P\S.val),w i.val*(∏ j ∈ S.val,w j) := he
    _ = _ := by
      conv_rhs => rw [← Finset.sum_coe_sort (P.powersetCard a)]
      apply Fintype.sum_congr
      intro S
      rw [Finset.sum_mul,← Finset.sum_coe_sort (P \ S.val)]

/-- Elementary symmetric weights have the exact factorial bound used
in the prime-tail and truncated Bonferroni estimates. -/
theorem weightedSubsets_factorial_le (P : Finset A) (w : A → ℚ)
    (hw : ∀ i∈P,0≤ w i) (a : ℕ) :
    (a.factorial:ℚ)*weightedSubsets P w a ≤ (∑ i ∈ P,w i)^a := by
  induction a with
  | zero => simp [weightedSubsets]
  | succ a ih =>
    have hstep : (a+1:ℕ)*weightedSubsets P w (a+1) ≤
        (∑ i∈P,w i)*weightedSubsets P w a := by
      rw [weightedSubsets_step_identity,weightedSubsets,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro S hS
      have hp : 0≤∏ i∈S,w i :=
        Finset.prod_nonneg (fun i hi => hw i ((Finset.mem_powersetCard.mp hS).1 hi))
      apply mul_le_mul_of_nonneg_right _ hp
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun i hi _ => hw i hi)
    have hμ : 0≤∑ i∈P,w i := Finset.sum_nonneg hw
    rw [Nat.factorial_succ,Nat.cast_mul, mul_comm ((a+1:ℕ):ℚ),mul_assoc,pow_succ']
    calc
      _ ≤ (a.factorial:ℚ)*((∑ i∈P,w i)*weightedSubsets P w a) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (∑ i∈P,w i)*((a.factorial:ℚ)*weightedSubsets P w a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ih hμ

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyTailProbability.lean =====
section
namespace PomeranceSarkozy

def reciprocalPrimeMass (P : Finset ℕ) : ℚ :=
  ∑ p ∈ P,(p:ℚ)⁻¹

def arithmeticTailProbability (P : Finset ℕ) (L X h a : ℕ) : ℚ :=
  ((primeTailSamples P L X h a).card:ℚ)/((Finset.Icc L X).card:ℚ)

theorem primeTail_factorial_count (P : Finset ℕ) (hP : ∀ p∈P,p.Prime) (L X h a : ℕ) :
    ((primeTailSamples P L X h a).card:ℚ) ≤
      (X:ℚ)*(reciprocalPrimeMass P)^a/(a.factorial:ℚ) := by
  have h₀ := shifted_prime_tail_reciprocal P hP L X h a
  have h₁ := weightedSubsets_factorial_le P (fun p : ℕ => (p:ℚ)⁻¹)
    (fun p _ => by positivity) a
  have hp : (0:ℚ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  have h₂ : weightedSubsets P (fun p : ℕ => (p:ℚ)⁻¹) a ≤ (reciprocalPrimeMass P)^a/a.factorial :=
    (le_div_iff₀ hp).mpr (by simpa [mul_comm,reciprocalPrimeMass] using h₁)
  rw [mul_div_assoc]
  exact h₀.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))

/-- Exact finite instance of the factorial probability bound in equation (2).
The same result covers all arithmetic shifts and every allowed prime set. -/
theorem primeTail_probability_le_two_factorial (P : Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (L X h a : ℕ) (hN : 0 < (Finset.Icc L X).card)
    (hHalf : X≤2*(Finset.Icc L X).card) :
    arithmeticTailProbability P L X h a ≤ 2*(reciprocalPrimeMass P)^a/(a.factorial:ℚ) := by
  let N : ℚ := (Finset.Icc L X).card
  let b : ℚ := (reciprocalPrimeMass P)^a/(a.factorial:ℚ)
  have hNp : 0 < N := by
    change (0:ℚ) < ((Finset.Icc L X).card:ℚ)
    exact_mod_cast hN
  have hb : 0≤ b := by unfold b reciprocalPrimeMass; positivity
  have hX : (X:ℚ)≤2*N := by dsimp [N]; exact_mod_cast hHalf
  have hEV := primeTail_factorial_count P hP L X h a
  have hEV' : ((primeTailSamples P L X h a).card:ℚ) ≤ (X:ℚ)*b := by
    simpa only [b,mul_div_assoc] using hEV
  unfold arithmeticTailProbability
  rw [mul_div_assoc]
  change ((primeTailSamples P L X h a).card:ℚ)/N ≤ 2*b
  apply (div_le_iff₀ hNp).mpr
  calc
    _ ≤ (X:ℚ)*b := hEV'
    _ ≤ (2*N)*b := mul_le_mul_of_nonneg_right hX hb
    _ = _ := by ring

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyResidueWindow.lean =====
section
namespace PomeranceSarkozy

open Finset

def residueWindow (L N d : ℕ) (r : ZMod d) : Finset ℕ :=
  (range N).filter fun j => ((L+j:ℕ):ZMod d)=r

def residueOffset (L d : ℕ) (r : ZMod d) : ℕ :=
  (r-(L:ZMod d)).val

theorem residue_shift_eq_mod {L j d : ℕ} [NeZero d] (r : ZMod d) :
    ((L+j:ℕ):ZMod d)=r ↔ j%d=residueOffset L d r := by
  let k := residueOffset L d r
  have hk : k < d := ZMod.val_lt _
  have he : (k:ZMod d)=r-(L:ZMod d) := ZMod.natCast_zmod_val _
  calc
    _ ↔ (j:ZMod d)=r-(L:ZMod d) := by rw [Nat.cast_add,eq_sub_iff_add_eq,add_comm (L:ZMod d)]
    _ ↔ (j:ZMod d)=(k:ZMod d) := by rw [he]
    _ ↔ _ := by rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hk]

theorem block_index_lt_iff (d N k b : ℕ) (hd : 0 < d) (hk : k < d) :
    b*d+k < N ↔ b < N/d+(if k < N%d then 1 else 0) := by
  have hN : N=N/d*d+N%d := by
    simpa only [Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div N d).symm
  have hr := Nat.mod_lt N hd
  rcases lt_trichotomy b (N/d) with h|h|h
  · have hh : (b+1)*d≤(N/d)*d := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,one_mul] at hh
    constructor
    · intro _
      omega
    · intro _
      omega
  · subst b
    by_cases hkt : k < N%d <;> simp [hkt] <;> omega
  · have hh : (N/d+1)*d≤ b*d := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,one_mul] at hh
    constructor
    · intro hh'
      omega
    · intro hh'
      by_cases hkt : k < N%d <;> simp [hkt] at hh' <;> omega

theorem residueWindow_card {L N d : ℕ} [NeZero d] (r : ZMod d) :
    (residueWindow L N d r).card =
      N/d + if residueOffset L d r < N%d then 1 else 0 := by
  let k := residueOffset L d r
  have hk : k < d := ZMod.val_lt _
  have hd : 0 < d := NeZero.pos d
  let q := N/d + if k < N%d then 1 else 0
  have he : residueWindow L N d r =
      (Finset.range q).image (fun b => b*d+k) := by
    ext j
    simp only [residueWindow,Finset.mem_filter,Finset.mem_range,Finset.mem_image,residue_shift_eq_mod]
    constructor
    · rintro ⟨hj,hm⟩
      have hm' : j%d=k := hm
      have hj' : j=j/d*d+k := by
        simpa only [hm',Nat.mul_comm,Nat.add_comm] using (Nat.mod_add_div j d).symm
      refine ⟨j/d,?_,hj'.symm⟩
      exact (block_index_lt_iff d N k (j/d) hd hk).mp (lt_of_eq_of_lt hj'.symm hj)
    · rintro ⟨b,hb,rfl⟩
      refine ⟨(block_index_lt_iff d N k b hd hk).mpr hb,?_⟩
      change (b*d+k)%d=k
      simp [Nat.add_mod,Nat.mod_eq_of_lt hk]
  rw [he,Finset.card_image_of_injective,Finset.card_range]
  intro a b hab
  exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_right_cancel hab)

/-- A consecutive interval's actual residue frequency differs by at
most one sample from the uniform frequency. -/
theorem residueWindow_count_error {L N d : ℕ} [NeZero d] (r : ZMod d) :
    |((residueWindow L N d r).card:ℚ)-(N:ℚ)/d| ≤ 1 := by
  have hp : (0:ℚ) < d := by exact_mod_cast (NeZero.pos d)
  have hsplit : (N:ℚ)=(N/d:ℕ)*(d:ℚ)+(N%d:ℕ) := by
    have hh : N=N/d*d+N%d := by
      simpa only [Nat.mul_comm,Nat.add_comm] using (Nat.mod_add_div N d).symm
    exact_mod_cast hh
  have he : (N:ℚ)/(d:ℚ)=(N/d:ℕ)+((N%d:ℕ):ℚ)/(d:ℚ) := by
    rw [hsplit]
    field_simp
  have hlow : (0:ℚ)≤((N%d:ℕ):ℚ)/(d:ℚ) := by positivity
  have hhigh : ((N%d:ℕ):ℚ)/(d:ℚ)≤1 :=
    (div_le_iff₀ hp).mpr (by simp only [one_mul]; exact_mod_cast (Nat.mod_lt N (NeZero.pos d)).le)
  rw [residueWindow_card,he,Nat.cast_add]
  split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyPrimeCRT.lean =====
section
namespace PomeranceSarkozy

open Finset
open Classical
open scoped Function

abbrev Incidence := ℕ×ℕ

def compatible (S : Finset Incidence) : Prop :=
  ∀ e∈S,∀ f∈S,e.2=f.2 → e=f

def incidenceModulus (S : Finset Incidence) : ℕ := ∏ e ∈ S,e.2

def incidenceWindow (L N : ℕ) (S : Finset Incidence) : Finset ℕ :=
  (range N).filter fun j => ∀ e∈S,e.2 ∣ L+j-e.1

theorem modEq_incidenceModulus_iff (S : Finset Incidence)
    (hP : ∀ e∈S,e.2.Prime) (hc : compatible S) (a b : ℕ) :
    a ≡ b [MOD incidenceModulus S] ↔ ∀ e∈S,a ≡ b [MOD e.2] := by
  have hco : S.toList.Pairwise (Nat.Coprime on Prod.snd) := by
    apply S.nodup_toList.pairwise_of_forall_ne
    intro e he f hf hef
    rw [Finset.mem_toList] at he hf
    exact (Nat.coprime_primes (hP e he) (hP f hf)).mpr (fun h => hef (hc e he f hf h))
  simpa [incidenceModulus] using (Nat.modEq_list_map_prod_iff (a:=a) (b:=b) hco)

theorem incidenceWindow_incompatible (L N : ℕ) (S : Finset Incidence)
    (hsmall : ∀ e∈S,e.1 < e.2) (hstart : ∀ e∈S,e.1≤ L)
    (hn : ¬ compatible S) :
    incidenceWindow L N S = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨hJ,hJdiv⟩ := Finset.mem_filter.mp hj
  apply hn
  intro e he f hf h
  have hc₁ : e.1 ≡ L+j [MOD e.2] :=
    (Nat.modEq_iff_dvd' ((hstart e he).trans (Nat.le_add_right _ _))).mpr (hJdiv e he)
  have hc₂ : f.1 ≡ L+j [MOD f.2] :=
    (Nat.modEq_iff_dvd' ((hstart f hf).trans (Nat.le_add_right _ _))).mpr (hJdiv f hf)
  rw [← h] at hc₂
  have heq := hc₁.trans hc₂.symm
  unfold Nat.ModEq at heq
  rw [Nat.mod_eq_of_lt (hsmall e he),Nat.mod_eq_of_lt (h ▸ hsmall f hf)] at heq
  exact Prod.ext heq h

noncomputable def incidenceResidue (S : Finset Incidence)
    (hP : ∀ e∈S,e.2.Prime) (hc : compatible S) :
    {r : ℕ // ∀ e∈S,r ≡ e.1 [MOD e.2]} :=
  Nat.chineseRemainderOfFinset Prod.fst Prod.snd S
    (fun e he => (hP e he).ne_zero)
    (fun e he f hf hef => (Nat.coprime_primes (hP e he) (hP f hf)).mpr
      (fun h => hef (hc e he f hf h)))

theorem incidenceWindow_eq_residueWindow (L N : ℕ) (S : Finset Incidence)
    (hP : ∀ e∈S,e.2.Prime) (hc : compatible S) (hstart : ∀ e∈S,e.1≤ L) :
    incidenceWindow L N S =
      residueWindow L N (incidenceModulus S) ((incidenceResidue S hP hc).val:ZMod (incidenceModulus S)) := by
  ext j
  simp only [incidenceWindow,residueWindow,Finset.mem_filter,and_congr_right_iff]
  intro _
  rw [ZMod.natCast_eq_natCast_iff,modEq_incidenceModulus_iff S hP hc]
  constructor
  · intro hd e he
    have hh : e.1≡ L+j [MOD e.2] :=
      (Nat.modEq_iff_dvd' ((hstart e he).trans (Nat.le_add_right _ _))).mpr (hd e he)
    exact hh.symm.trans ((incidenceResidue S hP hc).property e he).symm
  · intro hr e he
    have hh := ((incidenceResidue S hP hc).property e he).symm.trans (hr e he).symm
    exact (Nat.modEq_iff_dvd' ((hstart e he).trans (Nat.le_add_right _ _))).mp hh

theorem incidenceWindow_count_error (L N : ℕ) (S : Finset Incidence)
    (hP : ∀ e∈S,e.2.Prime) (hc : compatible S) (hstart : ∀ e∈S,e.1≤ L) :
    |((incidenceWindow L N S).card:ℚ)-(N:ℚ)/(incidenceModulus S:ℚ)| ≤ 1 := by
  have hd : 0 < incidenceModulus S := Finset.prod_pos (fun e he => (hP e he).pos)
  let inst : NeZero (incidenceModulus S) := ⟨hd.ne'⟩
  rw [incidenceWindow_eq_residueWindow L N S hP hc hstart]
  exact @residueWindow_count_error L N (incidenceModulus S) inst _

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyIndependentResidues.lean =====
section
namespace PomeranceSarkozy

open Finset
open Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i,Fintype (Ω i)]

abbrev FixedCoordinates (S : Finset ι) (r : ∀ i,Ω i) :=
  {x : ∀ i,Ω i // ∀ i∈S,x i=r i}

noncomputable instance (S : Finset ι) (r : ∀ i,Ω i) : Fintype (FixedCoordinates S r) := by
  classical
  exact Subtype.fintype _

noncomputable def fixedCoordinatesEquiv (S : Finset ι) (r : ∀ i,Ω i) :
    FixedCoordinates S r ≃ (∀ i,{x : Ω i // i∈S → x=r i}) where
  toFun x i := ⟨x.val i,x.property i⟩
  invFun x := ⟨fun i => (x i).val,fun i hi => (x i).property hi⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fixedCoordinates_card (S : Finset ι) (r : ∀ i,Ω i) :
    Fintype.card (FixedCoordinates S r) = ∏ i : ι, if i∈S then 1 else Fintype.card (Ω i) := by
  rw [Fintype.card_congr (fixedCoordinatesEquiv S r),Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i∈S
  · let u : Unique {x : Ω i // i∈S → x=r i} :=
      ⟨⟨⟨r i,fun _ => rfl⟩⟩,fun x => Subtype.ext (x.property hi)⟩
    rw [if_pos hi]
    exact @Fintype.card_unique _ u _
  · rw [if_neg hi]
    exact Fintype.card_congr
      ⟨Subtype.val,fun x => ⟨x,fun h => (hi h).elim⟩,fun _ => rfl,fun _ => rfl⟩

/-- Literal uniform-product probability of any selection of independent
coordinates taking prescribed values. -/
theorem fixedCoordinates_probability (S : Finset ι) (r : ∀ i,Ω i)
    (h : ∀ i,0 < Fintype.card (Ω i)) :
    (Fintype.card (FixedCoordinates S r):ℚ)/(Fintype.card (∀ i,Ω i):ℚ) =
      ∏ i ∈ S,((Fintype.card (Ω i):ℚ))⁻¹ := by
  rw [fixedCoordinates_card,Fintype.card_pi,Nat.cast_prod,Nat.cast_prod,
    ← Finset.prod_div_distrib]
  have hS : (Finset.univ : Finset ι).filter (fun i => i∈S)=S := by ext i; simp
  conv_rhs => rw [← hS,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i∈S
  · simp [hi,one_div]
  · have hc : (Fintype.card (Ω i):ℚ)≠0 := by exact_mod_cast (h i).ne'
    simp [hi,hc]

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyModelIncidence.lean =====
section
namespace PomeranceSarkozy

open Finset
open Classical

def independentIncidence {P : Finset ℕ} (r : ∀ p : ↥P,Fin p.val) (e : Incidence) :=
  ∃ hp : e.2∈P,(r ⟨e.2,hp⟩).val=e.1

abbrev IndependentIncidenceEvent (P : Finset ℕ) (S : Finset Incidence) :=
  {r : ∀ p : ↥P,Fin p.val // ∀ e∈S,independentIncidence r e}

noncomputable instance (P : Finset ℕ) (S : Finset Incidence) :
    Fintype (IndependentIncidenceEvent P S) := by classical exact Subtype.fintype _

def prescribedPrimes (P : Finset ℕ) (S : Finset Incidence) : Finset ↥P :=
  Finset.univ.filter fun p => ∃ e∈S,e.2=p.val

theorem mem_prescribedPrimes (P : Finset ℕ) (S : Finset Incidence) (p : ↥P) :
    p∈prescribedPrimes P S ↔ ∃ e∈S,e.2=p.val := by simp [prescribedPrimes]

noncomputable def prescribedResidues (P : Finset ℕ) (S : Finset Incidence)
    (hP : ∀ p∈P,p.Prime) (hsmall : ∀ e∈S,e.1 < e.2) (p : ↥P) : Fin p.val :=
  if h : ∃ e∈S,e.2=p.val then
    ⟨h.choose.1,lt_of_lt_of_eq (hsmall _ h.choose_spec.1) h.choose_spec.2⟩
  else ⟨0,(hP _ p.property).pos⟩

theorem prescribedResidues_val_of_mem (P : Finset ℕ) (S : Finset Incidence)
    (hP : ∀ p∈P,p.Prime) (hsmall : ∀ e∈S,e.1 < e.2) (hc : compatible S)
    (p : ↥P) (e : Incidence) (he : e∈S) (hp : e.2=p.val) :
    (prescribedResidues P S hP hsmall p).val=e.1 := by
  have h : ∃ f∈S,f.2=p.val := ⟨e,he,hp⟩
  unfold prescribedResidues
  rw [dif_pos h]
  exact congrArg Prod.fst (hc _ h.choose_spec.1 e he (h.choose_spec.2.trans hp.symm))

noncomputable def incidenceModelEquiv (P : Finset ℕ) (S : Finset Incidence)
    (hP : ∀ p∈P,p.Prime) (hsub : ∀ e∈S,e.2∈P)
    (hsmall : ∀ e∈S,e.1 < e.2) (hc : compatible S) :
    IndependentIncidenceEvent P S ≃
      FixedCoordinates (prescribedPrimes P S) (prescribedResidues P S hP hsmall) where
  toFun r := ⟨r.val,by
    intro p hp
    obtain ⟨e,he,hv⟩ := (mem_prescribedPrimes P S p).mp hp
    obtain ⟨heP,hr⟩ := r.property e he
    have hpe : (⟨e.2,heP⟩ : ↥P)=p := Subtype.ext hv
    apply Fin.ext
    rw [prescribedResidues_val_of_mem P S hP hsmall hc p e he hv]
    exact congrArg (fun j : ↥P => (r.val j).val) hpe |>.symm.trans hr⟩
  invFun r := ⟨r.val,by
    intro e he
    let p : ↥P := ⟨e.2,hsub e he⟩
    refine ⟨p.property,?_⟩
    have hp := (mem_prescribedPrimes P S p).mpr ⟨e,he,rfl⟩
    have hr := r.property p hp
    exact (congrArg Fin.val hr).trans (prescribedResidues_val_of_mem P S hP hsmall hc p e he rfl)⟩
  left_inv _ := rfl
  right_inv _ := rfl

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyIncidenceProbabilities.lean =====
section
namespace PomeranceSarkozy

open Finset
open Classical

noncomputable def independentIncidenceProbability (P : Finset ℕ) (S : Finset Incidence) : ℚ :=
  (Fintype.card (IndependentIncidenceEvent P S):ℚ) /
    (Fintype.card (∀ p : ↥P,Fin p.val):ℚ)

def arithmeticIncidenceProbability (L N : ℕ) (S : Finset Incidence) : ℚ :=
  ((incidenceWindow L N S).card:ℚ)/N

theorem independentIncidenceProbability_of_compatible (P : Finset ℕ) (S : Finset Incidence)
    (hP : ∀ p∈P,p.Prime) (hsub : ∀ e∈S,e.2∈P)
    (hsmall : ∀ e∈S,e.1 < e.2) (hc : compatible S) :
    independentIncidenceProbability P S = ((incidenceModulus S:ℕ):ℚ)⁻¹ := by
  unfold independentIncidenceProbability
  rw [Fintype.card_congr (incidenceModelEquiv P S hP hsub hsmall hc),
    fixedCoordinates_probability _ _ (fun p => by rw [Fintype.card_fin]; exact (hP _ p.property).pos)]
  simp only [Fintype.card_fin]
  have he :
      (∏ e ∈ S,(e.2:ℚ)⁻¹) = ∏ p ∈ prescribedPrimes P S,(p.val:ℚ)⁻¹ := by
    apply Finset.prod_bij (fun e he => (⟨e.2,hsub e he⟩ : ↥P))
    · intro e he
      exact (mem_prescribedPrimes P S _).mpr ⟨e,he,rfl⟩
    · intro e he f hf hef
      exact hc e he f hf (congrArg Subtype.val hef)
    · intro p hp
      obtain ⟨e,he,h⟩ := (mem_prescribedPrimes P S p).mp hp
      exact ⟨e,he,Subtype.ext h⟩
    · intro e _
      rfl
  rw [← he,Finset.prod_inv_distrib]
  simp [incidenceModulus,Nat.cast_prod]

theorem independentIncidenceProbability_of_incompatible (P : Finset ℕ) (S : Finset Incidence)
    (hn : ¬compatible S) :
    independentIncidenceProbability P S=0 := by
  have him : IsEmpty (IndependentIncidenceEvent P S) := ⟨fun r => by
    apply hn
    intro e he f hf h
    obtain ⟨heP,heq⟩ := r.property e he
    obtain ⟨hfP,hfq⟩ := r.property f hf
    have hv := congrArg (fun p : ↥P => (r.val p).val) (show (⟨e.2,heP⟩ : ↥P)=⟨f.2,hfP⟩ from Subtype.ext h)
    exact Prod.ext (heq.symm.trans (hv.trans hfq)) h⟩
  unfold independentIncidenceProbability
  rw [Fintype.card_eq_zero_iff.mpr him]
  simp

/-- Exact arithmetic-to-independent model discrepancy for each
inclusion probability, uniformly over compatible or incompatible
incidence subsets. This is the finite CRT estimate in equation (5). -/
theorem incidence_inclusion_discrepancy (P : Finset ℕ) (S : Finset Incidence) (L N : ℕ)
    (hN : 0 < N) (hP : ∀ p∈P,p.Prime) (hsub : ∀ e∈S,e.2∈P)
    (hsmall : ∀ e∈S,e.1 < e.2) (hstart : ∀ e∈S,e.1≤ L) :
    |arithmeticIncidenceProbability L N S - independentIncidenceProbability P S| ≤ 1/(N:ℚ) := by
  by_cases hc : compatible S
  · rw [independentIncidenceProbability_of_compatible P S hP hsub hsmall hc]
    have hp e he := hP e.2 (hsub e he)
    have hq : (0:ℚ) < (N:ℚ) := by exact_mod_cast hN
    have hq0 : (N:ℚ) ≠ 0 := ne_of_gt hq
    have he : ((incidenceModulus S:ℕ):ℚ)⁻¹ =
        ((N:ℚ)/(incidenceModulus S:ℚ))/(N:ℚ) := by
      field_simp
    unfold arithmeticIncidenceProbability
    rw [he,← sub_div,abs_div,abs_of_pos hq]
    exact div_le_div_of_nonneg_right (incidenceWindow_count_error L N S hp hc hstart) hq.le
  · rw [independentIncidenceProbability_of_incompatible P S hc,arithmeticIncidenceProbability,
      incidenceWindow_incompatible L N S hsmall hstart hc]
    simp

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyObservationLaws.lean =====
section
namespace PomeranceSarkozy

open Finset
open Classical

variable {A Ω : Type*} [DecidableEq A] [Fintype Ω]

noncomputable def observationLaw (o : Ω→Finset A) (S : Finset A) : ℚ :=
  ((Finset.univ.filter fun i => o i=S).card:ℚ)/(Fintype.card Ω:ℚ)

theorem observationLaw_nonneg (o : Ω→Finset A) (S : Finset A) :
    0≤ observationLaw o S := by unfold observationLaw; positivity

theorem observationLaw_inclusion (I : Finset A) (o : Ω→Finset A) (ho : ∀ i,o i⊆I)
    (T : Finset A) :
    lawInclusion I (observationLaw o) T =
      ((Finset.univ.filter fun i => T⊆o i).card:ℚ)/(Fintype.card Ω:ℚ) := by
  unfold lawInclusion observationLaw
  let f (i : Ω) : ℚ := if T⊆o i then 1 else 0
  have hh (B : Finset A) :
      (if T⊆B then ((Finset.univ.filter fun i => o i=B).card:ℚ)/(Fintype.card Ω:ℚ) else 0) =
        (∑ i : Ω with o i=B,f i)/(Fintype.card Ω:ℚ) := by
    by_cases hT : T⊆B
    · rw [if_pos hT]
      have he : (∑ i : Ω with o i=B,f i) = ((Finset.univ.filter fun i => o i=B).card:ℚ) := by
        rw [Finset.card_eq_sum_ones,Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro i hi
        simp [f,(Finset.mem_filter.mp hi).2,hT]
      rw [he]
    · rw [if_neg hT]
      have he : (∑ i : Ω with o i=B,f i)=0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp [f,(Finset.mem_filter.mp hi).2,hT]
      rw [he,zero_div]
  simp_rw [hh,div_eq_mul_inv]
  rw [← Finset.sum_mul,Finset.sum_fiberwise_of_maps_to
    (g:=o) (fun i _ => Finset.mem_powerset.mpr (ho i)) f]
  congr 1
  unfold f
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_one]

def arithmeticObservation (I : Finset Incidence) (L : ℕ) {N : ℕ} (j : Fin N) : Finset Incidence :=
  I.filter fun e => e.2 ∣ L+j.val-e.1

-- Actual independent residue choices use one coordinate per prime.
noncomputable def modelObservation (I : Finset Incidence) {P : Finset ℕ}
    (r : ∀ p : ↥P,Fin p.val) : Finset Incidence :=
  I.filter (independentIncidence r)

theorem arithmetic_observation_inclusion (I : Finset Incidence) (L N : ℕ)
    {T : Finset Incidence} (hT : T⊆I) :
    lawInclusion I (observationLaw (arithmeticObservation I L (N:=N))) T =
      arithmeticIncidenceProbability L N T := by
  rw [observationLaw_inclusion I (arithmeticObservation I L (N:=N))
    (fun _ => Finset.filter_subset _ _) T]
  have he :
      ((Finset.univ : Finset (Fin N)).filter fun i => T⊆arithmeticObservation I L i).map Fin.valEmbedding =
        incidenceWindow L N T := by
    ext n
    simp only [Finset.mem_map,incidenceWindow,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_range,Fin.valEmbedding_apply]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i.isLt,fun e he => (Finset.mem_filter.mp (hi he)).2⟩
    · rintro ⟨hi,hd⟩
      exact ⟨⟨n,hi⟩,fun e he => Finset.mem_filter.mpr ⟨hT he,hd e he⟩,rfl⟩
  unfold arithmeticIncidenceProbability
  rw [Fintype.card_fin,← he,Finset.card_map]

theorem model_observation_inclusion (I : Finset Incidence) (P : Finset ℕ)
    {T : Finset Incidence} (hT : T⊆I) :
    lawInclusion I (observationLaw (modelObservation I (P:=P))) T =
      independentIncidenceProbability P T := by
  rw [observationLaw_inclusion I (modelObservation I (P:=P))
    (fun _ => Finset.filter_subset _ _) T]
  unfold independentIncidenceProbability
  congr 1
  apply congrArg (fun n : ℕ => (n:ℚ))
  rw [← Fintype.card_subtype]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro r
  constructor
  · intro h e he
    exact (Finset.mem_filter.mp (h he)).2
  · intro hd e he
    exact Finset.mem_filter.mpr ⟨hT he,hd e he⟩

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyPrimeObservation.lean =====
section
namespace PomeranceSarkozy

open Finset
open scoped BigOperators

variable {A : Type*} [DecidableEq A]

def primeObservation {p : ℕ} (I : Finset A) (f : A→Fin p) (r : Fin p) : Finset A :=
  I.filter fun x => f x=r

omit [DecidableEq A] in
theorem primeObservation_card_le_one {p : ℕ} (I : Finset A) (f : A→Fin p)
    (hinj : Set.InjOn f (↑I : Set A)) (r : Fin p) :
    (primeObservation I f r).card≤1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨haI,haF⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbI,hbF⟩ := Finset.mem_filter.mp hb
  exact hinj haI hbI (haF.trans hbF.symm)

omit [DecidableEq A] in
theorem primeObservation_singleton {p : ℕ} (I : Finset A) (f : A→Fin p)
    (hinj : Set.InjOn f (↑I : Set A)) {x : A} (hx : x∈I) (r : Fin p) :
    primeObservation I f r={x} ↔ r=f x := by
  constructor
  · intro h
    have hm : x ∈ primeObservation I f r := by rw [h]; simp
    exact (Finset.mem_filter.mp hm).2.symm
  · intro h
    ext y
    rw [Finset.mem_singleton]
    constructor
    · intro hy
      exact hinj (Finset.mem_filter.mp hy).1 hx ((Finset.mem_filter.mp hy).2.trans h)
    · rintro rfl
      exact Finset.mem_filter.mpr ⟨hx,h.symm⟩

theorem prime_observation_law {p : ℕ} (hp : 0< p) (I : Finset A) (f : A→Fin p)
    (hinj : Set.InjOn f (↑I : Set A)) {S : Finset A} (hS : S⊆I) :
    observationLaw (primeObservation I f) S=categoricalAtoms I.card (1/(p:ℚ)) S := by
  classical
  have hp' : (p:ℚ)≠0 := by exact_mod_cast hp.ne'
  unfold observationLaw categoricalAtoms
  by_cases h₀ : S.card=0
  · rw [if_pos h₀,Finset.card_eq_zero.mp h₀,Fintype.card_fin]
    have hfilter : (Finset.univ.filter fun r : Fin p => primeObservation I f r=∅)
        = Finset.univ \ I.image f := by
      ext r
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,Finset.mem_image]
      constructor
      · intro he h
        obtain ⟨x,hx,hf⟩ := h
        have hm : x∈primeObservation I f r := Finset.mem_filter.mpr ⟨hx,hf⟩
        rw [he] at hm
        exact Finset.notMem_empty x hm
      · intro hn
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hn ⟨x,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
    have himage : (I.image f).card = I.card := Finset.card_image_of_injOn hinj
    have hIp : I.card ≤ p := by
      rw [← himage]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin p)
    rw [hfilter,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      himage,Nat.cast_sub hIp]
    field_simp
  · rw [if_neg h₀]
    by_cases h₁ : S.card=1
    · rw [if_pos h₁]
      obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp h₁
      have hx : x∈I := hS (Finset.mem_singleton_self x)
      have he : ((Finset.univ : Finset (Fin p)).filter fun r => primeObservation I f r={x}) =
          {f x} := by ext r; simp [primeObservation_singleton I f hinj hx]
      rw [he]
      simp
    · rw [if_neg h₁]
      have hfilter : (Finset.univ.filter fun r : Fin p => primeObservation I f r=S)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro r hr
        have he := (Finset.mem_filter.mp hr).2
        have hl := primeObservation_card_le_one I f hinj r
        rw [he] at hl
        omega
      simp [hfilter]

theorem prime_observation_bernoulli_l1 {p : ℕ} (hp : 0< p) (I : Finset A) (f : A→Fin p)
    (hinj : Set.InjOn f (↑I : Set A)) :
    (∑ S ∈ I.powerset, |observationLaw (primeObservation I f) S-
      bernoulliAtoms I.card (1/(p:ℚ)) S|) ≤
      2*(I.card:ℚ)*((I.card-1:ℕ):ℚ)*(1/(p:ℚ))^2 := by
  have he (S : Finset A) (hS : S∈I.powerset) :
      |observationLaw (primeObservation I f) S-bernoulliAtoms I.card (1/(p:ℚ)) S| =
      |categoricalAtoms I.card (1/(p:ℚ)) S-bernoulliAtoms I.card (1/(p:ℚ)) S| := by
    rw [prime_observation_law hp I f hinj (Finset.mem_powerset.mp hS)]
  rw [Finset.sum_congr rfl he]
  apply categorical_bernoulli_l1 I _ (by positivity)
  exact div_le_one_of_le₀ (by exact_mod_cast hp) (by positivity)

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyProductVariation.lean =====
section
namespace PomeranceSarkozy

open Finset
open scoped BigOperators

variable {A B : Type*} [Fintype A] [Fintype B]

def finiteLawL1 (p q : A → ℚ) : ℚ := ∑ a, |p a-q a|

/-- Total mass of a product of finite weights. -/
theorem pairWeight_sum (p : A→ℚ) (q : B→ℚ) :
    (∑ z : A×B,p z.1*q z.2) = (∑ a,p a)*(∑ b,q b) := by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  simp_rw [Finset.mul_sum]

/-- The two-coordinate product cost is bounded by the sum of the
coordinate costs for nonnegative normalized finite laws. -/
theorem product_finiteLawL1_le (p p' : A→ℚ) (q q' : B→ℚ)
    (hp' : ∀ a,0≤ p' a) (hq : ∀ b,0≤ q b)
    (hp'₁ : (∑ a,p' a)=1) (hq₁ : (∑ b,q b)=1) :
    finiteLawL1 (fun z : A×B => p z.1*q z.2) (fun z => p' z.1*q' z.2)
      ≤ finiteLawL1 p p'+finiteLawL1 q q' := by
  unfold finiteLawL1
  calc
    _ ≤ ∑ z : A×B,(|p z.1-p' z.1| *q z.2+p' z.1*|q z.2-q' z.2|) := by
      apply Finset.sum_le_sum
      intro z _
      have he : p z.1*q z.2-p' z.1*q' z.2 =
          (p z.1-p' z.1)*q z.2+p' z.1*(q z.2-q' z.2) := by ring
      rw [he]
      exact (abs_add_le _ _).trans_eq (by
        rw [abs_mul,abs_mul,abs_of_nonneg (hq _),abs_of_nonneg (hp' _)])
    _ = _ := by rw [Finset.sum_add_distrib,pairWeight_sum (fun a => |p a-p' a|) q,
      pairWeight_sum p' (fun b => |q b-q' b|),hq₁,hp'₁,mul_one,one_mul]

noncomputable def pushFiniteLaw (f : A→B) (p : A→ℚ) (b : B) : ℚ :=
  open Classical in ∑ a : A with f a=b,p a

/-- Mapping observations to a statistic cannot increase their L1 distance. -/
theorem push_finiteLawL1_le (f : A→B) (p q : A→ℚ) :
    finiteLawL1 (pushFiniteLaw f p) (pushFiniteLaw f q) ≤ finiteLawL1 p q := by
  classical
  unfold finiteLawL1 pushFiniteLaw
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b : B, ∑ a : A with f a=b, |p a-q a| := by
      exact Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
    _ = _ := Finset.sum_fiberwise Finset.univ f _

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyManyProduct.lean =====
section
namespace PomeranceSarkozy

open Finset
open scoped BigOperators

variable {A : Type*} [Fintype A]

def tupleWeight {n : ℕ} (p : Fin n→A→ℚ) (a : Fin n→A) : ℚ :=
  ∏ i,p i (a i)

def tupleCons {n : ℕ} : A × (Fin n→A) ≃ (Fin (n+1)→A) :=
  Fin.consEquiv (fun _ => A)

omit [Fintype A] in
theorem tupleWeight_cons {n : ℕ} (p : Fin (n+1)→A→ℚ) (z : A × (Fin n→A)) :
    tupleWeight p (tupleCons z) =
      p 0 z.1*tupleWeight (fun i => p i.succ) z.2 := by
  unfold tupleWeight
  rw [Fin.prod_univ_succ]
  simp [tupleCons]

omit [Fintype A] in
theorem tupleWeight_nonneg {n : ℕ} (p : Fin n→A→ℚ) (hp : ∀ i a,0≤ p i a) :
    ∀ a,0≤ tupleWeight p a :=
  fun _ => Finset.prod_nonneg (fun _ _ => hp _ _)

theorem tupleWeight_sum {n : ℕ} (p : Fin n→A→ℚ)
    (hp : ∀ i,(∑ a,p i a)=1) : (∑ a,tupleWeight p a)=1 := by
  classical
  induction n with
  | zero =>
    let _ : Unique (Fin 0→A) :=
      { default := Fin.elim0
        uniq := fun a => funext fun i => Fin.elim0 i }
    simp [tupleWeight]
  | succ n ih =>
    trans ∑ z : A×(Fin n→A),p 0 z.1*tupleWeight (fun i => p i.succ) z.2
    · exact (Fintype.sum_equiv tupleCons _ _ (fun z => (tupleWeight_cons p z).symm)).symm
    · rw [pairWeight_sum (p 0) (tupleWeight (fun i => p i.succ)),hp,
        ih (fun i=>p i.succ) (fun i=>hp i.succ),mul_one]

theorem tupleWeight_l1_le {n : ℕ} (p q : Fin n→A→ℚ)
    (hp : ∀ i a,0≤ p i a) (hq : ∀ i a,0≤ q i a)
    (hp₁ : ∀ i,(∑ a,p i a)=1) (hq₁ : ∀ i,(∑ a,q i a)=1) :
    finiteLawL1 (tupleWeight p) (tupleWeight q)≤∑ i,finiteLawL1 (p i) (q i) := by
  classical
  induction n with
  | zero => simp [finiteLawL1,tupleWeight]
  | succ n ih =>
    let pTail := fun i : Fin n => p i.succ
    let qTail := fun i : Fin n => q i.succ
    calc
      _ = finiteLawL1 (fun z : A×(Fin n→A) => p 0 z.1*tupleWeight pTail z.2)
            (fun z => q 0 z.1*tupleWeight qTail z.2) := by
        unfold finiteLawL1
        symm
        refine Fintype.sum_equiv tupleCons _ _ ?_
        intro z
        rw [tupleWeight_cons,tupleWeight_cons]
      _ ≤ finiteLawL1 (p 0) (q 0)+finiteLawL1 (tupleWeight pTail) (tupleWeight qTail) :=
        product_finiteLawL1_le _ _ _ _ (hq 0) (tupleWeight_nonneg _ (fun i=>hp i.succ))
          (hq₁ 0) (tupleWeight_sum _ (fun i=>hp₁ i.succ))
      _ ≤ _ := by
        rw [Fin.sum_univ_succ]
        exact add_le_add_right (ih pTail qTail (fun i=>hp i.succ) (fun i=>hq i.succ)
          (fun i=>hp₁ i.succ) (fun i=>hq₁ i.succ)) _

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyCoordinateLaws.lean =====
section
namespace PomeranceSarkozy

open Finset
open scoped BigOperators

variable {J A : Type*} [Fintype J] [DecidableEq J] [DecidableEq A]
variable {Ω : J→Type*} [∀ j,Fintype (Ω j)]

/-- Fiber of a coordinatewise observation on a Cartesian product. -/
def observationFiberEquiv (o : ∀ j,Ω j→Finset A) (s : J→Finset A) :
    {x : ∀ j,Ω j // (fun j => o j (x j))=s} ≃
      (∀ j,{x : Ω j // o j x=s j}) where
  toFun x j := ⟨x.val j,congrFun x.property j⟩
  invFun x := ⟨fun j => (x j).val,funext fun j => (x j).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact mass of a tuple of observations under independent uniform
sampling in each finite coordinate. -/
theorem coordinate_observation_mass (o : ∀ j,Ω j→Finset A) (s : J→Finset A) :
    ((Finset.univ.filter fun x : (∀ j,Ω j) => (fun j => o j (x j))=s).card:ℚ)/
      (Fintype.card (∀ j,Ω j):ℚ) =
      ∏ j,observationLaw (o j) (s j) := by
  classical
  let _ : ∀ j : J,Fintype {x : Ω j // o j x=s j} := fun _ => Fintype.ofFinite _
  have hcard : (Finset.univ.filter fun x : (∀ j,Ω j) => (fun j => o j (x j))=s).card =
      ∏ j,(Finset.univ.filter fun x : Ω j => o j x=s j).card := by
    let _ : Fintype {x : (∀ j,Ω j) // (fun j => o j (x j))=s} := Fintype.ofFinite _
    have he := Fintype.card_congr (observationFiberEquiv (Ω:=Ω) o s)
    rw [Fintype.card_pi] at he
    exact (Fintype.card_subtype _).symm.trans (he.trans
      (Finset.prod_congr rfl (fun j _ => Fintype.card_subtype _)))
  rw [hcard,Fintype.card_pi,Nat.cast_prod,Nat.cast_prod,← Finset.prod_div_distrib]
  rfl

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyPrimeProduct.lean =====
section
namespace PomeranceSarkozy

open Finset
open scoped BigOperators

variable {A : Type*} [DecidableEq A] {n : ℕ}

noncomputable def residueTupleMass (I : Finset A) (p : Fin n→ℕ)
    (f : ∀ i,A→Fin (p i)) (s : Fin n→↥I.powerset) : ℚ :=
  open Classical in
  ((Finset.univ.filter fun r : (∀ i,Fin (p i)) =>
    (fun i => primeObservation I (f i) (r i))=(fun i => (s i).val)).card:ℚ)/
    (Fintype.card (∀ i,Fin (p i)):ℚ)

noncomputable def bernoulliTupleMass (I : Finset A) (p : Fin n→ℕ)
    (s : Fin n→↥I.powerset) : ℚ :=
  tupleWeight (fun i (S : ↥I.powerset) => bernoulliAtoms I.card (1/(p i:ℚ)) S.val) s

theorem residueTupleMass_eq (I : Finset A) (p : Fin n→ℕ) (f : ∀ i,A→Fin (p i))
    (s : Fin n→↥I.powerset) :
    residueTupleMass I p f s =
      tupleWeight (fun i (S : ↥I.powerset) => observationLaw (primeObservation I (f i)) S.val) s := by
  exact coordinate_observation_mass (fun i => primeObservation I (f i)) (fun i => (s i).val)

theorem prime_residue_bernoulli_tuple_l1 (I : Finset A) (p : Fin n→ℕ) (f : ∀ i,A→Fin (p i))
    (hp : ∀ i,0< p i) (hinj : ∀ i,Set.InjOn (f i) (↑I : Set A)) :
    finiteLawL1 (residueTupleMass I p f) (bernoulliTupleMass I p) ≤
      ∑ i, 2*(I.card:ℚ)*((I.card-1:ℕ):ℚ)*(1/(p i:ℚ))^2 := by
  classical
  let a (i : Fin n) (S : ↥I.powerset) := observationLaw (primeObservation I (f i)) S.val
  let b (i : Fin n) (S : ↥I.powerset) := bernoulliAtoms I.card (1/(p i:ℚ)) S.val
  have ha : residueTupleMass I p f=tupleWeight a := funext (residueTupleMass_eq I p f)
  have ha₁ (i : Fin n) : (∑ S,a i S)=1 := by
    have he (S : ↥I.powerset) : a i S=categoricalAtoms I.card (1/(p i:ℚ)) S.val :=
      prime_observation_law (hp i) I (f i) (hinj i) (Finset.mem_powerset.mp S.property)
    simp_rw [he]
    rw [Finset.sum_coe_sort]
    exact categoricalAtoms_sum I _
  have hb₁ (i : Fin n) : (∑ S,b i S)=1 := by
    unfold b
    rw [Finset.sum_coe_sort]
    exact bernoulliAtoms_sum I _
  have hpos (i : Fin n) : (0:ℚ)≤1/(p i:ℚ) := by positivity
  have hle (i : Fin n) : (1:ℚ)/(p i:ℚ)≤1 :=
    div_le_one_of_le₀ (by exact_mod_cast hp i) (by positivity)
  have hb (i : Fin n) (S : ↥I.powerset) : 0≤ b i S := by
    unfold b bernoulliAtoms
    exact mul_nonneg (pow_nonneg (hpos i) _) (pow_nonneg (sub_nonneg.mpr (hle i)) _)
  rw [ha]
  change finiteLawL1 (tupleWeight a) (tupleWeight b) ≤ _
  refine (tupleWeight_l1_le a b (fun _ _ => observationLaw_nonneg _ _) hb ha₁ hb₁).trans ?_
  apply Finset.sum_le_sum
  intro i _
  unfold finiteLawL1 a b
  rw [Finset.sum_coe_sort I.powerset (fun S =>
    |observationLaw (primeObservation I (f i)) S - bernoulliAtoms I.card (1/(p i:ℚ)) S|)]
  exact prime_observation_bernoulli_l1 (hp i) I (f i) (hinj i)

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyLiteralPrimeTuples.lean =====
section
namespace PomeranceSarkozy

open Finset
open scoped BigOperators

def shiftResidue (p : ℕ) (hp : 0< p) (h : ℕ) : Fin p :=
  ⟨h%p,Nat.mod_lt _ hp⟩

theorem shiftResidue_injOn (I : Finset ℕ) {p : ℕ} (hp : 0< p)
    (hI : ∀ h∈I,h< p) :
    Set.InjOn (shiftResidue p hp) (↑I : Set ℕ) := by
  intro a ha b hb he
  have hv := congrArg Fin.val he
  simpa [shiftResidue,Nat.mod_eq_of_lt (hI _ ha),Nat.mod_eq_of_lt (hI _ hb)] using hv

/-- Splitting the literal independent-residue incidence mask by prime
gives the offset observations of the categorical product comparison. -/
theorem modelObservation_cartesian (I P : Finset ℕ)
    (hp : ∀ p∈P,0< p) (hI : ∀ h∈I,∀ p∈P,h< p)
    (r : ∀ p : ↥P,Fin p.val) :
    modelObservation (I×ˢP) r =
      (Finset.univ : Finset ↥P).biUnion fun p =>
        (primeObservation I (shiftResidue p.val (hp _ p.property)) (r p)).image
          (fun h => (h,p.val)) := by
  classical
  ext e
  obtain ⟨h,p⟩ := e
  simp only [modelObservation,Finset.mem_filter,Finset.mem_product,independentIncidence,
    Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image,primeObservation,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hh,_⟩,hP,hr⟩
    refine ⟨⟨p,hP⟩,h,⟨hh,?_⟩,rfl,rfl⟩
    apply Fin.ext
    exact (Nat.mod_eq_of_lt (hI _ hh _ hP)).trans hr.symm
  · rintro ⟨q,h',⟨hh,hq⟩,rfl,hv⟩
    have hP : p∈P := hv ▸ q.property
    have he : q=(⟨p,hP⟩ : ↥P) := Subtype.ext hv
    subst q
    refine ⟨⟨hh,hP⟩,hP,?_⟩
    exact (congrArg Fin.val hq).symm.trans (Nat.mod_eq_of_lt (hI _ hh _ hP))

/-- Exact categorical-to-Bernoulli estimate for all true shifted
residue coordinates numbered by a finite tuple of moduli. -/
theorem shift_residue_tuple_bernoulli_l1 {n : ℕ} (I : Finset ℕ) (p : Fin n→ℕ)
    (hp : ∀ i,0< p i) (hI : ∀ h∈I,∀ i,h< p i) :
    finiteLawL1 (residueTupleMass I p (fun i => shiftResidue (p i) (hp i)))
      (bernoulliTupleMass I p) ≤
      ∑ i,2*(I.card:ℚ)*((I.card-1:ℕ):ℚ)*(1/(p i:ℚ))^2 :=
  prime_residue_bernoulli_tuple_l1 I p _ hp
    (fun i => shiftResidue_injOn I (hp i) (fun h hh => hI h hh i))

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyWindowCombinatorics.lean =====
section
namespace PomeranceSarkozy

open Finset
open Classical
variable {A : Type*} [DecidableEq A]

omit [DecidableEq A] in
theorem truncatedSubsetCard_sum (I : Finset A) (R : ℕ) :
    (∑ T ∈ smallSubsets I R,2^T.card) =
      ∑ k ∈ Finset.range (R+1),2^k*I.card.choose k := by
  have he : smallSubsets I R=I.powerset.filter (fun T => T.card∈Finset.range (R+1)) := by
    ext T
    simp [smallSubsets]
  rw [he,← Finset.sum_fiberwise_eq_sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  have hset : I.powerset.filter (fun T => T.card=k) = I.powersetCard k := by
    ext T
    simp
  rw [hset]
  have hterms : (∑ T ∈ I.powersetCard k,2^T.card) =
      ∑ _T ∈ I.powersetCard k,2^k :=
    Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_powersetCard.mp hT).2])
  rw [hterms,Finset.sum_const,Finset.card_powersetCard]
  simp [mul_comm]

theorem geometricWindow_bound (w R : ℕ) :
    (∑ k ∈ Finset.range (R+1),w^k) ≤ (w+1)^R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ',pow_succ']
    simp_rw [pow_succ' w]
    rw [← Finset.mul_sum,pow_zero]
    have h1 : 1≤(w+1)^R := by
      have hp : 0 < (w+1)^R := pow_pos (by omega) _
      omega
    calc
      _ ≤ w*(w+1)^R+1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _
      _ ≤ w*(w+1)^R+(w+1)^R := Nat.add_le_add_left h1 _
      _ = _ := by ring

omit [DecidableEq A] in
/-- The exact combinatorial amplification of a uniform inclusion
error is bounded by a single geometric power in the incidence count. -/
theorem truncatedSubsetCard_bound (I : Finset A) (R : ℕ) :
    (∑ T ∈ smallSubsets I R,2^T.card) ≤ (2*I.card+1)^R := by
  rw [truncatedSubsetCard_sum]
  refine (Finset.sum_le_sum ?_).trans (geometricWindow_bound (2*I.card) R)
  intro k _
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_pow I.card k)

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyArithmeticTV.lean =====
section
namespace PomeranceSarkozy

open Finset
open Classical

def incidenceReciprocalMass (I : Finset Incidence) : ℚ :=
  ∑ e ∈ I,(e.2:ℚ)⁻¹

theorem modelInclusion_rank_sum_le (I : Finset Incidence) (P : Finset ℕ) (a : ℕ)
    (hP : ∀ p∈P,p.Prime) (hsub : ∀ e∈I,e.2∈P)
    (hsmall : ∀ e∈I,e.1 < e.2) :
    (∑ T ∈ I.powersetCard a,independentIncidenceProbability P T) ≤
      (incidenceReciprocalMass I)^a/(a.factorial:ℚ) := by
  have hF : (∑ T ∈ I.powersetCard a,independentIncidenceProbability P T) ≤
      weightedSubsets I (fun e => (e.2:ℚ)⁻¹) a := by
    unfold weightedSubsets
    apply Finset.sum_le_sum
    intro T hT
    have hTI := (Finset.mem_powersetCard.mp hT).1
    by_cases hc : compatible T
    · rw [independentIncidenceProbability_of_compatible P T hP
        (fun e he => hsub e (hTI he)) (fun e he => hsmall e (hTI he)) hc,
        Finset.prod_inv_distrib]
      simp [incidenceModulus,Nat.cast_prod]
    · rw [independentIncidenceProbability_of_incompatible P T hc]
      positivity
  have he := weightedSubsets_factorial_le I (fun e : Incidence => (e.2:ℚ)⁻¹)
    (fun e _ => by positivity) a
  have hp : (0:ℚ) < (a.factorial:ℚ) := by exact_mod_cast Nat.factorial_pos a
  apply hF.trans
  apply (le_div_iff₀ hp).mpr
  simpa [mul_comm,incidenceReciprocalMass] using he

/-- Finite growing-window comparison for the exact arithmetic and
independent residue laws. The bound gives twice total variation. -/
theorem arithmetic_model_window_l1 (I : Finset Incidence) (P : Finset ℕ) (L N R : ℕ)
    (hN : 0 < N) (hP : ∀ p∈P,p.Prime) (hsub : ∀ e∈I,e.2∈P)
    (hsmall : ∀ e∈I,e.1 < e.2) (hstart : ∀ e∈I,e.1≤ L) :
    (∑ S ∈ I.powerset,
      |observationLaw (arithmeticObservation I L (N:=N)) S -
        observationLaw (modelObservation I (P:=P)) S|) ≤
      (((2*I.card+1)^R:ℕ):ℚ)/(N:ℚ) +
      ((2:ℚ)^(R+1)+1)*
        (2*((incidenceReciprocalMass I)^(R+1)/((R+1).factorial:ℚ)) +
          (I.card.choose (R+1):ℚ)/(N:ℚ)) := by
  let a := observationLaw (arithmeticObservation I L (N:=N))
  let b := observationLaw (modelObservation I (P:=P))
  let ε : ℚ := 1/(N:ℚ)
  have he : ∀ T⊆I,|lawInclusion I a T-lawInclusion I b T|≤ε := by
    intro T hT
    unfold a b ε
    rw [arithmetic_observation_inclusion I L N hT,model_observation_inclusion I P hT]
    exact incidence_inclusion_discrepancy P T L N hN hP
      (fun e he => hsub e (hT he)) (fun e he => hsmall e (hT he)) (fun e he => hstart e (hT he))
  have hf := truncated_inclusion_total_variation I a b R ε
    (fun S _ => observationLaw_nonneg _ _) (fun S _ => observationLaw_nonneg _ _)
    (fun T hT => he T (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1))
  have hn : 0≤ε := by unfold ε; positivity
  have hC : (∑ T ∈ smallSubsets I R,(2:ℚ)^T.card*ε) ≤ (((2*I.card+1)^R:ℕ):ℚ)/(N:ℚ) := by
    rw [← Finset.sum_mul]
    have hh := truncatedSubsetCard_bound I R
    have hh' : (∑ T ∈ smallSubsets I R,(2:ℚ)^T.card) ≤ (((2*I.card+1)^R:ℕ):ℚ) := by exact_mod_cast hh
    have he' := mul_le_mul_of_nonneg_right hh' hn
    simpa [ε,div_eq_mul_inv] using he'
  have hA : (∑ T ∈ I.powersetCard (R+1),lawInclusion I a T) ≤
      (∑ T ∈ I.powersetCard (R+1),lawInclusion I b T)+(I.card.choose (R+1):ℚ)/(N:ℚ) := by
    calc
      _ ≤ ∑ T ∈ I.powersetCard (R+1),(lawInclusion I b T+ε) := by
        apply Finset.sum_le_sum
        intro T hT
        have hT' := he T (Finset.mem_powersetCard.mp hT).1
        have hA' := (abs_le.mp hT').2
        linarith
      _ = _ := by simp [Finset.sum_add_distrib,Finset.card_powersetCard,nsmul_eq_mul,ε,div_eq_mul_inv]
  have hB : (∑ T ∈ I.powersetCard (R+1),lawInclusion I b T) ≤
      (incidenceReciprocalMass I)^(R+1)/((R+1).factorial:ℚ) := by
    unfold b
    calc
      _ = ∑ T ∈ I.powersetCard (R+1),independentIncidenceProbability P T := by
        apply Finset.sum_congr rfl
        intro T hT
        exact model_observation_inclusion I P (Finset.mem_powersetCard.mp hT).1
      _ ≤ _ := modelInclusion_rank_sum_le I P _ hP hsub hsmall
  refine hf.trans (add_le_add hC (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  linarith

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyWindowCounts.lean =====
section
namespace PomeranceSarkozy

open Finset
open scoped BigOperators

def offsetCounts (I P : Finset ℕ) (S : Finset Incidence) (h : ↥I) : Fin (P.card+1) :=
  ⟨(P.filter fun p => (h.val,p)∈S).card,
    Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))⟩

theorem offsetCounts_arithmetic (I P : Finset ℕ) (L N : ℕ) (j : Fin N) (h : ↥I) :
    (offsetCounts I P (arithmeticObservation (I×ˢP) L j) h).val =
      (P.filter fun p => p∣L+j.val-h.val).card := by
  change (P.filter fun p => (h.val,p)∈arithmeticObservation (I×ˢP) L j).card=_
  congr 1
  ext p
  simp [arithmeticObservation,Finset.mem_product,h.property]

def crtWindowL1Bound (J : Finset Incidence) (N R : ℕ) : ℚ :=
  (((2*J.card+1)^R:ℕ):ℚ)/(N:ℚ) +
    ((2:ℚ)^(R+1)+1)*
      (2*((incidenceReciprocalMass J)^(R+1)/((R+1).factorial:ℚ)) +
        (J.card.choose (R+1):ℚ)/(N:ℚ))

/-- The same finite error bound holds for the joint vector of shifted
divisibility counts, not merely for the individual incidence atom laws. -/
theorem arithmetic_residue_offset_counts_l1 (I P : Finset ℕ) (L N R : ℕ)
    (hN : 0< N) (hP : ∀ p∈P,p.Prime) (hI : ∀ h∈I,∀ p∈P,h< p)
    (hstart : ∀ h∈I,h≤ L) :
    finiteLawL1
      (pushFiniteLaw (fun S : ↥(I×ˢP).powerset => offsetCounts I P S.val)
        (fun S : ↥(I×ˢP).powerset => observationLaw (arithmeticObservation (I×ˢP) L (N:=N)) S.val))
      (pushFiniteLaw (fun S : ↥(I×ˢP).powerset => offsetCounts I P S.val)
        (fun S : ↥(I×ˢP).powerset => observationLaw (modelObservation (I×ˢP) (P:=P)) S.val))
      ≤ crtWindowL1Bound (I×ˢP) N R := by
  classical
  refine (push_finiteLawL1_le _ _ _).trans ?_
  unfold finiteLawL1
  rw [Finset.sum_coe_sort (I×ˢP).powerset (fun S =>
    |observationLaw (arithmeticObservation (I×ˢP) L (N:=N)) S -
      observationLaw (modelObservation (I×ˢP) (P:=P)) S|)]
  exact arithmetic_model_window_l1 (I×ˢP) P L N R hN hP
    (fun _ he => (Finset.mem_product.mp he).2)
    (fun _ he => hI _ (Finset.mem_product.mp he).1 _ (Finset.mem_product.mp he).2)
    (fun _ he => hstart _ (Finset.mem_product.mp he).1)

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyPoissonSums.lean =====
section
namespace PomeranceSarkozy

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

theorem poissonMeasure_zero_eq_dirac : poissonMeasure 0=Measure.dirac (0:ℕ) := by
  apply Measure.ext_of_singleton
  intro k
  cases k <;> simp [poissonMeasure_singleton,Measure.dirac_apply',Set.mem_singleton_iff]

/-- A sum over any finite family of independent Poisson coordinates
is Poisson with the sum of the rates. -/
theorem poisson_finsetSum_hasLaw {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : ι→Ω→ℕ) (b : ι→ℝ≥0)
    (hX : ∀ i,Measurable (X i)) (hLaw : ∀ i,HasLaw (X i) (poissonMeasure (b i)) μ)
    (hInd : iIndepFun X μ) (S : Finset ι) :
    HasLaw (∑ i ∈ S,X i) (poissonMeasure (∑ i ∈ S,b i)) μ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,poissonMeasure_zero_eq_dirac]
    apply hasLaw_dirac_of_ae_eq
    exact Filter.Eventually.of_forall fun _ => rfl
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (hInd.indepFun_finsetSum_of_notMem hX hi).symm.hasLaw_add_poissonMeasure (hLaw i) ih

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyPoissonColumns.lean =====
section
namespace PomeranceSarkozy

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

variable {J K : Type*} [Fintype J] [Fintype K]

noncomputable def poissonRowMeasure (b : J→ℝ≥0) : Measure (J→ℕ) :=
  Measure.pi (fun j => poissonMeasure (b j))

noncomputable instance (b : J→ℝ≥0) : IsProbabilityMeasure (poissonRowMeasure b) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun j => poissonMeasure (b j))))

noncomputable def poissonMatrixMeasure (b : J→ℝ≥0) : Measure (K→J→ℕ) :=
  Measure.pi (fun _ : K => poissonRowMeasure b)

noncomputable instance (b : J→ℝ≥0) : IsProbabilityMeasure (poissonMatrixMeasure (K:=K) b) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : K => poissonRowMeasure b)))

/-- The genuine product measure has exactly the product of the Poisson
atomic masses, with one factor per offset and prime. -/
theorem poissonMatrixMeasure_singleton (b : J→ℝ≥0) (x : K→J→ℕ) :
    poissonMatrixMeasure b {x} =
      ∏ k,∏ j,ENNReal.ofReal (poissonNatMass (b j) (x k j)) := by
  unfold poissonMatrixMeasure poissonRowMeasure
  simp_rw [Measure.pi_singleton,poissonNatMass,poissonMeasure_real_singleton,poissonMeasure_singleton]

theorem poissonRow_sum_hasLaw (b : J→ℝ≥0) :
    HasLaw (fun x : J→ℕ => ∑ j,x j) (poissonMeasure (∑ j,b j)) (poissonRowMeasure b) := by
  have hcoord (j : J) : HasLaw (fun x : J→ℕ => x j) (poissonMeasure (b j)) (poissonRowMeasure b) :=
    (measurePreserving_eval (fun i => poissonMeasure (b i)) j).hasLaw
  have hind : iIndepFun (fun j (x : J→ℕ) => x j) (poissonRowMeasure b) :=
    iIndepFun_pi (X:=fun _ => id) (fun _ => measurable_id.aemeasurable)
  have h := poisson_finsetSum_hasLaw (μ:=poissonRowMeasure b) (fun j (x : J→ℕ) => x j) b
    (fun j => measurable_pi_apply j) hcoord hind Finset.univ
  have he : (∑ j : J,(fun x : J→ℕ => x j)) = fun x : J→ℕ => ∑ j,x j := by
    funext x
    simp only [Finset.sum_apply]
  rw [he] at h
  exact h

/-- Summing independently within each offset produces the exact joint
law of independent Poisson variables with the total rate. -/
theorem poisson_column_sums_hasLaw (b : J→ℝ≥0) :
    HasLaw (fun x : K→J→ℕ => fun k => ∑ j,x k j)
      (Measure.pi (fun _ : K => poissonMeasure (∑ j,b j))) (poissonMatrixMeasure b) := by
  let f (x : J→ℕ) := ∑ j,x j
  have hmeas : Measurable f := by unfold f; fun_prop
  have hX (k : K) : HasLaw (fun x : K→J→ℕ => f (x k))
      (poissonMeasure (∑ j,b j)) (poissonMatrixMeasure b) :=
    (poissonRow_sum_hasLaw b).comp (measurePreserving_eval (fun _ : K => poissonRowMeasure b) k).hasLaw
  have hind : iIndepFun (fun k (x : K→J→ℕ) => f (x k)) (poissonMatrixMeasure b) :=
    iIndepFun_pi (X:=fun _ => f) (fun _ => hmeas.aemeasurable)
  exact hind.hasLaw_pi hX

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyAtomicPush.lean =====
section
namespace PomeranceSarkozy

open scoped ENNReal

variable {A B : Type*}

noncomputable def atomicPush (f : A→B) (p : A→ℝ) (b : B) : ℝ :=
  ∑' a : ↥(f ⁻¹' {b}),p a.val

/-- Summing over the fibers of a statistic cannot increase the L1
distance, including when the individual supports are countably infinite. -/
theorem atomicPush_l1_le (f : A→B) (p q : A→ℝ) (hp : ∀ a,0≤ p a) (hq : ∀ a,0≤ q a)
    (hps : Summable p) (hqs : Summable q) :
    atomicL1 (atomicPush f p) (atomicPush f q)≤ atomicL1 p q := by
  have habs : Summable (fun a => |p a-q a|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun a => ?_) (hps.add hqs)
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hp a),abs_of_nonneg (hq a)])
  have he (b : B) :
      ENNReal.ofReal |atomicPush f p b-atomicPush f q b| ≤
        ∑' a : ↥(f ⁻¹' {b}),ENNReal.ofReal |p a.val-q a.val| := by
    unfold atomicPush
    let S : Set A := f ⁻¹' {b}
    have hp' : Summable (fun a : ↥S => p a.val) := hps.subtype S
    have hq' : Summable (fun a : ↥S => q a.val) := hqs.subtype S
    have ha' : Summable (fun a : ↥S => |p a.val-q a.val|) := habs.subtype S
    have hn : Summable (fun a : ↥S => ‖p a.val-q a.val‖) := by
      simpa only [Real.norm_eq_abs] using ha'
    change ENNReal.ofReal |(∑' a : ↥S,p a.val)-(∑' a : ↥S,q a.val)| ≤ _
    rw [← hp'.tsum_sub hq',← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) ha']
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
  unfold atomicL1
  exact (ENNReal.tsum_le_tsum he).trans_eq (ENNReal.tsum_fiberwise (fun a => ENNReal.ofReal |p a-q a|) f)

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyMatrixComparison.lean =====
section
namespace PomeranceSarkozy

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

variable {J K : Type*} [Fintype J] [Fintype K]

noncomputable def realMatrixMass (p : J→ℕ→ℝ) (x : K→J→ℕ) : ℝ :=
  ∏ k,∏ j,p j (x k j)

noncomputable def sumMatrix (x : K→J→ℕ) : K→ℕ :=
  fun k => ∑ j,x k j

theorem atomicMass_summable_of_ne_top {A : Type*} {p : A→ℝ}
    (hp : ∀ a,0≤ p a) (hf : atomicMass p≠⊤) : Summable p := by
  lift p to A→ℝ≥0 using hp
  rw [NNReal.summable_coe]
  apply ENNReal.tsum_coe_ne_top_iff_summable.mp
  simpa [atomicMass] using hf

private def matrixEquiv {n : ℕ} (e : Fin n≃K×J) : (Fin n→ℕ) ≃ (K→J→ℕ) where
  toFun a k j := a (e.symm (k,j))
  invFun x i := x (e i).1 (e i).2
  left_inv a := by funext i; simp
  right_inv a := by funext k j; simp

private theorem realMatrixMass_equiv {n : ℕ} (e : Fin n≃K×J) (p : J→ℕ→ℝ) (x : Fin n→ℕ) :
    realMatrixMass p (matrixEquiv e x) =
      realTupleMass (fun i => p (e i).2) x := by
  unfold realMatrixMass realTupleMass
  rw [← Fintype.prod_prod_type (fun z : K×J => p z.2 ((matrixEquiv e) x z.1 z.2))]
  symm
  refine Fintype.prod_equiv e _ _ ?_
  intro i
  simp [matrixEquiv]

theorem realMatrixMass_atomicMass (p : J→ℕ→ℝ)
    (hp : ∀ j a,0≤ p j a) (hp₁ : ∀ j,atomicMass (p j)=1) :
    atomicMass (realMatrixMass (K:=K) p)=1 := by
  classical
  let e := (Fintype.equivFin (K×J)).symm
  unfold atomicMass
  rw [← (matrixEquiv e).tsum_eq]
  simp_rw [realMatrixMass_equiv]
  exact realTupleMass_atomicMass _ (fun i => hp (e i).2) fun i => hp₁ (e i).2

theorem realMatrixMass_atomicL1_le (p q : J→ℕ→ℝ)
    (hp : ∀ j a,0≤ p j a) (hq : ∀ j a,0≤ q j a)
    (hp₁ : ∀ j,atomicMass (p j)=1) (hq₁ : ∀ j,atomicMass (q j)=1) :
    atomicL1 (realMatrixMass (K:=K) p) (realMatrixMass q) ≤
      ∑ _k : K,∑ j,atomicL1 (p j) (q j) := by
  classical
  let e := (Fintype.equivFin (K×J)).symm
  unfold atomicL1
  rw [← (matrixEquiv e).tsum_eq]
  simp_rw [realMatrixMass_equiv]
  change atomicL1 (realTupleMass (fun i => p (e i).2)) (realTupleMass (fun i => q (e i).2))≤
    ∑ _k : K,∑ j,atomicL1 (p j) (q j)
  rw [← Fintype.sum_prod_type (fun z : K×J => atomicL1 (p z.2) (q z.2))]
  have h := realTupleMass_atomicL1_le (fun i => p (e i).2) (fun i => q (e i).2)
    (fun i => hp (e i).2) (fun i => hq (e i).2) (fun i => hp₁ (e i).2) (fun i => hq₁ (e i).2)
  refine h.trans_eq ?_
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem bernoulli_poisson_offset_sums_le (b : J→ℝ≥0) (hb : ∀ j,(b j:ℝ)≤1) :
    atomicL1 (atomicPush (sumMatrix (K:=K)) (realMatrixMass (fun j => bernoulliNatMass (b j:ℝ))))
      (atomicPush sumMatrix (realMatrixMass (fun j => poissonNatMass (b j)))) ≤
      ∑ _k : K,∑ j,ENNReal.ofReal (2*(b j:ℝ)^2) := by
  let p (j : J) := bernoulliNatMass (b j:ℝ)
  let q (j : J) := poissonNatMass (b j)
  have hp (j : J) : ∀ n,0≤ p j n := bernoulliNatMass_nonneg (b j).coe_nonneg (hb j)
  have hq (j : J) : ∀ n,0≤ q j n := poissonNatMass_nonneg (b j)
  have hp₁ (j : J) : atomicMass (p j)=1 := bernoulliNatMass_atomicMass (b j).coe_nonneg (hb j)
  have hq₁ (j : J) : atomicMass (q j)=1 := poissonNatMass_atomicMass (b j)
  have hpm (x : K→J→ℕ) : 0≤ realMatrixMass p x :=
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hp _ _
  have hqm (x : K→J→ℕ) : 0≤ realMatrixMass q x :=
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hq _ _
  have hps := atomicMass_summable_of_ne_top hpm (by rw [realMatrixMass_atomicMass p hp hp₁]; simp)
  have hqs := atomicMass_summable_of_ne_top hqm (by rw [realMatrixMass_atomicMass q hq hq₁]; simp)
  change atomicL1 (atomicPush sumMatrix (realMatrixMass p)) (atomicPush sumMatrix (realMatrixMass q))≤_
  refine ((atomicPush_l1_le _ _ _ hpm hqm hps hqs).trans
    (realMatrixMass_atomicL1_le p q hp hq hp₁ hq₁)).trans ?_
  exact Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum fun j _ => bernoulli_poisson_atomicL1_le (b j))

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyBernoulliMatrix.lean =====
section
namespace PomeranceSarkozy

open Finset
open scoped BigOperators

variable {A : Type*} [DecidableEq A] {n : ℕ}

def setTupleMatrix (I : Finset A) (s : Fin n→↥I.powerset) (a : ↥I) (i : Fin n) : ℕ :=
  if a.val∈(s i).val then 1 else 0

theorem setTupleMatrix_injective (I : Finset A) :
    Function.Injective (setTupleMatrix I (n:=n)) := by
  intro s t h
  funext i
  apply Subtype.ext
  ext a
  by_cases ha : a∈I
  · have he := congrFun (congrFun h ⟨a,ha⟩) i
    change (if a∈(s i).val then (1:ℕ) else 0)=(if a∈(t i).val then 1 else 0) at he
    by_cases hs : a∈(s i).val <;> by_cases ht : a∈(t i).val <;> simp_all
  · have hs : a∉(s i).val := fun hh => ha (Finset.mem_powerset.mp (s i).property hh)
    have ht : a∉(t i).val := fun hh => ha (Finset.mem_powerset.mp (t i).property hh)
    simp [hs,ht]

private theorem subset_coord_card (I S : Finset A) (hS : S⊆I) :
    ((Finset.univ : Finset ↥I).filter fun a => a.val∈S).card=S.card := by
  let F : Finset ↥I := Finset.univ.filter fun a => a.val∈S
  have hF : F.map (Function.Embedding.subtype (fun a => a∈I))=S := by
    ext a
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
      exact (Finset.mem_filter.mp hx).2
    · intro h
      exact Finset.mem_map.mpr ⟨⟨a,hS h⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  calc
    F.card=(F.map (Function.Embedding.subtype (fun a => a∈I))).card := by simp
    _=S.card := congrArg Finset.card hF

private theorem bernoulli_row_mass (I S : Finset A) (hS : S⊆I) (b : ℝ) :
    (∏ a : ↥I,bernoulliNatMass b (if a.val∈S then 1 else 0)) =
      b^S.card*(1-b)^(I.card-S.card) := by
  have hc := subset_coord_card I S hS
  have hn : ((Finset.univ : Finset ↥I).filter fun a => a.val∉S).card=I.card-S.card := by
    have he := Finset.card_filter_add_card_filter_not
      (s:=(Finset.univ : Finset ↥I)) (p:=fun a => a.val∈S)
    rw [hc,Finset.card_univ,Fintype.card_coe] at he
    omega
  have he (a : ↥I) :
      bernoulliNatMass b (if a.val∈S then 1 else 0)=(if a.val∈S then b else 1-b) := by
    by_cases h : a.val∈S <;> simp [bernoulliNatMass,h]
  simp_rw [he]
  rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const,hc,hn]

/-- The subset-valued product and the zero-one matrix product have
the same atom weights under the literal occupancy map. -/
theorem bernoulli_matrix_mass_eq_subset_tuple (I : Finset A) (p : Fin n→ℕ)
    (s : Fin n→↥I.powerset) :
    realMatrixMass (fun i => bernoulliNatMass (1/(p i:ℝ))) (setTupleMatrix I s) =
      (bernoulliTupleMass I p s:ℝ) := by
  unfold realMatrixMass setTupleMatrix bernoulliTupleMass tupleWeight bernoulliAtoms
  rw [Finset.prod_comm]
  push_cast
  exact Finset.prod_congr rfl (fun i _ =>
    bernoulli_row_mass I (s i).val (Finset.mem_powerset.mp (s i).property) (1/(p i:ℝ)))

theorem bernoulli_matrix_mass_eq_zero_outside (I : Finset A) (p : Fin n→ℕ)
    (x : ↥I→Fin n→ℕ) (hx : x∉Set.range (setTupleMatrix I)) :
    realMatrixMass (fun i => bernoulliNatMass (1/(p i:ℝ))) x=0 := by
  classical
  have hex : ∃ a : ↥I,∃ i : Fin n,2≤ x a i := by
    by_contra! h
    let s (i : Fin n) : ↥I.powerset :=
      ⟨I.filter (fun a => ∃ ha : a∈I,x ⟨a,ha⟩ i=1),
        Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
    apply hx
    use s
    funext a i
    have he : a.val∈(s i).val ↔ x a i=1 := by
      simp [s,a.property]
    unfold setTupleMatrix
    by_cases h1 : x a i=1
    · rw [if_pos (he.mpr h1),h1]
    · rw [if_neg (fun hm => h1 (he.mp hm)),show x a i=0 by have hh := h a i; omega]
  obtain ⟨a,i,hi⟩ := hex
  unfold realMatrixMass
  apply Finset.prod_eq_zero (Finset.mem_univ a)
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [bernoulliNatMass,show x a i≠0 by omega,show x a i≠1 by omega]

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyUniformPush.lean =====
section
namespace PomeranceSarkozy

open Finset
open scoped BigOperators

variable {A B Ω : Type*} [Fintype A] [Fintype B] [Fintype Ω]

noncomputable def uniformImageMass (o : Ω→A) (a : A) : ℚ :=
  open Classical in
    ((Finset.univ.filter fun w => o w=a).card:ℚ)/(Fintype.card Ω:ℚ)

omit [Fintype A] in
private theorem uniformImageMass_sum (o : Ω→A) (a : A) :
    uniformImageMass o a = open Classical in
      (∑ w : Ω, if o w=a then (1:ℚ) else 0)/(Fintype.card Ω:ℚ) := by
  classical
  unfold uniformImageMass
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_one]

omit [Fintype B] in
/-- A finite uniform observation law maps to the finite uniform law
of the composite statistic, with sample multiplicity preserved. -/
theorem push_uniformImageMass (o : Ω→A) (f : A→B) :
    pushFiniteLaw f (uniformImageMass o)=uniformImageMass (f∘o) := by
  classical
  funext b
  unfold pushFiniteLaw
  simp_rw [uniformImageMass_sum,div_eq_mul_inv]
  rw [← Finset.sum_mul,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.sum_filter]
  have he : (Finset.univ.filter fun a => f a=b).filter (fun a => o w=a) =
      if f (o w)=b then {o w} else ∅ := by
    ext a
    by_cases h : f (o w)=b
    · rw [if_pos h]
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      grind
    · rw [if_neg h]
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty]
      grind
  rw [he]
  by_cases h : f (o w)=b <;> simp [h,Function.comp_apply]

omit [Fintype A] in
theorem uniformImageMass_reindex {V : Type*} [Fintype V]
    (e : Ω≃V) (o : V→A) :
    uniformImageMass (o∘e)=uniformImageMass o := by
  classical
  funext a
  rw [uniformImageMass_sum,uniformImageMass_sum,Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyResidueCountEncoding.lean =====
section
namespace PomeranceSarkozy

open Finset
open scoped BigOperators

def sampledSubsets {n : ℕ} (I : Finset ℕ) (p : Fin n→ℕ) (hp : ∀ i,0< p i)
    (r : ∀ i,Fin (p i)) (i : Fin n) : ↥I.powerset :=
  ⟨primeObservation I (shiftResidue (p i) (hp i)) (r i),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩

/-- The tuple probabilities are exactly the distribution of the
literal observation maps on independent uniform residue choices. -/
theorem residueTupleMass_eq_uniformImageMass {n : ℕ} (I : Finset ℕ) (p : Fin n→ℕ)
    (hp : ∀ i,0< p i) :
    residueTupleMass I p (fun i => shiftResidue (p i) (hp i)) =
      uniformImageMass (sampledSubsets I p hp) := by
  classical
  funext s
  unfold residueTupleMass uniformImageMass
  congr 1
  apply congrArg (fun k : ℕ => (k:ℚ))
  apply congrArg Finset.card
  ext r
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    funext i
    exact Subtype.ext (congrFun h i)
  · intro h
    funext i
    exact congrArg Subtype.val (congrFun h i)

/-- Reindexing the genuine independent-residue observation by a
prime enumeration preserves every offset count, not just its law. -/
theorem residue_offset_count_eq_matrix {n : ℕ} (I P : Finset ℕ) (e : Fin n≃↥P)
    (hp : ∀ p∈P,0< p) (hI : ∀ h∈I,∀ p∈P,h< p)
    (r : ∀ p : ↥P,Fin p.val) (h : ↥I) :
    (offsetCounts I P (modelObservation (I×ˢP) r) h).val =
      sumMatrix (setTupleMatrix I (sampledSubsets I (fun i => (e i).val)
        (fun i => hp _ (e i).property) (fun i => r (e i)))) h := by
  classical
  unfold offsetCounts sumMatrix setTupleMatrix
  dsimp only
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [← Finset.sum_coe_sort P (fun p =>
    if (h.val,p)∈modelObservation (I×ˢP) r then (1:ℕ) else 0)]
  symm
  refine Fintype.sum_equiv e _ _ ?_
  intro i
  have he : h.val∈(sampledSubsets I (fun i => (e i).val)
      (fun i => hp _ (e i).property) (fun i => r (e i)) i).val ↔
      (h.val,(e i).val)∈modelObservation (I×ˢP) r := by
    simp only [sampledSubsets,primeObservation,Finset.mem_filter,modelObservation,
      Finset.mem_product,h.property,true_and,independentIncidence,(e i).property]
    constructor
    · intro hobs
      exact ⟨True.intro,(congrArg Fin.val hobs).symm.trans (Nat.mod_eq_of_lt
        (hI _ h.property _ (e i).property))⟩
    · rintro ⟨_,hr⟩
      apply Fin.ext
      exact (Nat.mod_eq_of_lt (hI _ h.property _ (e i).property)).trans hr.symm
  by_cases hb : (h.val,(e i).val)∈modelObservation (I×ˢP) r
  · rw [if_pos (he.mpr hb),if_pos hb]
  · rw [if_neg (fun hh => hb (he.mp hh)),if_neg hb]

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyModelCountMass.lean =====
section
namespace PomeranceSarkozy

open Finset

noncomputable def modelObservationSubtype (I P : Finset ℕ) (r : ∀ p : ↥P,Fin p.val) :
    ↥(I×ˢP).powerset :=
  open Classical in ⟨modelObservation (I×ˢP) r, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩

theorem modelObservation_mass_eq_uniform (I P : Finset ℕ) :
    (fun S : ↥(I×ˢP).powerset => observationLaw (modelObservation (I×ˢP) (P:=P)) S.val)
      = uniformImageMass (modelObservationSubtype I P) := by
  classical
  funext S
  unfold observationLaw uniformImageMass
  congr 1
  apply congrArg (fun k : ℕ => (k:ℚ))
  apply congrArg Finset.card
  ext r
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    exact Subtype.ext h
  · intro h
    exact congrArg Subtype.val h

/-- The original independent-residue comparison and the split
per-prime comparison use exactly the same offset-count atom law. -/
theorem model_count_mass_eq_residue_tuple_push {n : ℕ} (I P : Finset ℕ) (e : Fin n≃↥P)
    (hp : ∀ p∈P,0< p) (hI : ∀ h∈I,∀ p∈P,h< p) :
    pushFiniteLaw (fun S : ↥(I×ˢP).powerset => fun h : ↥I => (offsetCounts I P S.val h).val)
      (fun S : ↥(I×ˢP).powerset => observationLaw (modelObservation (I×ˢP) (P:=P)) S.val)
     =
    pushFiniteLaw (sumMatrix ∘ setTupleMatrix I)
      (residueTupleMass I (fun i => (e i).val)
        (fun i => shiftResidue (e i).val (hp _ (e i).property))) := by
  classical
  rw [modelObservation_mass_eq_uniform,residueTupleMass_eq_uniformImageMass,
    push_uniformImageMass,push_uniformImageMass]
  let E : (∀ p : ↥P,Fin p.val) ≃ (∀ i : Fin n,Fin (e i).val) :=
    Equiv.piCongrLeft' (fun p : ↥P => Fin p.val) e.symm
  have hE (r : ∀ p : ↥P,Fin p.val) (i : Fin n) : E r i=r (e i) := rfl
  rw [← uniformImageMass_reindex E]
  congr 1
  funext r h
  change (offsetCounts I P (modelObservation (I×ˢP) r) h).val =
    sumMatrix (setTupleMatrix I (sampledSubsets I (fun i => (e i).val)
      (fun i => hp _ (e i).property) (E r))) h
  rw [show (E r)=(fun i => r (e i)) from funext (hE r)]
  exact residue_offset_count_eq_matrix I P e hp hI r h

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozySupportedPush.lean =====
section
namespace PomeranceSarkozy

variable {A B C : Type*}

private noncomputable def supportedFiberEquiv (g : A→B) (hg : Function.Injective g)
    (f : B→C) (c : C) :
    ↥((f∘g) ⁻¹' {c}) ≃ {z : ↥(f ⁻¹' {c}) // z.val∈Set.range g} where
  toFun a := ⟨⟨g a.val,a.property⟩,⟨a.val,rfl⟩⟩
  invFun z :=
    ⟨z.property.choose, (show f (g z.property.choose)=c from
      (congrArg f z.property.choose_spec).trans z.val.property)⟩
  left_inv a := Subtype.ext (hg (Set.mem_range_self a.val).choose_spec)
  right_inv z := Subtype.ext (Subtype.ext z.property.choose_spec)

/-- Fibers can be summed in a finite encoding or over an infinite
ambient support when the ambient mass vanishes off the encoding. -/
theorem atomicPush_supported_encoding (g : A→B) (hg : Function.Injective g)
    (f : B→C) (p : A→ℝ) (q : B→ℝ) (hqs : Summable q)
    (hm : ∀ a,q (g a)=p a) (hz : ∀ b∉Set.range g,q b=0) :
    atomicPush f q=atomicPush (f∘g) p := by
  classical
  funext c
  let S : Set B := f ⁻¹' {c}
  let T : Set ↥S := {z | z.val∈Set.range g}
  have hs : Summable (fun z : ↥S => q z.val) := hqs.subtype S
  have hsum₀ : (∑' z : ↥Tᶜ,q z.val.val)=0 := by
    have he (z : ↥Tᶜ) : q z.val.val=0 := hz _ z.property
    simp_rw [he]
    exact tsum_zero
  have he : (∑' z : ↥T,q z.val.val) = ∑' z : ↥S,q z.val := by
    have he := hs.tsum_subtype_add_tsum_subtype_compl T
    change (∑' z : ↥T,q z.val.val)+(∑' z : ↥Tᶜ,q z.val.val)=_ at he
    simpa only [hsum₀,add_zero] using he
  unfold atomicPush
  let e : ↥((f∘g) ⁻¹' {c}) ≃ ↥T := supportedFiberEquiv g hg f c
  rw [← he,← e.tsum_eq (fun z : ↥T => q z.val.val)]
  apply tsum_congr
  intro a
  change q (g a.val)=p a.val
  exact hm a.val

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyBernoulliCountEncoding.lean =====
section
namespace PomeranceSarkozy

open scoped NNReal ENNReal BigOperators

variable {A : Type*} [DecidableEq A] {n : ℕ}

/-- The natural-valued Bernoulli count law in the Poisson comparison
is exactly the count law of the original finite subset model. -/
theorem bernoulli_count_push_eq_subset_encoding (I : Finset A) (p : Fin n→ℕ)
    (hp : ∀ i,0< p i) :
    atomicPush (sumMatrix (K:=↥I) (J:=Fin n))
      (realMatrixMass (fun i => bernoulliNatMass (1/(p i:ℝ)))) =
      atomicPush (sumMatrix ∘ setTupleMatrix I) (fun s => (bernoulliTupleMass I p s:ℝ)) := by
  let b (i : Fin n) : ℝ := 1/(p i:ℝ)
  have h₀ (i : Fin n) : 0≤ b i := by unfold b; positivity
  have h₁ (i : Fin n) : b i≤1 := by
    unfold b
    exact div_le_one_of_le₀ (by exact_mod_cast hp i) (by positivity)
  let q (i : Fin n) := bernoulliNatMass (b i)
  have hq (i : Fin n) : ∀ k,0≤ q i k := bernoulliNatMass_nonneg (h₀ i) (h₁ i)
  have hmass : atomicMass (realMatrixMass (K:=↥I) q)=1 :=
    realMatrixMass_atomicMass q hq (fun i => bernoulliNatMass_atomicMass (h₀ i) (h₁ i))
  have hnonneg (x : ↥I→Fin n→ℕ) : 0≤ realMatrixMass q x :=
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hq _ _
  have hs := atomicMass_summable_of_ne_top hnonneg (by rw [hmass]; simp)
  exact atomicPush_supported_encoding _ (setTupleMatrix_injective I)
    _ _ _ hs (bernoulli_matrix_mass_eq_subset_tuple I p)
    (bernoulli_matrix_mass_eq_zero_outside I p)

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyMeasurePush.lean =====
section
namespace PomeranceSarkozy

open MeasureTheory
open scoped ENNReal

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
variable [Countable A] [MeasurableSingletonClass A] [MeasurableSingletonClass B]

/-- The push of real atom masses is the actual pushforward measure on
singletons, when the original law is a finite measure on a countable type. -/
theorem atomicPush_eq_measure_map_real (μ : Measure A) [IsFiniteMeasure μ] (f : A→B)
    (hf : Measurable f) (hS : Summable (fun a => μ.real {a})) (b : B) :
    atomicPush f (fun a => μ.real {a}) b=(μ.map f).real {b} := by
  let S : Set A := f ⁻¹' {b}
  have hs : Summable (fun a : ↥S => μ.real {a.val}) := hS.subtype S
  have hn (a : ↥S) : 0≤μ.real {a.val} := ENNReal.toReal_nonneg
  have hm : (∑' a : ↥S, μ {a.val})=μ S := by
    have hm' := tsum_measure_preimage_singleton (μ:=μ) (f:=id)
      (Set.to_countable S) (fun a _ => measurableSet_singleton a)
    simpa only [Set.preimage_id_eq,id_eq] using hm'
  have he : ENNReal.ofReal (atomicPush f (fun a => μ.real {a}) b) = μ S := by
    unfold atomicPush
    change ENNReal.ofReal (∑' a : ↥S,μ.real {a.val})=_
    rw [ENNReal.ofReal_tsum_of_nonneg hn hs]
    have hpt (a : ↥S) : ENNReal.ofReal (μ.real {a.val})=μ {a.val} :=
      ENNReal.ofReal_toReal (measure_ne_top _ _)
    simp_rw [hpt]
    exact hm
  have hnonneg : 0≤ atomicPush f (fun a => μ.real {a}) b := by
    unfold atomicPush
    exact tsum_nonneg hn
  rw [measureReal_def,Measure.map_apply hf (measurableSet_singleton b)]
  exact (ENNReal.toReal_ofReal hnonneg).symm.trans (congrArg ENNReal.toReal he)

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyPoissonCountLaw.lean =====
section
namespace PomeranceSarkozy

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

variable {J K : Type*} [Fintype J] [Fintype K]

theorem poisson_matrix_real_singleton (b : J→ℝ≥0) (x : K→J→ℕ) :
    (poissonMatrixMeasure b).real {x} =
      realMatrixMass (fun j => poissonNatMass (b j)) x := by
  rw [measureReal_def,poissonMatrixMeasure_singleton]
  unfold realMatrixMass
  simp_rw [ENNReal.toReal_prod,ENNReal.toReal_ofReal (poissonNatMass_nonneg _ _)]

theorem poisson_count_push_eq_joint_law (b : J→ℝ≥0) (x : K→ℕ) :
    atomicPush sumMatrix (realMatrixMass (fun j => poissonNatMass (b j))) x =
      (Measure.pi (fun _ : K => poissonMeasure (∑ j,b j))).real {x} := by
  let p (j : J) := poissonNatMass (b j)
  have hpos (a : K→J→ℕ) : 0≤ realMatrixMass p a := by
    unfold realMatrixMass
    exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => poissonNatMass_nonneg _ _
  have hmass := realMatrixMass_atomicMass (K:=K) p (fun j => poissonNatMass_nonneg (b j))
    (fun j => poissonNatMass_atomicMass (b j))
  have hs := atomicMass_summable_of_ne_top hpos (by rw [hmass]; simp)
  have hm : (fun y : K→J→ℕ => (poissonMatrixMeasure b).real {y})=realMatrixMass p :=
    funext (poisson_matrix_real_singleton b)
  have hX : Measurable (sumMatrix (K:=K) (J:=J)) := by unfold sumMatrix; fun_prop
  have he := atomicPush_eq_measure_map_real (poissonMatrixMeasure (K:=K) b) sumMatrix hX
    (by rw [hm]; exact hs) x
  have hmap : (poissonMatrixMeasure (K:=K) b).map sumMatrix =
      Measure.pi (fun _ : K => poissonMeasure (∑ j,b j)) :=
    (poisson_column_sums_hasLaw (K:=K) b).map_eq
  rw [hm,hmap] at he
  exact he

/-- The Bernoulli offset sum law compared to the actual independent
Poisson count vector on the full, untruncated natural-number support. -/
theorem bernoulli_to_joint_poisson_counts_le (b : J→ℝ≥0) (hb : ∀ j,(b j:ℝ)≤1) :
    atomicL1 (atomicPush (sumMatrix (K:=K)) (realMatrixMass (fun j => bernoulliNatMass (b j:ℝ))))
      (fun x : K→ℕ => (Measure.pi (fun _ : K => poissonMeasure (∑ j,b j))).real {x})
      ≤ ∑ _k : K,∑ j,ENNReal.ofReal (2*(b j:ℝ)^2) := by
  rw [← funext (poisson_count_push_eq_joint_law b)]
  exact bernoulli_poisson_offset_sums_le b hb

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyFiniteAtomic.lean =====
section
namespace PomeranceSarkozy

open scoped ENNReal BigOperators

variable {A B : Type*} [Fintype A]

/-- The real atomic distance agrees exactly with the rational finite
distance for finite sample spaces. -/
theorem atomicL1_ratCast_eq (p q : A→ℚ) :
    atomicL1 (fun a => (p a:ℝ)) (fun a => (q a:ℝ))=
      ENNReal.ofReal (finiteLawL1 p q:ℝ) := by
  unfold atomicL1 finiteLawL1
  rw [tsum_fintype,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  congr 1
  push_cast
  apply Finset.sum_congr rfl
  intro a _
  rfl

/-- Rational finite pushforward and real atomic pushforward count the
same fibers; the destination need not have finite support globally. -/
theorem atomicPush_cast_pushFiniteLaw (f : A→B) (p : A→ℚ) :
    atomicPush f (fun a => (p a:ℝ))=fun b => (pushFiniteLaw f p b:ℝ) := by
  classical
  funext b
  let _ : Fintype ↥(f ⁻¹' {b}) := Fintype.ofFinite _
  unfold atomicPush pushFiniteLaw
  rw [tsum_fintype]
  push_cast
  symm
  exact Finset.sum_subtype (p:=fun a => f a=b) (Finset.univ.filter fun a => f a=b)
    (fun a => by simp) (fun a => (p a:ℝ))

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyAtomicEvent.lean =====
section
namespace PomeranceSarkozy

open scoped ENNReal

variable {A : Type*}

theorem atomicL1_triangle (p q r : A→ℝ) :
    atomicL1 p r≤ atomicL1 p q+atomicL1 q r := by
  unfold atomicL1
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro a
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)

/-- Event probability discrepancy is bounded by the atom L1 distance
on the full support. -/
theorem atomicEvent_difference_le (p q : A→ℝ) (hps : Summable p) (hqs : Summable q)
    (hp : ∀ a,0≤ p a) (hq : ∀ a,0≤ q a) (S : Set A) :
    ENNReal.ofReal |(∑' a : ↥S,p a.val)-(∑' a : ↥S,q a.val)|≤ atomicL1 p q := by
  have hd : Summable (fun a : ↥S => |p a.val-q a.val|) := by
    apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ ((hps.add hqs).subtype S)
    intro a
    change |p a.val-q a.val|≤ p a.val+q a.val
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hp _),abs_of_nonneg (hq _)])
  have hp' : Summable (fun a : ↥S => p a.val) := hps.subtype S
  have hq' : Summable (fun a : ↥S => q a.val) := hqs.subtype S
  have hn : Summable (fun a : ↥S => ‖p a.val-q a.val‖) := by
    simpa only [Real.norm_eq_abs] using hd
  rw [← hp'.tsum_sub hq']
  calc
    _ ≤ ∑' a : ↥S, ENNReal.ofReal |p a.val-q a.val| := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hd]
      apply ENNReal.ofReal_le_ofReal
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective (f:=(Subtype.val : ↥S→A))
      Subtype.val_injective (fun a => ENNReal.ofReal |p a-q a|)

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyJointCountComparison.lean =====
section
namespace PomeranceSarkozy

open MeasureTheory ProbabilityTheory
open Finset
open scoped ENNReal NNReal BigOperators

noncomputable def arithOffsetMass (I P : Finset ℕ) (L N : ℕ) : (↥I→ℕ)→ℝ :=
  atomicPush (fun S : ↥(I×ˢP).powerset => fun h : ↥I => (offsetCounts I P S.val h).val)
    (fun S : ↥(I×ˢP).powerset => (observationLaw (arithmeticObservation (I×ˢP) L (N:=N)) S.val:ℝ))

noncomputable def modelOffsetMass (I P : Finset ℕ) : (↥I→ℕ)→ℝ :=
  atomicPush (fun S : ↥(I×ˢP).powerset => fun h : ↥I => (offsetCounts I P S.val h).val)
    (fun S : ↥(I×ˢP).powerset => (observationLaw (modelObservation (I×ˢP) (P:=P)) S.val:ℝ))

noncomputable def bernOffsetMass {n : ℕ} (I : Finset ℕ) (p : Fin n→ℕ) : (↥I→ℕ)→ℝ :=
  atomicPush (sumMatrix ∘ setTupleMatrix I) (fun s => (bernoulliTupleMass I p s:ℝ))

theorem arith_model_offset_atomic_le (I P : Finset ℕ) (L N R : ℕ) (hN : 0< N)
    (hP : ∀ p∈P,p.Prime) (hI : ∀ h∈I,∀ p∈P,h< p) (hL : ∀ h∈I,h≤ L) :
    atomicL1 (arithOffsetMass I P L N) (modelOffsetMass I P)≤
      ENNReal.ofReal (crtWindowL1Bound (I×ˢP) N R:ℝ) := by
  classical
  unfold arithOffsetMass modelOffsetMass
  refine (atomicPush_l1_le _ _ _
    (fun _ => by exact_mod_cast observationLaw_nonneg _ _)
    (fun _ => by exact_mod_cast observationLaw_nonneg _ _)
    ((hasSum_fintype _).summable) ((hasSum_fintype _).summable)).trans ?_
  rw [atomicL1_ratCast_eq]
  apply ENNReal.ofReal_le_ofReal
  have h := arithmetic_model_window_l1 (I×ˢP) P L N R hN hP
    (fun _ he => (Finset.mem_product.mp he).2)
    (fun _ he => hI _ (Finset.mem_product.mp he).1 _ (Finset.mem_product.mp he).2)
    (fun _ he => hL _ (Finset.mem_product.mp he).1)
  have he : finiteLawL1
      (fun S : ↥(I×ˢP).powerset => observationLaw (arithmeticObservation (I×ˢP) L (N:=N)) S.val)
      (fun S : ↥(I×ˢP).powerset => observationLaw (modelObservation (I×ˢP) (P:=P)) S.val)
      ≤ crtWindowL1Bound (I×ˢP) N R := by
    unfold finiteLawL1
    rw [Finset.sum_coe_sort (I×ˢP).powerset (fun S =>
      |observationLaw (arithmeticObservation (I×ˢP) L (N:=N)) S -
        observationLaw (modelObservation (I×ˢP) (P:=P)) S|)]
    exact h
  exact_mod_cast he

theorem model_bern_offset_atomic_le {n : ℕ} (I P : Finset ℕ) (e : Fin n≃↥P)
    (hP : ∀ p∈P,0< p) (hI : ∀ h∈I,∀ p∈P,h< p) :
    let p (i : Fin n) := (e i).val
    atomicL1 (modelOffsetMass I P) (bernOffsetMass I p) ≤
      ENNReal.ofReal ((∑ i,2*(I.card:ℚ)*((I.card-1:ℕ):ℚ)*(1/(p i:ℚ))^2 : ℚ):ℝ) := by
  classical
  let p (i : Fin n) := (e i).val
  let a := residueTupleMass I p (fun i => shiftResidue (p i) (hP _ (e i).property))
  let b := bernoulliTupleMass I p
  have hq : modelOffsetMass I P = atomicPush (sumMatrix ∘ setTupleMatrix I) (fun s => (a s:ℝ)) := by
    unfold modelOffsetMass
    rw [atomicPush_cast_pushFiniteLaw,atomicPush_cast_pushFiniteLaw]
    funext s
    exact congrArg (fun x : ℚ => (x:ℝ)) (congrFun (model_count_mass_eq_residue_tuple_push I P e hP hI) s)
  change atomicL1 (modelOffsetMass I P) (bernOffsetMass I p)≤_
  rw [hq]
  unfold bernOffsetMass
  have ha (s : Fin n→↥I.powerset) : 0≤(a s:ℝ) := by
    unfold a residueTupleMass
    positivity
  have hb (s : Fin n→↥I.powerset) : 0≤(b s:ℝ) := by
    unfold b bernoulliTupleMass tupleWeight bernoulliAtoms
    push_cast
    apply Finset.prod_nonneg
    intro i _
    have hpi : (1:ℝ)≤(p i:ℝ) := by exact_mod_cast hP _ (e i).property
    have hle : (1:ℝ)/(p i:ℝ)≤1 := div_le_one_of_le₀ hpi (by positivity)
    exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hle) _)
  refine (atomicPush_l1_le _ _ _ ha hb ((hasSum_fintype _).summable) ((hasSum_fintype _).summable)).trans ?_
  rw [atomicL1_ratCast_eq]
  apply ENNReal.ofReal_le_ofReal
  exact_mod_cast shift_residue_tuple_bernoulli_l1 I p
    (fun i => hP _ (e i).property) (fun h hh i => hI h hh _ (e i).property)

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyActualCountLaw.lean =====
section
namespace PomeranceSarkozy

open Finset

noncomputable def arithmeticObservationSubtype (I P : Finset ℕ) (L N : ℕ) (j : Fin N) :
    ↥(I×ˢP).powerset :=
  ⟨arithmeticObservation (I×ˢP) L j,Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩

theorem arithmeticObservation_mass_eq_uniform (I P : Finset ℕ) (L N : ℕ) :
    (fun S : ↥(I×ˢP).powerset => observationLaw (arithmeticObservation (I×ˢP) L (N:=N)) S.val)
      = uniformImageMass (arithmeticObservationSubtype I P L N) := by
  classical
  funext S
  unfold observationLaw uniformImageMass
  congr 1
  apply congrArg (fun k : ℕ => (k:ℚ))
  apply congrArg Finset.card
  ext r
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    exact Subtype.ext h
  · intro h
    exact congrArg Subtype.val h

/-- The arithmetic atom law counts the literal interval points whose
vector of shifted prime-factor counts is the specified vector. -/
theorem arithOffsetMass_eq_count_ratio (I P : Finset ℕ) (L N : ℕ) (s : ↥I→ℕ) :
    arithOffsetMass I P L N s = open Classical in
      (((Finset.univ : Finset (Fin N)).filter (fun j =>
        (fun h : ↥I => (P.filter fun p => p ∣ L+j.val-h.val).card)=s)).card:ℝ)/(N:ℝ) := by
  classical
  unfold arithOffsetMass
  rw [atomicPush_cast_pushFiniteLaw,arithmeticObservation_mass_eq_uniform,push_uniformImageMass]
  have he : ((fun S : ↥(I×ˢP).powerset => fun h : ↥I => (offsetCounts I P S.val h).val) ∘
      arithmeticObservationSubtype I P L N)
      =(fun j : Fin N => fun h : ↥I => (P.filter fun p => p ∣ L+j.val-h.val).card) := by
    funext j h
    exact offsetCounts_arithmetic I P L N j h
  rw [he]
  unfold uniformImageMass
  rw [Fintype.card_fin]
  push_cast
  rfl

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyReciprocalTail.lean =====
section
namespace PomeranceSarkozy

open Finset
open scoped BigOperators

private def reciprocalGap (k : ℕ) : ℚ :=
  1/(k:ℚ)-1/((k+1:ℕ):ℚ)

private theorem reciprocalGap_nonneg (k : ℕ) (hk : 0 < k) : 0≤ reciprocalGap k := by
  unfold reciprocalGap
  have hk' : (0:ℚ)< k := by exact_mod_cast hk
  push_cast
  exact sub_nonneg.mpr (one_div_le_one_div_of_le hk' (by linarith))

private theorem reciprocalGap_telescope (y n : ℕ) :
    (∑ i ∈ Finset.range n,reciprocalGap (y+i))=1/(y:ℚ)-1/((y+n:ℕ):ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    change 1/(y:ℚ)-1/((y+n:ℕ):ℚ)+
      (1/((y+n:ℕ):ℚ)-1/(((y+n)+1:ℕ):ℚ))=_
    abel

/-- Uniform tail bound for every finite set above a positive cutoff;
no primality estimate is needed for the reciprocal squares. -/
theorem sum_reciprocal_sq_le_cutoff (P : Finset ℕ) (y : ℕ)
    (hy : 0< y) (hP : ∀ p∈P,y< p) :
    (∑ p ∈ P,(1/(p:ℚ))^2)≤1/(y:ℚ) := by
  let N := P.sup id
  have hle (p : ℕ) (hp : p∈P) : p≤ N := Finset.le_sup (f:=id) hp
  have hinj : Set.InjOn (fun p : ℕ => p-(y+1)) (↑P : Set ℕ) := by
    intro a ha b hb he
    change a-(y+1)=b-(y+1) at he
    have ha' := hP a ha
    have hb' := hP b hb
    omega
  have hm : (P.image fun p => p-(y+1))⊆Finset.range N := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    have h1 := hP p hp
    have h2 := hle p hp
    exact Finset.mem_range.mpr (by omega)
  have hsum : (∑ p ∈ P,reciprocalGap (p-1)) =
      ∑ i ∈ (P.image fun p => p-(y+1)),reciprocalGap (y+i) := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro p hp
    have hh := hP p hp
    congr 1
    omega
  calc
    _ ≤ ∑ p ∈ P,reciprocalGap (p-1) := by
      apply Finset.sum_le_sum
      intro p hp
      have hn := hP p hp
      have hp' : (0:ℚ)< p := by exact_mod_cast (show 0< p by omega)
      have hp₁ : (0:ℚ)<(p:ℚ)-1 := by
        have hz : (1:ℚ)<(p:ℚ) := by exact_mod_cast (show 1< p by omega)
        linarith
      have hn' : p-1+1=p := by omega
      unfold reciprocalGap
      rw [hn',Nat.cast_sub (by omega : 1≤ p),Nat.cast_one]
      -- Multiply the exact identity (1/(p-1)-1/p)=1/((p-1)p).
      have he : 1/((p:ℚ)-1)-1/(p:ℚ)=1/(((p:ℚ)-1)*(p:ℚ)) := by
        field_simp; ring
      rw [he]
      rw [div_pow,one_pow]
      exact one_div_le_one_div_of_le (mul_pos hp₁ hp') (by nlinarith)
    _ ≤ ∑ i ∈ Finset.range N,reciprocalGap (y+i) := by
      rw [hsum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hm
        (fun i _ _ => reciprocalGap_nonneg _ (by omega))
    _ ≤ _ := by
      rw [reciprocalGap_telescope]
      exact sub_le_self _ (by positivity)

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyFullFiniteComparison.lean =====
section
namespace PomeranceSarkozy

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

noncomputable def reciprocalRates {n : ℕ} (p : Fin n→ℕ) (i : Fin n) : ℝ≥0 :=
  ⟨1/(p i:ℝ),by positivity⟩

noncomputable def independentPoissonOffsetMass {n : ℕ} (I : Finset ℕ) (p : Fin n→ℕ)
    (s : ↥I→ℕ) : ℝ :=
  (Measure.pi (fun _ : ↥I => poissonMeasure (∑ i,reciprocalRates p i))).real {s}

theorem bern_poisson_offset_atomic_le {n : ℕ} (I : Finset ℕ) (p : Fin n→ℕ) (hp : ∀ i,0< p i) :
    atomicL1 (bernOffsetMass I p) (independentPoissonOffsetMass I p)≤
      ∑ _h : ↥I,∑ i,ENNReal.ofReal (2*(1/(p i:ℝ))^2) := by
  have hb (i : Fin n) : (reciprocalRates p i:ℝ)≤1 := by
    unfold reciprocalRates
    exact div_le_one_of_le₀ (by exact_mod_cast hp i) (by positivity)
  unfold bernOffsetMass
  rw [← bernoulli_count_push_eq_subset_encoding I p hp]
  exact bernoulli_to_joint_poisson_counts_le (K:=↥I) (reciprocalRates p) hb

/-- End-to-end finite L1 bound on the actual shifted divisibility count
vector and a product of genuine Poisson laws. The CRT, categorical and
Poisson replacement costs are all explicit. -/
theorem arithmetic_poisson_offset_atomic_le {n : ℕ} (I P : Finset ℕ) (e : Fin n≃↥P)
    (L N R : ℕ) (hN : 0< N) (hP : ∀ p∈P,p.Prime)
    (hI : ∀ h∈I,∀ p∈P,h< p) (hL : ∀ h∈I,h≤ L) :
    let p (i : Fin n) := (e i).val
    atomicL1 (arithOffsetMass I P L N) (independentPoissonOffsetMass I p)≤
      ENNReal.ofReal (crtWindowL1Bound (I×ˢP) N R:ℝ) +
      ENNReal.ofReal ((∑ i,2*(I.card:ℚ)*((I.card-1:ℕ):ℚ)*(1/(p i:ℚ))^2 : ℚ):ℝ) +
      ∑ _h : ↥I,∑ i,ENNReal.ofReal (2*(1/(p i:ℝ))^2) := by
  classical
  let p (i : Fin n) := (e i).val
  have hp (p₀ : ℕ) (h : p₀∈P) : 0< p₀ := (hP _ h).pos
  change atomicL1 (arithOffsetMass I P L N) (independentPoissonOffsetMass I p) ≤ _
  refine (atomicL1_triangle _ (bernOffsetMass I p) _).trans ?_
  apply add_le_add
  · exact (atomicL1_triangle _ (modelOffsetMass I P) _).trans
      (add_le_add (arith_model_offset_atomic_le I P L N R hN hP hI hL)
        (model_bern_offset_atomic_le I P e hp hI))
  · exact bern_poisson_offset_atomic_le I p (fun i => hp _ (e i).property)

/-- Both distribution replacement errors are at most twice the
squared offset-window size times the reciprocal of the prime cutoff. -/
theorem distribution_replacement_error_le {n : ℕ} (I P : Finset ℕ) (e : Fin n≃↥P)
    (y : ℕ) (hy : 0< y) (hP : ∀ p∈P,y< p) :
    let p (i : Fin n) := (e i).val
    ENNReal.ofReal ((∑ i,2*(I.card:ℚ)*((I.card-1:ℕ):ℚ)*(1/(p i:ℚ))^2 : ℚ):ℝ) +
      (∑ _h : ↥I,∑ i,ENNReal.ofReal (2*(1/(p i:ℝ))^2))
      ≤ ENNReal.ofReal (2*(I.card:ℝ)^2/(y:ℝ)) := by
  classical
  let H : ℕ := I.card
  let M (p : ℕ) : ℝ := (1/(p:ℝ))^2
  let S : ℝ := ∑ i : Fin n,M (e i).val
  have hs : S≤1/(y:ℝ) := by
    have he : S=∑ p ∈ P,M p := by
      unfold S
      rw [← Finset.sum_coe_sort P M]
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [he]
    unfold M
    have hr : ((∑ p ∈ P,(1/(p:ℚ))^2:ℚ):ℝ)≤((1/(y:ℚ):ℚ):ℝ) := by
      exact_mod_cast sum_reciprocal_sq_le_cutoff P y hy hP
    push_cast at hr
    exact hr
  have hs₀ : 0≤ S := by unfold S M; positivity
  have hq : ((∑ i : Fin n,2*(I.card:ℚ)*((I.card-1:ℕ):ℚ)*
        (1/((e i).val:ℚ))^2 : ℚ):ℝ) = 2*(H:ℝ)*((H-1:ℕ):ℝ)*S := by
    unfold S M H
    push_cast
    rw [Finset.mul_sum]
  have hp : (∑ _h : ↥I,∑ i : Fin n,ENNReal.ofReal (2*M (e i).val)) =
      ENNReal.ofReal (2*(H:ℝ)*S) := by
    have hi : (∑ i : Fin n,ENNReal.ofReal (2*M (e i).val))=ENNReal.ofReal (2*S) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (f:=fun i : Fin n => 2*M (e i).val)
        (fun _ _ => by unfold M; positivity),Finset.mul_sum]
    simp_rw [hi]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg I.card)]
    congr 1
    unfold H
    ring
  change ENNReal.ofReal _+(∑ _h : ↥I,∑ i : Fin n,ENNReal.ofReal (2*M (e i).val))≤_
  rw [hq,hp,← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hsum : 2*(H:ℝ)*((H-1:ℕ):ℝ)*S+2*(H:ℝ)*S=2*(H:ℝ)^2*S := by
    by_cases hz : H=0
    · simp [hz]
    · rw [Nat.cast_sub (by omega : 1≤ H),Nat.cast_one]
      ring
  rw [hsum,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hs) (by positivity)

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyActualCountMeasure.lean =====
section
namespace PomeranceSarkozy

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

def literalOffsetCount (I P : Finset ℕ) (L N : ℕ) (j : Fin N) (h : ↥I) : ℕ :=
  (P.filter fun p => p ∣ L+j.val-h.val).card

noncomputable def arithmeticOffsetCountMeasure (I P : Finset ℕ) (L N : ℕ) : Measure (↥I→ℕ) :=
  (Measure.uniformOfFinset (Finset.univ : Finset (Fin N))).map (literalOffsetCount I P L N)

theorem arithmeticOffsetCountMeasure_real_singleton (I P : Finset ℕ) (L N : ℕ) (s : ↥I→ℕ) :
    (arithmeticOffsetCountMeasure I P L N).real {s}=arithOffsetMass I P L N s := by
  classical
  rw [measureReal_def,arithmeticOffsetCountMeasure,Measure.map_apply (.of_discrete)
    (measurableSet_singleton s),Measure.uniformOfFinset_apply,
    ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast,
    Finset.card_univ,Fintype.card_fin,arithOffsetMass_eq_count_ratio]
  congr 1
  apply congrArg (fun k : ℕ => (k:ℝ))
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_preimage,Set.mem_singleton_iff]
  rfl

/-- Direct measure-level comparison of the uniform arithmetic
sample and the true independent Poisson offset-count law. -/
theorem arithmetic_measure_poisson_count_l1 {n : ℕ} (I P : Finset ℕ) (e : Fin n≃↥P)
    (L N R y : ℕ) (hN : 0< N) (hy : 0< y)
    (hP : ∀ p∈P,p.Prime) (hPy : ∀ p∈P,y< p)
    (hI : ∀ h∈I,∀ p∈P,h< p) (hL : ∀ h∈I,h≤ L) :
    let p (i : Fin n) := (e i).val
    atomicL1 (fun s : ↥I→ℕ => (arithmeticOffsetCountMeasure I P L N).real {s})
      (fun s : ↥I→ℕ => (Measure.pi (fun _ : ↥I =>
        poissonMeasure (∑ i,reciprocalRates p i))).real {s}) ≤
      ENNReal.ofReal (crtWindowL1Bound (I×ˢP) N R:ℝ)+ENNReal.ofReal (2*(I.card:ℝ)^2/(y:ℝ)) := by
  dsimp only
  simp_rw [arithmeticOffsetCountMeasure_real_singleton]
  change atomicL1 (arithOffsetMass I P L N) (independentPoissonOffsetMass I (fun i => (e i).val))≤_
  refine (arithmetic_poisson_offset_atomic_le I P e L N R hN hP hI hL).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (distribution_replacement_error_le I P e y hy hPy)

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyStatisticBridge.lean =====
section
namespace PomeranceSarkozy

open Finset

/-- At a positive shifted integer, the literal divisibility count is the
restricted count of distinct prime factors. -/
theorem literalOffsetCount_eq_restrictedPrimeCount (I P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (L N : ℕ) (j : Fin N) (h : ↥I)
    (hh : h.val < L + j.val) :
    literalOffsetCount I P L N j h = restrictedPrimeCount P (L + j.val - h.val) := by
  unfold literalOffsetCount restrictedPrimeCount
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨hp, hdvd⟩
    exact ⟨hp, Nat.mem_primeFactors.mpr ⟨hP p hp, hdvd, (Nat.sub_pos_of_lt hh).ne'⟩⟩
  · rintro ⟨hp, hdvd⟩
    exact ⟨hp, (Nat.mem_primeFactors.mp hdvd).2.1⟩

private theorem card_filter_subtype (I : Finset ℕ)
    (p : ↥I → Prop) [DecidablePred p] (q : ℕ → Prop) [DecidablePred q]
    (heq : ∀ h : ↥I, p h ↔ q h.val) :
    ((Finset.univ : Finset ↥I).filter p).card = (I.filter q).card := by
  refine Finset.card_bij (fun h _ => h.val) ?_ ?_ ?_
  · intro h hh
    exact Finset.mem_filter.mpr ⟨h.property, (heq h).mp (Finset.mem_filter.mp hh).2⟩
  · intro h _ i _ hi
    exact Subtype.ext hi
  · intro h hh
    obtain ⟨hI, hq⟩ := Finset.mem_filter.mp hh
    exact ⟨⟨h, hI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (heq ⟨h, hI⟩).mpr hq⟩, rfl⟩

/-- Bounds the source statistic by the number of exceeding coordinates and
the size of their threshold band, assuming the two arithmetic tails are absent. -/
theorem sourceG_literal_offset_count_bounds (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (L N H B : ℕ) (j : Fin N) (hn : 1 < L + j.val)
    (hvalid : ∀ h ∈ Icc 1 H, h < L + j.val)
    (hTail : ∀ h ∈ (sourceOffsetEvents (L + j.val)).erase 0, h ≤ H)
    (hSmall : ∀ h ∈ Icc 1 H, h < L + j.val →
      distinctPrimeCount (L + j.val - h) ≤ restrictedPrimeCount P (L + j.val - h) + B) :
    let I := Icc 1 H
    let v := literalOffsetCount I P L N j
    let e := ((univ : Finset ↥I).filter fun h => h.val < v h).card
    let b := ((univ : Finset ↥I).filter fun h => v h ≤ h.val ∧ h.val < v h + B).card
    1 + e ≤ sourceG (L + j.val) ∧ sourceG (L + j.val) ≤ 1 + e + b := by
  dsimp only
  have hv (h : ↥(Icc 1 H)) := literalOffsetCount_eq_restrictedPrimeCount
    (Icc 1 H) P hP L N j h (hvalid h.val h.property)
  have he : ((univ : Finset ↥(Icc 1 H)).filter fun h =>
      h.val < literalOffsetCount (Icc 1 H) P L N j h).card =
      (truncatedOffsets P (L + j.val) H).card := by
    unfold truncatedOffsets
    apply card_filter_subtype
    intro h
    rw [hv h]
    simp only [hvalid h.val h.property, true_and]
  have hb : ((univ : Finset ↥(Icc 1 H)).filter fun h =>
      literalOffsetCount (Icc 1 H) P L N j h ≤ h.val ∧
        h.val < literalOffsetCount (Icc 1 H) P L N j h + B).card =
      (thresholdBand P (L + j.val) H B).card := by
    unfold thresholdBand
    apply card_filter_subtype
    intro h
    rw [hv h]
    simp only [hvalid h.val h.property, true_and]
  rw [he, hb]
  exact sourceG_truncation_bounds P hn H B hTail hSmall

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyNearThresholdBand.lean =====
section
namespace PomeranceSarkozy

open scoped ENNReal BigOperators

noncomputable def bandMass (p : ℕ→ℝ≥0∞) (B h : ℕ) : ℝ≥0∞ :=
  ∑' k,if h≤ k+B ∧ k≤ h+B then p k else 0

/-- An atom appears in at most 2B+1 threshold bands. This bounds the
expected count of near-threshold events without a local limit theorem. -/
theorem bandMass_tsum_le (p : ℕ→ℝ≥0∞) (B : ℕ) (hp : (∑' k,p k)=1) :
    (∑' h,bandMass p B h)≤((2*B+1:ℕ):ℝ≥0∞) := by
  unfold bandMass
  rw [ENNReal.tsum_comm]
  have he (k h : ℕ) : h≤ k+B ∧ k≤ h+B ↔ h∈Finset.Icc (k-B) (k+B) := by
    rw [Finset.mem_Icc]
    omega
  calc
    _ ≤ ∑' k,((2*B+1:ℕ):ℝ≥0∞)*p k := by
      apply ENNReal.tsum_le_tsum
      intro k
      rw [tsum_eq_sum (s:=Finset.Icc (k-B) (k+B))]
      · have hterm (h : ℕ) (hh : h∈Finset.Icc (k-B) (k+B)) :
            (if h≤ k+B ∧ k≤ h+B then p k else 0)=p k := if_pos ((he k h).mpr hh)
        rw [Finset.sum_congr rfl hterm,Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by
          exact_mod_cast (show (Finset.Icc (k-B) (k+B)).card≤2*B+1 by rw [Nat.card_Icc]; omega))
          (by positivity)
      · intro h hh
        exact if_neg (fun hh' => hh ((he k h).mp hh'))
    _ = _ := by rw [ENNReal.tsum_mul_left,hp,mul_one]

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyModelBandProbability.lean =====
section
namespace PomeranceSarkozy

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

/-- Count offsets whose observed values are within `B` of the offset threshold. -/
def nearThresholdBandCount {H : ℕ} (B : ℕ) (x : ↥(Finset.Icc 1 H) → ℕ) : ℕ :=
  (Finset.univ.filter fun h : ↥(Finset.Icc 1 H) =>
    (h : ℕ) ≤ x h + B ∧ x h ≤ (h : ℕ) + B).card

/-- The expected number of offsets in the inclusive threshold band is at most `2B + 1`.
Markov's inequality gives the stated probability bound under the Poisson product law. -/
theorem poisson_band_count_probability_le (H B : ℕ) (b : ℝ≥0) {t : ℝ} (ht : 0 < t) :
    (Measure.pi (fun _ : ↥(Finset.Icc 1 H) => poissonMeasure b)).real
      {x | t ≤ (nearThresholdBandCount B x : ℝ)} ≤ (2 * (B : ℝ) + 1) / t := by
  classical
  let K := ↥(Finset.Icc 1 H)
  let μ := Measure.pi (fun _ : K => poissonMeasure b)
  let band (h : ℕ) : Set ℕ := {k | h ≤ k + B ∧ k ≤ h + B}
  let event (h : K) : Set (K → ℕ) := Function.eval h ⁻¹' band h
  let atom (k : ℕ) : ℝ≥0∞ := poissonMeasure b {k}
  have hband (h : ℕ) : MeasurableSet (band h) := (band h).to_countable.measurableSet
  have hevent (h : K) : MeasurableSet (event h) :=
    (measurable_pi_apply h) (hband h)
  have hevent_mass (h : K) : μ (event h) = bandMass atom B h := by
    change μ (Function.eval h ⁻¹' band h) = _
    rw [← Measure.map_apply (measurable_pi_apply h) (hband h),
      (measurePreserving_eval (fun _ : K => poissonMeasure b) h).map_eq,
      ← Measure.tsum_indicator_apply_singleton _ _ (hband h)]
    simp only [bandMass, band, Set.indicator_apply, Set.mem_ofPred_eq, atom]
  have hatom : (∑' k, atom k) = 1 := by
    simpa only [Set.indicator_univ, measure_univ, atom] using
      (Measure.tsum_indicator_apply_singleton (poissonMeasure b) Set.univ MeasurableSet.univ)
  let indicator (h : K) : (K → ℕ) → ℝ≥0∞ := (event h).indicator (fun _ => 1)
  have hindicator (h : K) : Measurable (indicator h) :=
    measurable_const.indicator (hevent h)
  let count (x : K → ℕ) : ℝ≥0∞ := nearThresholdBandCount B x
  have hcount : count = fun x => ∑ h, indicator h x := by
    funext x
    simp only [count, indicator, event, band, Set.indicator_apply, Set.mem_preimage,
      Function.eval, Set.mem_ofPred_eq, Finset.sum_boole, nearThresholdBandCount]
    apply congrArg (fun n : ℕ => (n : ℝ≥0∞))
    apply congrArg Finset.card
    ext h
    simp only [Finset.mem_filter]
  have hmeas : Measurable count := by
    rw [hcount]
    exact Finset.measurable_sum _ (fun h _ => hindicator h)
  have hmean : (∫⁻ x, count x ∂μ) ≤ ((2 * B + 1 : ℕ) : ℝ≥0∞) := by
    rw [hcount, lintegral_finsetSum _ (fun h _ => hindicator h)]
    have hindicator_mass (h : K) : (∫⁻ x, indicator h x ∂μ) = μ (event h) := by
      simp [indicator, lintegral_indicator (hevent h)]
    simp only [hindicator_mass, hevent_mass]
    rw [← tsum_fintype (fun h : K => bandMass atom B h) (L := SummationFilter.unconditional K)]
    exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (bandMass atom B)).trans
      (bandMass_tsum_le atom B hatom)
  have hset : {x : K → ℕ | ENNReal.ofReal t ≤ count x} =
      {x : K → ℕ | t ≤ (nearThresholdBandCount B x : ℝ)} := by
    ext x
    simp [count, ENNReal.ofReal_le_iff_le_toReal]
  have hle := (mul_meas_ge_le_lintegral (μ := μ) hmeas (ENNReal.ofReal t)).trans hmean
  rw [hset] at hle
  have hreal := ENNReal.toReal_mono (ENNReal.natCast_ne_top (2 * B + 1)) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le, ENNReal.toReal_natCast] at hreal
  push_cast at hreal
  apply (le_div_iff₀ ht).2
  rw [mul_comm]
  exact hreal

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyOmittedPrimeDecay.lean =====
section
namespace PomeranceSarkozy

open Filter Topology

noncomputable def psBandWidth (X : ℕ) : ℕ := ⌈(Real.log (psL X))^2⌉₊

/-- The omitted-prime band is negligible at the arithmetic fluctuation scale. -/
theorem psBandWidth_quarter :
    Tendsto (fun X => ((psBandWidth X : ℝ) + 1) / (psL X)^(1 / 4 : ℝ)) atTop (𝓝 0) := by
  have hquarter : (0 : ℝ) < 1 / 4 := by norm_num
  have hsquare : Tendsto (fun X => (Real.log (psL X))^2 / (psL X)^(1 / 4 : ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_two] using
      ((isLittleO_log_rpow_rpow_atTop 2 hquarter).tendsto_div_nhds_zero).comp psL_tendsto
  have hconstant : Tendsto (fun X => 2 / (psL X)^(1 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Pi.inv_apply, div_eq_mul_inv, mul_zero] using
      (((tendsto_rpow_atTop hquarter).comp psL_tendsto).inv_tendsto_atTop).const_mul (2 : ℝ)
  have hupper := hsquare.add hconstant
  rw [add_zero] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [psL_tendsto.eventually_ge_atTop 0] with X hX using by positivity
  · filter_upwards [psL_tendsto.eventually_ge_atTop 0] with X hX
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hX _)
    have hceil := Nat.ceil_lt_add_one (sq_nonneg (Real.log (psL X)))
    change (psBandWidth X : ℝ) < (Real.log (psL X))^2 + 1 at hceil
    linarith

private theorem factorial_le_scaled_exp (a : ℝ) (k : ℕ) (ha : 0 ≤ a) :
    a^k / (k.factorial : ℝ) ≤ Real.exp (2 * a - (k : ℝ) * Real.log 2) := by
  have hpow : a^k = ((2 : ℝ)⁻¹)^k * (2 * a)^k := by
    rw [← mul_pow]
    congr 1
    ring
  calc
    a^k / (k.factorial : ℝ) = ((2 : ℝ)⁻¹)^k * ((2 * a)^k / k.factorial) := by
      rw [hpow, mul_div_assoc]
    _ ≤ ((2 : ℝ)⁻¹)^k * Real.exp (2 * a) :=
      mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (2 * a) (by positivity) k)
        (by positivity)
    _ = Real.exp (2 * a - (k : ℝ) * Real.log 2) := by
      rw [← Real.exp_log (by norm_num : 0 < (2 : ℝ)⁻¹), ← Real.exp_nat_mul, ← Real.exp_add,
        Real.log_inv]
      congr 1
      ring

/-- Summing the omitted-prime factorial bound over all offsets still gives a vanishing error. -/
theorem omitted_prime_factorial_decay (a : ℕ → ℝ) (ha : ∀ᶠ X in atTop, 0 ≤ a X)
    (hA : ∃ C : ℝ, ∀ᶠ X in atTop, a X ≤ C * Real.log (psL X)) :
    Tendsto (fun X => (psH X : ℝ) *
      (2 * (a X)^(psBandWidth X) / ((psBandWidth X).factorial : ℝ))) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hA
  let t (X : ℕ) := Real.log (psL X)
  have ht : Tendsto t atTop atTop := Real.tendsto_log_atTop.comp psL_tendsto
  have hbound := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul (20 : ℝ)
  rw [mul_zero] at hbound
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
  · filter_upwards [ha] with X hX using by positivity
  · filter_upwards [ha, hC, psL_tendsto.eventually_ge_atTop 1,
      ht.eventually_ge_atTop (max 0 ((2 * C + 2) / Real.log 2))] with X hX hCX hLX htX
    have hL : 0 < psL X := zero_lt_one.trans_le hLX
    have ht0 : 0 ≤ t X := (le_max_left _ _).trans htX
    have hthreshold : 2 * C + 2 ≤ t X * Real.log 2 :=
      (div_le_iff₀ hlog2).mp ((le_max_right _ _).trans htX)
    have hceil : (t X)^2 ≤ (psBandWidth X : ℝ) := Nat.le_ceil _
    have hexponent : t X + (2 * a X - (psBandWidth X : ℝ) * Real.log 2) ≤ -t X := by
      have hm1 := mul_le_mul_of_nonneg_right hthreshold ht0
      have hm2 := mul_le_mul_of_nonneg_right hceil hlog2.le
      change a X ≤ C * t X at hCX
      nlinarith
    have hH : (psH X : ℝ) ≤ 10 * psL X := Nat.floor_le (by positivity)
    calc
      _ = ((psH X : ℝ) * 2) * ((a X)^(psBandWidth X) / (psBandWidth X).factorial) := by ring
      _ ≤ ((psH X : ℝ) * 2) * Real.exp (2 * a X - (psBandWidth X : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left (factorial_le_scaled_exp (a X) (psBandWidth X) hX)
          (by positivity)
      _ ≤ (10 * psL X * 2) * Real.exp (2 * a X - (psBandWidth X : ℝ) * Real.log 2) := by
        gcongr
      _ = 20 * Real.exp (t X + (2 * a X - (psBandWidth X : ℝ) * Real.log 2)) := by
        rw [Real.exp_add, show Real.exp (t X) = psL X from Real.exp_log hL]
        ring
      _ ≤ 20 * Real.exp (-t X) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) (by norm_num)

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyMeasureEvent.lean =====
section
namespace PomeranceSarkozy

open MeasureTheory
open scoped ENNReal

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]

private theorem measure_as_atom_tsum (μ : Measure A) (S : Set A) :
    (∑' a : ↥S, μ {a.val})=μ S := by
  have h := tsum_measure_preimage_singleton (μ:=μ) (f:=id)
    (Set.to_countable S) (fun x _ => measurableSet_singleton x)
  simpa only [Set.preimage_id_eq,id_eq] using h

theorem measure_real_atoms_summable (μ : Measure A) [IsFiniteMeasure μ] :
    Summable (fun a => μ.real {a}) := by
  have h (a : A) : ENNReal.ofReal (μ.real {a})=μ {a} :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hm : atomicMass (fun a => μ.real {a})=μ Set.univ := by
    unfold atomicMass
    simp_rw [h]
    rw [← (Equiv.Set.univ A).tsum_eq (fun a => μ {a})]
    exact measure_as_atom_tsum μ _
  exact atomicMass_summable_of_ne_top (fun _ => ENNReal.toReal_nonneg) (hm ▸ measure_ne_top _ _)

theorem measure_real_eq_atom_tsum (μ : Measure A) [IsFiniteMeasure μ] (S : Set A) :
    (∑' a : ↥S, μ.real {a.val})=μ.real S := by
  have hS : Summable (fun a : ↥S => μ.real {a.val}) :=
    (measure_real_atoms_summable μ).subtype S
  have hnonneg (a : ↥S) : 0≤μ.real {a.val} := ENNReal.toReal_nonneg
  have h (a : ↥S) : ENNReal.ofReal (μ.real {a.val})=μ {a.val} :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have he : ENNReal.ofReal (∑' a : ↥S, μ.real {a.val})=μ S := by
    rw [ENNReal.ofReal_tsum_of_nonneg hnonneg hS]
    simp_rw [h]
    exact measure_as_atom_tsum μ S
  rw [measureReal_def]
  exact (ENNReal.toReal_ofReal (tsum_nonneg hnonneg)).symm.trans (congrArg ENNReal.toReal he)

/-- Discrepancy of any event between two genuine countable laws is
at most their atomic L1 discrepancy. -/
theorem measure_event_difference_le_atomicL1 (μ ν : Measure A)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (S : Set A) :
    ENNReal.ofReal |μ.real S-ν.real S| ≤
      atomicL1 (fun a => μ.real {a}) (fun a => ν.real {a}) := by
  have h := atomicEvent_difference_le (fun a => μ.real {a}) (fun a => ν.real {a})
    (measure_real_atoms_summable μ) (measure_real_atoms_summable ν)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg) S
  rw [measure_real_eq_atom_tsum μ S,measure_real_eq_atom_tsum ν S] at h
  exact h

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyActualCountEvents.lean =====
section
namespace PomeranceSarkozy

open ProbabilityTheory MeasureTheory
open scoped ENNReal NNReal BigOperators

theorem arithmeticOffsetCountMeasure_univ (I P : Finset ℕ) (L N : ℕ) :
    arithmeticOffsetCountMeasure I P L N Set.univ = (N:ℝ≥0∞)/(N:ℝ≥0∞) := by
  classical
  rw [arithmeticOffsetCountMeasure,Measure.map_apply (.of_discrete) MeasurableSet.univ,
    Set.preimage_univ,Measure.uniformOfFinset_apply]
  simp

instance (I P : Finset ℕ) (L N : ℕ) :
    IsFiniteMeasure (arithmeticOffsetCountMeasure I P L N) := by
  constructor
  rw [arithmeticOffsetCountMeasure_univ]
  by_cases h : N=0
  · simp [h]
  · have hN : (N:ℝ≥0∞)≠0 := by exact_mod_cast h
    rw [ENNReal.div_self hN (ENNReal.natCast_ne_top N)]
    exact ENNReal.one_lt_top

theorem arithmeticOffsetCountMeasure_isProbabilityMeasure (I P : Finset ℕ) (L N : ℕ)
    (hN : 0< N) : IsProbabilityMeasure (arithmeticOffsetCountMeasure I P L N) := by
  constructor
  rw [arithmeticOffsetCountMeasure_univ]
  exact ENNReal.div_self (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top N)

/-- The finite cutoff bound controls every event of the literal
arithmetic offset-count vector, against the independent Poisson vector. -/
theorem arithmetic_poisson_event_error_le {n : ℕ} (I P : Finset ℕ) (e : Fin n≃↥P)
    (L N R y : ℕ) (hN : 0< N) (hy : 0< y)
    (hP : ∀ p∈P,p.Prime) (hPy : ∀ p∈P,y< p)
    (hI : ∀ h∈I,∀ p∈P,h< p) (hL : ∀ h∈I,h≤ L) (A : Set (↥I→ℕ)) :
    let μ := arithmeticOffsetCountMeasure I P L N
    let p (i : Fin n) := (e i).val
    let ν := Measure.pi (fun _ : ↥I => poissonMeasure (∑ i,reciprocalRates p i))
    ENNReal.ofReal |μ.real A-ν.real A| ≤
      ENNReal.ofReal (crtWindowL1Bound (I×ˢP) N R:ℝ)+ENNReal.ofReal (2*(I.card:ℝ)^2/(y:ℝ)) := by
  dsimp only
  refine (measure_event_difference_le_atomicL1 _ _ A).trans ?_
  exact arithmetic_measure_poisson_count_l1 I P e L N R y hN hy hP hPy hI hL

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyGrowingEventBounds.lean =====
section
namespace PomeranceSarkozy

/-- A single power bounds both CRT counting errors, including the next-rank remainder. -/
theorem crtWindowL1Bound_le_growing_errors (J : Finset Incidence) (N R : ℕ) :
    (crtWindowL1Bound J N R : ℝ) ≤
      3 * (((4 * J.card + 4 : ℕ) : ℝ) ^ (R + 1) / N) +
      ((2 : ℝ) ^ (R + 1) + 1) *
        (2 * ((incidenceReciprocalMass J : ℝ) ^ (R + 1) / ((R + 1).factorial : ℝ))) := by
  let M := J.card
  let k := R + 1
  have h₁ : (2 * M + 1) ^ R ≤ (4 * M + 4) ^ k :=
    (Nat.pow_le_pow_left (by omega : 2 * M + 1 ≤ 4 * M + 4) R).trans
      (Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega))
  have h₂ : (2 ^ k + 1) * M.choose k ≤ 2 * (4 * M + 4) ^ k := by
    have hpos : 0 < 2 ^ k := by positivity
    calc
      _ ≤ (2 * 2 ^ k) * M ^ k :=
        Nat.mul_le_mul (by omega) (Nat.choose_le_pow M k)
      _ = 2 * (2 * M) ^ k := by rw [mul_pow, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)
  have r₁ : ((2 * (M : ℝ) + 1) ^ R) / N ≤ (4 * (M : ℝ) + 4) ^ k / N :=
    div_le_div_of_nonneg_right (by exact_mod_cast h₁) (by positivity)
  have r₂ : ((2 : ℝ) ^ k + 1) * (M.choose k : ℝ) / N ≤ 2 * (4 * (M : ℝ) + 4) ^ k / N :=
    div_le_div_of_nonneg_right (by exact_mod_cast h₂) (by positivity)
  unfold crtWindowL1Bound
  push_cast
  dsimp [M, k] at r₁ r₂
  simp only [div_eq_mul_inv] at r₁ r₂ ⊢
  linarith only [r₁, r₂]

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyGrowingGeometry.lean =====
section
namespace PomeranceSarkozy

open Filter Topology

@[simp] theorem psOffsets_card (X : ℕ) : (psOffsets X).card = psH X := by
  simp [psOffsets]

theorem psLength_half_le : ∀ᶠ X : ℕ in atTop, (X : ℝ) / 2 ≤ (psLength X : ℝ) := by
  filter_upwards [eventually_ge_atTop 4] with X hX
  have hx : (4 : ℝ) ≤ X := by exact_mod_cast hX
  have hs : Real.sqrt X ≤ (X : ℝ) / 2 := (Real.sqrt_le_left (by positivity)).2 (by
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ X) (sub_nonneg.mpr hx)])
  have hc := Nat.ceil_lt_add_one (Real.sqrt_nonneg (X : ℝ))
  have hle : psStart X ≤ X + 1 := by
    apply Nat.ceil_le.mpr
    push_cast
    linarith
  rw [psLength, Nat.cast_sub hle, Nat.cast_add_one]
  change _ ≤ _ - (⌈Real.sqrt (X : ℝ)⌉₊ : ℝ)
  linarith

theorem psH_le_psStart : ∀ᶠ X : ℕ in atTop, psH X ≤ psStart X := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1 / 10)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    psL_tendsto.eventually_ge_atTop 0, eventually_ge_atTop 1] with X hx hL hX
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ X by exact_mod_cast hX)
  simp only [Real.norm_eq_abs, abs_of_nonneg hlog, ← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hx
  have h₁ := Real.log_le_self hlog
  have h₂ := Nat.floor_le (show 0 ≤ 10 * psL X by positivity)
  have h₃ := Nat.le_ceil (Real.sqrt (X : ℝ))
  change Real.log (Real.log X) ≤ Real.log X at h₁
  change psL X ≤ Real.log X at h₁
  exact_mod_cast (show (⌊10 * psL X⌋₊ : ℝ) ≤ (⌈Real.sqrt (X : ℝ)⌉₊ : ℝ) by linarith)

theorem psH_le_psY : ∀ᶠ X : ℕ in atTop, psH X ≤ psY X := by
  filter_upwards [psL_tendsto.eventually_ge_atTop 10] with X hx
  apply Nat.floor_mono
  have h : 10 * psL X ≤ psL X ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (by linarith : 0 ≤ psL X)]
  exact h.trans (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 6))

theorem psPrimes_card_le (X : ℕ) : ((psPrimes X).card : ℝ) ≤ psZ X := by
  have h : (psPrimes X).card ≤ ⌊psZ X⌋₊ := by
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (Real.rpow_nonneg (by positivity) _))

/-- The categorical and Poisson replacement errors vanish at the specified prime cutoff. -/
theorem growing_replacement_error_tendsto :
    Tendsto (fun X : ℕ => 2 * ((psOffsets X).card : ℝ)^2 / (psY X : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun X => by positivity) _
    (show Tendsto (fun X : ℕ => 200 / psL X) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop psL_tendsto)
  filter_upwards [psL_tendsto.eventually_ge_atTop 10] with X hx
  have hpos : 0 < psL X := by linarith
  have hH : (psH X : ℝ) ≤ 10 * psL X := Nat.floor_le (by positivity)
  have hc : (10:ℝ)^3 ≤ psL X ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
  have hf := Nat.lt_floor_add_one (psL X ^ 6)
  have hy : psL X ^ 3 ≤ (psY X : ℝ) := by
    change _ ≤ (⌊psL X ^ 6⌋₊ : ℝ)
    nlinarith [sq_nonneg (psL X ^ 3 - 1)]
  have hp : 0 < (psY X : ℝ) := lt_of_lt_of_le (pow_pos hpos _) hy
  rw [psOffsets_card, div_le_div_iff₀ hp hpos]
  have hb := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ psH X) hH 2) hpos.le
  nlinarith

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyGrowingCRT.lean =====
section
namespace PomeranceSarkozy

open Filter Topology

private theorem growing_crt_card_numerator_le_sqrt (M : ℕ → ℕ)
    (hM : ∀ᶠ X in atTop, (M X : ℝ) ≤ (psH X : ℝ) * psZ X) :
    ∀ᶠ X in atTop, ((4 * M X + 4 : ℕ) : ℝ) ^ (psR X + 1) ≤ Real.sqrt (X : ℝ) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpoly := ((Real.isLittleO_pow_log_id_atTop (n := 4)).comp_tendsto hlog).bound
    (show (0 : ℝ) < 1 / 352 by norm_num)
  filter_upwards [hM, psL_tendsto.eventually_ge_atTop 2, eventually_ge_atTop (1 : ℕ), hpoly]
    with X hMX hL hX hpolyX
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have hL0 : 0 < psL X := by linarith
  have hL3 : 8 ≤ psL X ^ 3 := by
    simpa only [show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL 3
  change ‖psL X ^ 4‖ ≤ (1 / 352 : ℝ) * ‖Real.log (X : ℝ)‖ at hpolyX
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hL0.le _), abs_of_nonneg hlogX]
    at hpolyX
  have hH : (psH X : ℝ) ≤ 10 * psL X := Nat.floor_le (by positivity)
  have hZ : 1 ≤ psZ X := Real.one_le_rpow hX1 (by positivity)
  have hZ0 : 0 < psZ X := by linarith
  let B : ℝ := ((4 * M X + 4 : ℕ) : ℝ)
  have hB1 : 1 ≤ B := by
    unfold B
    exact_mod_cast (show 1 ≤ 4 * M X + 4 by omega)
  have hB0 : 0 < B := by linarith
  have hB : B ≤ (44 * psL X) * psZ X := by
    have hm := hMX.trans (mul_le_mul_of_nonneg_right hH hZ0.le)
    have hLZ : 1 ≤ psL X * psZ X := one_le_mul_of_one_le_of_one_le (by linarith) hZ
    dsimp [B]
    push_cast
    nlinarith only [hm, hLZ]
  have hlogZ : Real.log (psZ X) = (1 / psL X ^ 6) * Real.log (X : ℝ) :=
    Real.log_rpow hX0 _
  have hlogB : Real.log B ≤ 44 * psL X + (1 / psL X ^ 6) * Real.log (X : ℝ) := by
    calc
      Real.log B ≤ Real.log ((44 * psL X) * psZ X) := Real.log_le_log hB0 hB
      _ ≤ _ := by
        rw [Real.log_mul (by positivity : 44 * psL X ≠ 0) hZ0.ne', hlogZ]
        exact add_le_add (Real.log_le_self (by positivity : 0 ≤ 44 * psL X)) le_rfl
  have hr : ((psR X + 1 : ℕ) : ℝ) ≤ 2 * psL X ^ 3 := by
    have hr' : (psR X : ℝ) ≤ psL X ^ 3 := Nat.floor_le (pow_nonneg hL0.le _)
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hcoeff : 2 / psL X ^ 3 ≤ (1 / 4 : ℝ) :=
    (div_le_iff₀ (pow_pos hL0 _)).mpr (by linarith)
  have hlogbound : Real.log (B ^ (psR X + 1)) ≤ (1 / 2) * Real.log (X : ℝ) := by
    rw [Real.log_pow]
    calc
      _ ≤ (2 * psL X ^ 3) * (44 * psL X + (1 / psL X ^ 6) * Real.log (X : ℝ)) :=
        mul_le_mul hr hlogB (Real.log_nonneg hB1) (by positivity)
      _ = 88 * psL X ^ 4 + (2 / psL X ^ 3) * Real.log (X : ℝ) := by
        field_simp
        ring
      _ ≤ (1 / 2) * Real.log (X : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hcoeff hlogX
        linarith only [hpolyX, h]
  change B ^ (psR X + 1) ≤ Real.sqrt (X : ℝ)
  apply (Real.log_le_log_iff (by positivity) (Real.sqrt_pos.2 hX0)).mp
  rw [Real.sqrt_eq_rpow, Real.log_rpow hX0]
  exact hlogbound

/-- The CRT cardinality error vanishes with the growing offsets, prime cutoff and order. -/
theorem growing_crt_card_error_tendsto (M : ℕ → ℕ)
    (hM : ∀ᶠ X in atTop, (M X : ℝ) ≤ (psH X : ℝ) * psZ X) :
    Tendsto (fun X : ℕ => ((4 * M X + 4 : ℕ) : ℝ) ^ (psR X + 1) / (psLength X : ℝ))
      atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun X : ℕ => Real.sqrt (X : ℝ)) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hbound : Tendsto (fun X : ℕ => 2 * (Real.sqrt (X : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hsqrt.inv_tendsto_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hbound
  filter_upwards [growing_crt_card_numerator_le_sqrt M hM, psLength_half_le,
    eventually_gt_atTop (0 : ℕ)] with X hnum hlength hX
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hlength0 : (0 : ℝ) < psLength X := (half_pos hX0).trans_le hlength
  calc
    _ ≤ Real.sqrt (X : ℝ) / (psLength X : ℝ) := div_le_div_of_nonneg_right hnum hlength0.le
    _ ≤ Real.sqrt (X : ℝ) / ((X : ℝ) / 2) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (half_pos hX0) hlength
    _ = _ := by rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, Real.sqrt_div_self]

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyGrowingFactorial.lean =====
section
namespace PomeranceSarkozy

open Filter Topology

private theorem factorial_error_le_geometric {a : ℝ} {k : ℕ}
    (ha : 0 ≤ a) (hk : 0 < k) (hcontrol : 4 * a * Real.exp 1 ≤ (k : ℝ)) :
    ((2 : ℝ)^k + 1) * (2 * (a^k / (k.factorial : ℝ))) ≤ 4 * (1 / 2 : ℝ)^k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have htwo : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
  have hbase : (2 * a / k) * Real.exp 1 ≤ (1 / 2 : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hkR]
    linarith
  calc
    ((2 : ℝ)^k + 1) * (2 * (a^k / (k.factorial : ℝ)))
        ≤ (2 * (2 : ℝ)^k) * (2 * (a^k / (k.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 4 * ((2 * a)^k / (k.factorial : ℝ)) := by rw [mul_pow]; ring
    _ = 4 * ((2 * a / k)^k * ((k : ℝ)^k / k.factorial)) := by
      rw [div_pow]
      field_simp
    _ ≤ 4 * ((2 * a / k)^k * Real.exp k) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp k hkR.le k) (by positivity))
        (by norm_num)
    _ = 4 * (((2 * a / k) * Real.exp 1)^k) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_one]
    _ ≤ 4 * (1 / 2 : ℝ)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) (by norm_num)

/-- The factorial cutoff absorbs the combinatorial amplification for mean `O((log log X)²)`. -/
theorem growing_factorial_error_tendsto (a : ℕ → ℝ) (ha : ∀ᶠ X in atTop, 0 ≤ a X)
    (hA : ∃ C : ℝ, ∀ᶠ X in atTop, a X ≤ C * (psL X)^2) :
    Tendsto (fun X : ℕ => ((2 : ℝ)^(psR X + 1) + 1) *
      (2 * ((a X)^(psR X + 1) / ((psR X + 1).factorial : ℝ)))) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hA
  have hfloor (X : ℕ) : (psL X)^3 < ((psR X + 1 : ℕ) : ℝ) := by
    simpa [psR] using Nat.lt_floor_add_one ((psL X)^3)
  have hk : Tendsto (fun X => psR X + 1) atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [psL_tendsto.eventually_ge_atTop (max 1 (N : ℝ))] with X hX
    have hL : 1 ≤ psL X := (le_max_left _ _).trans hX
    have hN : (N : ℝ) ≤ psL X := (le_max_right _ _).trans hX
    exact_mod_cast hN.trans ((le_self_pow₀ hL (by decide : (3 : ℕ) ≠ 0)).trans (hfloor X).le)
  have hgeo := ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1)).comp hk).const_mul (4 : ℝ)
  rw [mul_zero] at hgeo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeo ?_ ?_
  · filter_upwards [ha] with X hX using by positivity
  · filter_upwards [ha, hC, psL_tendsto.eventually_ge_atTop (4 * C * Real.exp 1)]
      with X hX hCX hL
    apply factorial_error_le_geometric hX (Nat.succ_pos _)
    calc
      4 * a X * Real.exp 1 ≤ 4 * (C * (psL X)^2) * Real.exp 1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCX (by norm_num))
          (Real.exp_pos _).le
      _ = (4 * C * Real.exp 1) * (psL X)^2 := by ring
      _ ≤ psL X * (psL X)^2 := mul_le_mul_of_nonneg_right hL (sq_nonneg _)
      _ = (psL X)^3 := by ring
      _ ≤ ((psR X + 1 : ℕ) : ℝ) := (hfloor X).le

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyGrowingEvent.lean =====
section
namespace PomeranceSarkozy

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private theorem product_incidence_mass (X : ℕ) :
    (incidenceReciprocalMass (psOffsets X ×ˢ psPrimes X) : ℝ) =
      (psH X : ℝ) * (psRate X : ℝ) := by
  unfold incidenceReciprocalMass psRate
  push_cast
  simp [Finset.sum_product]

private theorem crtWindowL1Bound_nonneg (J : Finset Incidence) (N R : ℕ) :
    0 ≤ (crtWindowL1Bound J N R : ℝ) := by
  have hm : 0 ≤ incidenceReciprocalMass J := Finset.sum_nonneg fun _ _ => by positivity
  unfold crtWindowL1Bound
  positivity

/-- For the literal offset/primes rectangle, all terms of the explicit CRT bound vanish. -/
theorem growing_crt_window_error_tendsto :
    Tendsto (fun X : ℕ =>
      (crtWindowL1Bound (psOffsets X ×ˢ psPrimes X) (psLength X) (psR X) : ℝ))
      atTop (𝓝 0) := by
  let J := fun X => psOffsets X ×ˢ psPrimes X
  have hM : ∀ᶠ X : ℕ in atTop, ((J X).card : ℝ) ≤ (psH X : ℝ) * psZ X := by
    filter_upwards with X
    simp only [J, Finset.card_product, psOffsets_card, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (psPrimes_card_le X) (by positivity)
  have ha : ∀ᶠ X : ℕ in atTop, 0 ≤ (incidenceReciprocalMass (J X) : ℝ) := by
    filter_upwards with X
    rw [show (incidenceReciprocalMass (J X) : ℝ) = _ from product_incidence_mass X]
    positivity
  have hA : ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, (incidenceReciprocalMass (J X) : ℝ) ≤ C * psL X^2 := by
    refine ⟨20, ?_⟩
    filter_upwards [psRate_le, psL_tendsto.eventually_ge_atTop 0] with X hrate hL
    have hH : (psH X : ℝ) ≤ 10 * psL X := Nat.floor_le (by positivity)
    have h := mul_le_mul hH hrate (by positivity) (by positivity)
    rw [show (incidenceReciprocalMass (J X) : ℝ) = _ from product_incidence_mass X]
    linarith
  have hc := (growing_crt_card_error_tendsto (fun X => (J X).card) hM).const_mul 3
  have hf := growing_factorial_error_tendsto _ ha hA
  exact squeeze_zero' (.of_forall fun X => crtWindowL1Bound_nonneg _ _ _)
    (.of_forall fun X => crtWindowL1Bound_le_growing_errors _ _ _)
    (by simpa only [mul_zero, add_zero] using hc.add hf)

/-- Every moving event of the shifted arithmetic prime counts has asymptotically the
same probability as under genuinely independent Poisson variables of the retained rate. -/
theorem growing_arithmetic_poisson_event (A : (X : ℕ) → Set (↥(psOffsets X) → ℕ)) :
    Tendsto (fun X : ℕ =>
      (arithmeticOffsetCountMeasure (psOffsets X) (psPrimes X) (psStart X) (psLength X)).real (A X) -
      (Measure.pi (fun _ : ↥(psOffsets X) => poissonMeasure (psRate X))).real (A X))
      atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply squeeze_zero' (.of_forall fun _ => abs_nonneg _) _
    (by simpa only [add_zero] using growing_crt_window_error_tendsto.add growing_replacement_error_tendsto)
  filter_upwards [psH_le_psY, psH_le_psStart, psLength_half_le,
    eventually_ge_atTop 1, psL_tendsto.eventually_ge_atTop 1] with X hHY hHS hhalf hX hL
  let e := (psPrimes X).equivFin.symm
  have hN : 0 < psLength X := by
    have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
    exact_mod_cast (show 0 < (psLength X : ℝ) by linarith)
  have hY : 0 < psY X := Nat.floor_pos.mpr (one_le_pow₀ hL)
  have hprime (p) (hp : p ∈ psPrimes X) : p.Prime := (Finset.mem_filter.mp hp).2
  have hPy (p) (hp : p ∈ psPrimes X) : psY X < p :=
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have hrate : (∑ i, reciprocalRates (fun i => (e i).val) i) = psRate X := by
    unfold psRate
    rw [← Finset.sum_coe_sort (psPrimes X) (fun p : ℕ => (p : ℝ≥0)⁻¹)]
    apply Fintype.sum_equiv e
    intro i
    apply NNReal.eq
    simp [reciprocalRates, one_div]
    rfl
  have hb := arithmetic_poisson_event_error_le (psOffsets X) (psPrimes X) e
    (psStart X) (psLength X) (psR X) (psY X) hN hY hprime hPy
    (fun h hh p hp => ((Finset.mem_Icc.mp hh).2.trans hHY).trans_lt (hPy p hp))
    (fun h hh => (Finset.mem_Icc.mp hh).2.trans hHS) (A X)
  dsimp only at hb
  rw [hrate, ← ENNReal.ofReal_add (crtWindowL1Bound_nonneg _ _ _) (by positivity)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (crtWindowL1Bound_nonneg _ _ _) (by positivity))).mp hb

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyDiscardedOffsets.lean =====
section
namespace PomeranceSarkozy

open Finset Filter
open scoped Topology

/-- Every prime that can divide a positive integer in the sample. -/
def discardedOffsetPrimes (X : ℕ) : Finset ℕ :=
  (Icc 0 X).filter Nat.Prime

theorem discardedOffsetPrimeMass_eq_sum (X : ℕ) :
    (reciprocalPrimeMass (discardedOffsetPrimes X) : ℝ) =
      ∑ p ∈ Icc 0 X with p.Prime, (1 : ℝ) / (p : ℝ) := by
  unfold reciprocalPrimeMass discardedOffsetPrimes
  push_cast
  simp only [one_div]

/-- Samples on which an offset beyond `H` contributes to the source count. -/
noncomputable def discardedOffsetSamples (start X H : ℕ) : Finset ℕ := by
  classical
  exact (Icc start X).filter fun n => ∃ h ∈ sourceOffsetEvents n, H < h

theorem mem_discardedOffsetSamples {start X H n : ℕ} :
    n ∈ discardedOffsetSamples start X H ↔
      n ∈ Icc start X ∧ ∃ h ∈ sourceOffsetEvents n, H < h := by
  classical
  rw [discardedOffsetSamples, Finset.mem_filter]

private theorem restrictedPrimeCount_all {m X : ℕ} (hm : m ≤ X) :
    restrictedPrimeCount (discardedOffsetPrimes X) m = distinctPrimeCount m := by
  unfold restrictedPrimeCount distinctPrimeCount
  congr 1
  apply Finset.inter_eq_right.mpr
  intro p hp
  obtain ⟨hprime, hdvd, hm0⟩ := Nat.mem_primeFactors.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨Nat.zero_le p, (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd).trans hm⟩, hprime⟩

/-- The literal discarded-offset event is bounded by the sum of shifted factorial tails. -/
theorem discardedOffset_fraction_le_factorial (start X H : ℕ)
    (hN : 0 < (Icc start X).card) (hHalf : X ≤ 2 * (Icc start X).card) :
    ((discardedOffsetSamples start X H).card : ℚ) / (Icc start X).card ≤
      ∑ h ∈ Ioc H X, 2 * (reciprocalPrimeMass (discardedOffsetPrimes X)) ^ (h + 1) /
        ((h + 1).factorial : ℚ) := by
  classical
  let tail := fun h => primeTailSamples (discardedOffsetPrimes X) start X h (h + 1)
  have hsub : discardedOffsetSamples start X H ⊆ (Ioc H X).biUnion tail := by
    intro n hn
    obtain ⟨hnI, h, hh, hH⟩ := mem_discardedOffsetSamples.mp hn
    obtain ⟨hhn, hhω⟩ := mem_sourceOffsetEvents.mp hh
    have hnX := (Finset.mem_Icc.mp hnI).2
    apply Finset.mem_biUnion.mpr
    refine ⟨h, Finset.mem_Ioc.mpr ⟨hH, hhn.le.trans hnX⟩, Finset.mem_filter.mpr ⟨hnI, hhn, ?_⟩⟩
    rw [restrictedPrimeCount_all ((Nat.sub_le n h).trans hnX)]
    exact hhω
  have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    _ ≤ ((∑ h ∈ Ioc H X, (tail h).card : ℕ) : ℚ) / (Icc start X).card :=
      div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = ∑ h ∈ Ioc H X, arithmeticTailProbability (discardedOffsetPrimes X) start X h (h + 1) := by
      simp only [Nat.cast_sum, Finset.sum_div, arithmeticTailProbability, tail]
    _ ≤ _ := Finset.sum_le_sum fun h _ =>
      primeTail_probability_le_two_factorial (discardedOffsetPrimes X)
        (fun p hp => (Finset.mem_filter.mp hp).2) start X h (h + 1) hN hHalf

/-- Failure probability for the uniform sample on `[ceil (sqrt X), X]`. -/
noncomputable def discardedOffsetProbability (X H : ℕ) : ℝ :=
  ((discardedOffsetSamples ⌈Real.sqrt (X : ℝ)⌉₊ X H).card : ℝ) /
    (Icc ⌈Real.sqrt (X : ℝ)⌉₊ X).card

private theorem sqrtSample_card (X : ℕ) (hX : 4 ≤ X) :
    0 < (Icc ⌈Real.sqrt (X : ℝ)⌉₊ X).card ∧
      X ≤ 2 * (Icc ⌈Real.sqrt (X : ℝ)⌉₊ X).card := by
  let start := ⌈Real.sqrt (X : ℝ)⌉₊
  have hX' : (4 : ℝ) ≤ X := by exact_mod_cast hX
  have hs : Real.sqrt (X : ℝ) ≤ (X : ℝ) / 2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hX₀ : 0 ≤ (X : ℝ) := by positivity
    nlinarith only [mul_nonneg (sub_nonneg.mpr hX') hX₀]
  have hstart : start ≤ X := Nat.ceil_le.mpr (hs.trans (by linarith))
  have hstart' : (start : ℝ) ≤ (X : ℝ) / 2 + 1 :=
    (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le.trans (add_le_add_left hs 1)
  change 0 < (Icc start X).card ∧ X ≤ 2 * (Icc start X).card
  have hhalf : (X : ℝ) ≤ 2 * ((Icc start X).card : ℝ) := by
    rw [Nat.card_Icc, Nat.cast_sub (by omega : start ≤ X + 1), Nat.cast_add, Nat.cast_one]
    linarith
  exact ⟨by rw [Nat.card_Icc]; omega, by exact_mod_cast hhalf⟩

theorem discardedOffsetProbability_le_factorial (X H : ℕ) (hX : 4 ≤ X) :
    discardedOffsetProbability X H ≤
      ∑ h ∈ Ioc H X, 2 * (reciprocalPrimeMass (discardedOffsetPrimes X) : ℝ) ^ (h + 1) /
        ((h + 1).factorial : ℝ) := by
  obtain ⟨hp, hh⟩ := sqrtSample_card X hX
  unfold discardedOffsetProbability
  have hrat := discardedOffset_fraction_le_factorial ⌈Real.sqrt (X : ℝ)⌉₊ X H hp hh
  have hreal := (Rat.cast_le (K := ℝ)).mpr hrat
  push_cast at hreal
  exact hreal

private theorem factorialTail_le_geometric (μ : ℝ) (a : ℕ) (hμ : 0 ≤ μ)
    (ha : 0 < a) (hm : 5 * μ ≤ (a : ℝ)) :
    μ ^ a / (a.factorial : ℝ) ≤ (3 / 5 : ℝ) ^ a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb : μ / (a : ℝ) ≤ 1 / 5 := (div_le_iff₀ ha').mpr (by linarith)
  calc
    _ = (μ / (a : ℝ)) ^ a * ((a : ℝ) ^ a / (a.factorial : ℝ)) := by
      rw [← mul_div_assoc, ← mul_pow, div_mul_cancel₀ _ ha'.ne']
    _ ≤ (μ / (a : ℝ)) ^ a * Real.exp (a : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (a : ℝ) (by positivity) a) (by positivity)
    _ = (μ / (a : ℝ) * Real.exp 1) ^ a := by rw [mul_pow, ← Real.exp_nat_mul, mul_one]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      calc
        _ ≤ (1 / 5 : ℝ) * 3 :=
          mul_le_mul hb Real.exp_one_lt_three.le (Real.exp_nonneg _) (by positivity)
        _ = _ := by norm_num

/-- A geometric bound independent of the number of candidate discarded offsets. -/
theorem discardedOffsetProbability_le_geometric (X H : ℕ) (hX : 4 ≤ X)
    (hm : 5 * (reciprocalPrimeMass (discardedOffsetPrimes X) : ℝ) ≤ (H : ℝ) + 1) :
    discardedOffsetProbability X H ≤ 3 * (3 / 5 : ℝ) ^ (H + 1) := by
  let μ : ℝ := reciprocalPrimeMass (discardedOffsetPrimes X)
  let q : ℝ := 3 / 5
  have hμ : 0 ≤ μ := by unfold μ reciprocalPrimeMass; positivity
  have hI : Ioc H X = Ico (H + 1) (X + 1) := by
    ext h
    simp only [mem_Ioc, mem_Ico]
    omega
  calc
    _ ≤ ∑ h ∈ Ioc H X, 2 * μ ^ (h + 1) / ((h + 1).factorial : ℝ) :=
      discardedOffsetProbability_le_factorial X H hX
    _ ≤ ∑ h ∈ Ioc H X, 2 * q ^ (h + 1) := by
      apply Finset.sum_le_sum
      intro h hh
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hH : (H : ℝ) ≤ h := by exact_mod_cast (Finset.mem_Ioc.mp hh).1.le
      exact factorialTail_le_geometric μ (h + 1) hμ (by omega) (by push_cast; linarith)
    _ = 2 * q * ∑ h ∈ Ico (H + 1) (X + 1), q ^ h := by
      rw [hI, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      rw [pow_succ]
      ring
    _ ≤ 2 * q * (q ^ (H + 1) / (1 - q)) := by
      apply mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one ?_ ?_) <;> norm_num [q]
    _ = _ := by dsimp [q]; ring

/-- Under the eventual prime-mass and cutoff bounds, discarded offsets occur with
vanishing probability in the actual uniform arithmetic sample. -/
theorem discardedOffsetProbability_tendsto (L : ℕ → ℝ) (H : ℕ → ℕ)
    (hL : Tendsto L atTop atTop)
    (hμ : ∀ᶠ X in atTop, (reciprocalPrimeMass (discardedOffsetPrimes X) : ℝ) ≤ 2 * L X)
    (hH : ∀ᶠ X in atTop, 10 * L X ≤ (H X : ℝ) + 1) :
    Tendsto (fun X => discardedOffsetProbability X (H X)) atTop (𝓝 0) := by
  have hh : Tendsto (fun X => H X + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [hL.eventually_ge_atTop ((k : ℝ) / 10), hH] with X hX hx
    exact_mod_cast (show (k : ℝ) ≤ ((H X + 1 : ℕ) : ℝ) by push_cast; linarith)
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num : (3 / 5 : ℝ) < 1)).comp hh
  have hbound : Tendsto (fun X => 3 * (3 / 5 : ℝ) ^ (H X + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using hpow.const_mul 3
  refine squeeze_zero' (Eventually.of_forall fun _ => by unfold discardedOffsetProbability; positivity)
    ?_ hbound
  filter_upwards [eventually_ge_atTop (4 : ℕ), hμ, hH] with X hx hm hh
  exact discardedOffsetProbability_le_geometric X (H X) hx (by linarith)

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyGrowingDiscardedOffsets.lean =====
section
namespace PomeranceSarkozy

open Filter
open scoped Topology

/-- Offsets beyond the growing cutoff contribute with vanishing probability
under the literal uniform sample from `ceil (sqrt X)` to `X`. -/
theorem growing_discarded_offset_probability :
    Tendsto (fun X => discardedOffsetProbability X (psH X)) atTop (𝓝 0) := by
  apply discardedOffsetProbability_tendsto psL psH psL_tendsto
  · obtain ⟨B, hB⟩ := primeReciprocalSum_logLog_bounded
    filter_upwards [eventually_ge_atTop (2 : ℕ), psL_tendsto.eventually_ge_atTop B] with X hX hLX
    have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
    have hmass := (abs_le.mp (hB (X : ℝ) hX')).2
    change primeReciprocalSum (X : ℝ) - psL X ≤ B at hmass
    rw [discardedOffsetPrimeMass_eq_sum]
    simpa [primeReciprocalSum] using (show primeReciprocalSum (X : ℝ) ≤ 2 * psL X by linarith)
  · exact Eventually.of_forall fun X => (Nat.lt_floor_add_one (10 * psL X)).le

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyOmittedPrimeMass.lean =====
section
namespace PomeranceSarkozy

open Filter Finset Topology

def psAllPrimes (X : ℕ) : Finset ℕ := (Icc 0 X).filter Nat.Prime

noncomputable def psOmittedPrimes (X : ℕ) : Finset ℕ := psAllPrimes X \ psPrimes X

private theorem psPrimes_subset_psAllPrimes {X : ℕ} (hX : 1 ≤ X) (hL : 1 ≤ psL X) :
    psPrimes X ⊆ psAllPrimes X := by
  have hpow : 1 ≤ psL X ^ 6 := one_le_pow₀ hL
  have hZ : psZ X ≤ (X : ℝ) := by
    unfold psZ
    apply Real.rpow_le_self_of_one_le (by exact_mod_cast hX)
    exact (div_le_iff₀ (zero_lt_one.trans_le hpow)).mpr (by simpa using hpow)
  have hfloor : ⌊psZ X⌋₊ ≤ X := by simpa using Nat.floor_mono hZ
  intro p hp
  obtain ⟨hi, hprime⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le p,
    (mem_Ioc.mp hi).2.trans hfloor⟩, hprime⟩

private theorem psOmittedPrimeMass_add_psRate {X : ℕ} (h : psPrimes X ⊆ psAllPrimes X) :
    (reciprocalPrimeMass (psOmittedPrimes X) : ℝ) + (psRate X : ℝ) =
      primeReciprocalSum (X : ℝ) := by
  unfold reciprocalPrimeMass psOmittedPrimes psRate primeReciprocalSum
  push_cast
  simp only [Nat.floor_natCast, one_div]
  exact sum_sdiff (f := fun p : ℕ => (p : ℝ)⁻¹) h

/-- The omitted primes up to the sample bound have total reciprocal mass O(log log log X). -/
theorem psOmittedPrimeMass_bound : ∃ C : ℝ, ∀ᶠ X in atTop,
    (reciprocalPrimeMass (psOmittedPrimes X) : ℝ) ≤ C * Real.log (psL X) := by
  obtain ⟨B, hB⟩ := primeReciprocalSum_logLog_bounded
  obtain ⟨C, hC⟩ := psRate_approx
  refine ⟨C + |B|, ?_⟩
  filter_upwards [hC, psL_tendsto.eventually_ge_atTop (Real.exp 1),
    eventually_ge_atTop (2 : ℕ)] with X hr hL hX
  have hlog : 1 ≤ Real.log (psL X) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hL
  have hsub : psPrimes X ⊆ psAllPrimes X := psPrimes_subset_psAllPrimes
    (by omega) ((Real.one_le_exp (by norm_num)).trans hL)
  have hMertens := (abs_le.mp (hB X (by exact_mod_cast hX))).2
  change primeReciprocalSum (X : ℝ) - psL X ≤ B at hMertens
  rw [← psOmittedPrimeMass_add_psRate hsub] at hMertens
  have hB' : B ≤ |B| * Real.log (psL X) :=
    (le_abs_self B).trans (le_mul_of_one_le_right (abs_nonneg B) hlog)
  rw [add_mul]
  linarith [(abs_le.mp hr).1]

/-- For a sample point up to X, every prime factor is retained or omitted. -/
theorem distinctPrimeCount_le_restricted_add_omitted (X m : ℕ) (hm : m ≤ X) :
    distinctPrimeCount m ≤ restrictedPrimeCount (psPrimes X) m +
      restrictedPrimeCount (psOmittedPrimes X) m := by
  have hcover : m.primeFactors ⊆ (psPrimes X ∩ m.primeFactors) ∪
      (psOmittedPrimes X ∩ m.primeFactors) := by
    intro p hp
    by_cases hkeep : p ∈ psPrimes X
    · exact mem_union_left _ (mem_inter.mpr ⟨hkeep, hp⟩)
    · have hall : p ∈ psAllPrimes X := mem_filter.mpr
        ⟨mem_Icc.mpr ⟨Nat.zero_le p, (Nat.le_of_mem_primeFactors hp).trans hm⟩,
          Nat.prime_of_mem_primeFactors hp⟩
      exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hall, hkeep⟩, hp⟩)
  exact (card_le_card hcover).trans (card_union_le _ _)

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyOmittedPrimeEvent.lean =====
section
namespace PomeranceSarkozy

open Classical Filter Finset Topology

/-- Samples at which an allowed offset loses more than the band width. -/
noncomputable def psOmittedBad (X : ℕ) : Finset ℕ :=
  (Icc (psStart X) X).filter fun n => ∃ h ∈ psOffsets X, h < n ∧
    restrictedPrimeCount (psPrimes X) (n - h) + psBandWidth X < distinctPrimeCount (n - h)

private theorem psOmittedMass_nonneg (X : ℕ) :
    0 ≤ (reciprocalPrimeMass (psOmittedPrimes X) : ℝ) := by
  exact_mod_cast (show 0 ≤ reciprocalPrimeMass (psOmittedPrimes X) from by
    unfold reciprocalPrimeMass
    positivity)

/-- The finite union over offsets is controlled by the omitted-prime factorial bound. -/
theorem omitted_prime_event_count_le (X : ℕ) :
    ((psOmittedBad X).card : ℝ) ≤ (psH X : ℝ) * (X : ℝ) *
      ((reciprocalPrimeMass (psOmittedPrimes X) : ℝ)^(psBandWidth X) /
        ((psBandWidth X).factorial : ℝ)) := by
  let tail (h : ℕ) := primeTailSamples (psOmittedPrimes X) (psStart X) X h (psBandWidth X)
  have hprime : ∀ p ∈ psOmittedPrimes X, Nat.Prime p := by
    intro p hp
    unfold psOmittedPrimes at hp
    have hp' := (mem_sdiff.mp hp).1
    unfold psAllPrimes at hp'
    exact (mem_filter.mp hp').2
  have hsub : psOmittedBad X ⊆ (psOffsets X).biUnion tail := by
    intro n hn
    obtain ⟨hnI, h, hh, hshift, hbad⟩ := mem_filter.mp hn
    refine mem_biUnion.mpr ⟨h, hh, mem_filter.mpr ⟨hnI, hshift, ?_⟩⟩
    have hpart := distinctPrimeCount_le_restricted_add_omitted X (n - h)
      ((Nat.sub_le n h).trans (mem_Icc.mp hnI).2)
    omega
  have htail (h : ℕ) : ((tail h).card : ℝ) ≤
      (X : ℝ) * (reciprocalPrimeMass (psOmittedPrimes X) : ℝ)^(psBandWidth X) /
        ((psBandWidth X).factorial : ℝ) := by
    dsimp only [tail]
    exact_mod_cast primeTail_factorial_count (psOmittedPrimes X) hprime (psStart X) X h
      (psBandWidth X)
  calc
    _ ≤ ∑ h ∈ psOffsets X, ((tail h).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _h ∈ psOffsets X, (X : ℝ) *
        (reciprocalPrimeMass (psOmittedPrimes X) : ℝ)^(psBandWidth X) /
          ((psBandWidth X).factorial : ℝ) := sum_le_sum fun h _ => htail h
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, psOffsets_card]
      ring

/-- In the growing sample, the fraction of points with an omitted-prime error tends to zero. -/
theorem omitted_prime_event_tendsto :
    Tendsto (fun X : ℕ => ((((Icc (psStart X) X).filter fun n =>
      ∃ h ∈ psOffsets X, h < n ∧ restrictedPrimeCount (psPrimes X) (n - h) + psBandWidth X <
        distinctPrimeCount (n - h)).card : ℝ) / (psLength X : ℝ))) atTop (𝓝 0) := by
  change Tendsto (fun X : ℕ => ((psOmittedBad X).card : ℝ) / (psLength X : ℝ)) atTop (𝓝 0)
  let a (X : ℕ) : ℝ := reciprocalPrimeMass (psOmittedPrimes X)
  have ha (X : ℕ) : 0 ≤ a X := psOmittedMass_nonneg X
  have hdecay := omitted_prime_factorial_decay a (Eventually.of_forall ha) psOmittedPrimeMass_bound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay ?_ ?_
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [psLength_half_le, eventually_ge_atTop (1 : ℕ)] with X hHalf hX
    have hX' : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
    have hN : (0 : ℝ) < psLength X := by linarith
    apply (div_le_iff₀ hN).mpr
    calc
      _ ≤ (psH X : ℝ) * (X : ℝ) * (a X^(psBandWidth X) / (psBandWidth X).factorial) :=
        omitted_prime_event_count_le X
      _ ≤ (psH X : ℝ) * (2 * (psLength X : ℝ)) *
          (a X^(psBandWidth X) / (psBandWidth X).factorial) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          (div_nonneg (pow_nonneg (ha X) _) (by positivity))
      _ = _ := by ring

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyArithmeticTruncation.lean =====
section
namespace PomeranceSarkozy

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Classical

/-- The restricted prime counts of a single arithmetic sample. -/
def sourceOffsetCountVector (I P : Finset ℕ) (n : ℕ) : ↥I → ℕ :=
  fun h => restrictedPrimeCount P (n - h.val)

private theorem literalOffsetCount_eq_sourceOffsetCountVector (I P : Finset ℕ) (L N : ℕ)
    (j : Fin N) (hP : ∀ p ∈ P, p.Prime) (hI : ∀ h ∈ I, h < L) :
    literalOffsetCount I P L N j = sourceOffsetCountVector I P (L + j.val) := by
  funext h
  exact literalOffsetCount_eq_restrictedPrimeCount I P hP L N j h
    ((hI h.val h.property).trans_le (Nat.le_add_right _ _))

/-- The arithmetic window is exactly the uniform law on its consecutive sample indices. -/
theorem sourceWindowSample_eq_map_window (X : ℕ) :
    (sourceWindowSample X : Measure ℕ) =
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin (psLength X)))).map
        (fun j => psStart X + j.val) := by
  let L := psStart X
  let N := psLength X
  have hL : L ≤ X := ceil_sqrt_le_nat X
  have hN : N = X + 1 - L := rfl
  ext A hA
  change Measure.uniformOfFinset (Icc L X) A =
    ((Measure.uniformOfFinset (Finset.univ : Finset (Fin N))).map
      (fun j => L + j.val)) A
  rw [Measure.map_apply (.of_discrete) hA, Measure.uniformOfFinset_apply,
    Measure.uniformOfFinset_apply, Finset.card_univ, Fintype.card_fin, Nat.card_Icc]
  change ((((Icc L X).filter fun n => n ∈ A).card : ℕ) : ℝ≥0∞) / N =
    ((((Finset.univ : Finset (Fin N)).filter fun j => L + j.val ∈ A).card : ℕ) : ℝ≥0∞) / N
  congr 2
  symm
  refine Finset.card_bij (fun j _ => L + j.val) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by have := j.isLt; omega⟩, (Finset.mem_filter.mp hj).2⟩
  · intro j _ k _ he
    exact Fin.ext (by omega)
  · intro n hn
    obtain ⟨hnI, hnA⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnL, hnX⟩ := Finset.mem_Icc.mp hnI
    let j : Fin N := ⟨n - L, by omega⟩
    have he : L + j.val = n := by dsimp [j]; omega
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ hnA⟩, he⟩

/-- The literal count-vector law uses the same arithmetic window as `sourceWindowSample`. -/
theorem sourceWindowSample_offsetCount_event (X : ℕ) (I P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hI : ∀ h ∈ I, h < psStart X)
    (A : Set (↥I → ℕ)) :
    (sourceWindowSample X : Measure ℕ).real (sourceOffsetCountVector I P ⁻¹' A) =
      (arithmeticOffsetCountMeasure I P (psStart X) (psLength X)).real A := by
  rw [sourceWindowSample_eq_map_window, measureReal_def, measureReal_def,
    arithmeticOffsetCountMeasure, Measure.map_apply (.of_discrete) (Set.to_countable _).measurableSet,
    Measure.map_apply (.of_discrete) A.to_countable.measurableSet]
  congr 2
  ext j
  change sourceOffsetCountVector I P (psStart X + j.val) ∈ A ↔
      literalOffsetCount I P (psStart X) (psLength X) j ∈ A
  rw [literalOffsetCount_eq_sourceOffsetCountVector _ _ _ _ j hP hI]

/-- Number of coordinates exceeding their own offset threshold, plus the zero offset. -/
def offsetThresholdStatistic {I : Finset ℕ} (x : ↥I → ℕ) : ℕ :=
  1 + (Finset.univ.filter fun h : ↥I => h.val < x h).card

/-- On a sample above every offset, the truncated arithmetic statistic is the count-vector statistic. -/
theorem offsetThresholdStatistic_sourceOffsetCountVector (P : Finset ℕ) (n H : ℕ)
    (hH : H < n) :
    offsetThresholdStatistic (sourceOffsetCountVector (Icc 1 H) P n) =
      1 + (truncatedOffsets P n H).card := by
  unfold offsetThresholdStatistic truncatedOffsets
  congr 1
  refine Finset.card_bij (fun h _ => h.val) ?_ ?_ ?_
  · intro h hm
    exact Finset.mem_filter.mpr ⟨h.property, (Finset.mem_Icc.mp h.property).2.trans_lt hH,
      (Finset.mem_filter.mp hm).2⟩
  · intro h _ k _ hk
    exact Subtype.ext hk
  · intro h hh
    obtain ⟨hI, _, hw⟩ := Finset.mem_filter.mp hh
    exact ⟨⟨h, hI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩

/-- The error between the original and the truncated arithmetic counts. -/
noncomputable def sourceTruncationError (X n : ℕ) : ℝ :=
  (sourceG n : ℝ) - (1 + (truncatedOffsets (psPrimes X) n (psH X)).card : ℕ)

/-- Real probabilities of events under the finite sample only depend on its support. -/
private theorem sourceWindowSample_real_le_of_subset_on_window (X : ℕ) (A B : Set ℕ)
    (hAB : ∀ n ∈ Icc (psStart X) X, n ∈ A → n ∈ B) :
    (sourceWindowSample X : Measure ℕ).real A ≤ (sourceWindowSample X : Measure ℕ).real B := by
  rw [sourceWindowSample_real, sourceWindowSample_real]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hSub : ((Icc (psStart X) X).filter fun n => n ∈ A) ⊆
      ((Icc (psStart X) X).filter fun n => n ∈ B) := by
    intro n hn
    obtain ⟨hWindow, hA⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hWindow, hAB n hWindow hA⟩
  exact_mod_cast Finset.card_le_card hSub

/-- The probability of a large truncation error is at most the sum of the three bad-event
probabilities in the written proof. This finite step uses the exact original arithmetic count. -/
theorem sourceTruncation_error_event_le (X B : ℕ) {s t : ℝ} (hs : 0 < s)
    (hStart : 1 < psStart X) :
    (sourceWindowSample X : Measure ℕ).real {n | t ≤ |sourceTruncationError X n / s|} ≤
      (sourceWindowSample X : Measure ℕ).real
        {n | ∃ h ∈ sourceOffsetEvents n, psH X < h} +
      (sourceWindowSample X : Measure ℕ).real
        {n | ∃ h ∈ psOffsets X, h < n ∧
          restrictedPrimeCount (psPrimes X) (n - h) + B < distinctPrimeCount (n - h)} +
      (sourceWindowSample X : Measure ℕ).real
        {n | t * s ≤ ((thresholdBand (psPrimes X) n (psH X) B).card : ℝ)} := by
  let μ : Measure ℕ := sourceWindowSample X
  let A : Set ℕ := {n | ∃ h ∈ sourceOffsetEvents n, psH X < h}
  let C : Set ℕ := {n | ∃ h ∈ psOffsets X, h < n ∧
    restrictedPrimeCount (psPrimes X) (n - h) + B < distinctPrimeCount (n - h)}
  let D : Set ℕ := {n | t * s ≤ ((thresholdBand (psPrimes X) n (psH X) B).card : ℝ)}
  change μ.real _ ≤ μ.real A + μ.real C + μ.real D
  calc
    _ ≤ μ.real ((A ∪ C) ∪ D) := by
      apply sourceWindowSample_real_le_of_subset_on_window
      intro n hn hError
      by_cases hnA : n ∈ A
      · exact Or.inl (Or.inl hnA)
      by_cases hnC : n ∈ C
      · exact Or.inl (Or.inr hnC)
      have hn1 := hStart.trans_le (Finset.mem_Icc.mp hn).1
      have hTail (h : ℕ) (hh : h ∈ (sourceOffsetEvents n).erase 0) : h ≤ psH X :=
        le_of_not_gt fun hgt => hnA ⟨h, (Finset.mem_erase.mp hh).2, hgt⟩
      have hSmall (h : ℕ) (hh : h ∈ Icc 1 (psH X)) (hhn : h < n) :
          distinctPrimeCount (n - h) ≤ restrictedPrimeCount (psPrimes X) (n - h) + B :=
        le_of_not_gt fun hgt => hnC ⟨h, hh, hhn, hgt⟩
      obtain ⟨hlo, hhi⟩ := sourceG_truncation_bounds (psPrimes X) hn1 (psH X) B hTail hSmall
      have hlo' : 0 ≤ sourceTruncationError X n := by
        unfold sourceTruncationError
        exact sub_nonneg.mpr (by exact_mod_cast hlo)
      have hhi' : sourceTruncationError X n ≤ (thresholdBand (psPrimes X) n (psH X) B).card := by
        unfold sourceTruncationError
        apply sub_le_iff_le_add.mpr
        rw [add_comm]
        exact_mod_cast hhi
      change t ≤ |sourceTruncationError X n / s| at hError
      rw [abs_of_nonneg (div_nonneg hlo' hs.le)] at hError
      exact Or.inr (((le_div_iff₀ hs).mp hError).trans hhi')
    _ ≤ μ.real A + μ.real C + μ.real D :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le A C) le_rfl)

theorem psWindowStart_gt : ∀ᶠ X in atTop, 1 < psStart X ∧ psH X < psStart X := by
  have hLog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1 / 20)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hLog,
    psL_tendsto.eventually_ge_atTop 0, eventually_gt_atTop (1 : ℕ)] with X hlog hL hX
  have hXr : (1 : ℝ) < X := by exact_mod_cast hX
  have hlogX := Real.log_nonneg hXr.le
  simp only [Real.norm_eq_abs, abs_of_nonneg hlogX, ← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hlog
  have hLlog : psL X ≤ Real.log X := Real.log_le_self hlogX
  have hfloor := Nat.floor_le (show 0 ≤ 10 * psL X by positivity)
  have hceil := Nat.le_ceil (Real.sqrt (X : ℝ))
  have hsqrt : 1 < Real.sqrt (X : ℝ) := by simpa using Real.sqrt_lt_sqrt (zero_le_one : (0 : ℝ) ≤ 1) hXr
  constructor
  · exact_mod_cast hsqrt.trans_le hceil
  · change ⌊10 * psL X⌋₊ < ⌈Real.sqrt (X : ℝ)⌉₊
    exact_mod_cast (show (⌊10 * psL X⌋₊ : ℝ) < (⌈Real.sqrt (X : ℝ)⌉₊ : ℝ) by linarith)

private theorem thresholdBand_card_le_vector (P : Finset ℕ) (n H B : ℕ) :
    (thresholdBand P n H B).card ≤
      nearThresholdBandCount B (sourceOffsetCountVector (Icc 1 H) P n) := by
  let e : ↥(Icc 1 H) ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let S := Finset.univ.filter fun h : ↥(Icc 1 H) =>
    h.val ≤ restrictedPrimeCount P (n - h.val) + B ∧
      restrictedPrimeCount P (n - h.val) ≤ h.val + B
  have hSub : thresholdBand P n H B ⊆ S.map e := by
    intro h hh
    obtain ⟨hI, _, hlow, hhigh⟩ := Finset.mem_filter.mp hh
    refine Finset.mem_map.mpr ⟨⟨h, hI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact ⟨hhigh.le, hlow.trans (Nat.le_add_right _ _)⟩
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_map] at hCard
  convert hCard using 1
  unfold nearThresholdBandCount
  congr 1

/-- Pushforward events of the truncated arithmetic count are exact count-vector events. -/
theorem sourceWindowSample_truncatedCount_event (X : ℕ) (hH : psH X < psStart X)
    (A : Set ℕ) :
    (sourceWindowSample X : Measure ℕ).real
      {n | 1 + (truncatedOffsets (psPrimes X) n (psH X)).card ∈ A} =
      (arithmeticOffsetCountMeasure (psOffsets X) (psPrimes X) (psStart X) (psLength X)).real
        (offsetThresholdStatistic ⁻¹' A) := by
  have hP (p : ℕ) (hp : p ∈ psPrimes X) : p.Prime := (Finset.mem_filter.mp hp).2
  have hI (h : ℕ) (hh : h ∈ psOffsets X) : h < psStart X :=
    (Finset.mem_Icc.mp hh).2.trans_lt hH
  rw [← sourceWindowSample_offsetCount_event X (psOffsets X) (psPrimes X) hP hI,
    sourceWindowSample_real, sourceWindowSample_real]
  congr 2
  apply congrArg Finset.card
  ext n
  simp only [Finset.mem_filter, Set.mem_ofPred_eq, Set.mem_preimage]
  refine and_congr_right_iff.mpr fun hn => ?_
  rw [psOffsets, offsetThresholdStatistic_sourceOffsetCountVector (psPrimes X) n (psH X)
    (hH.trans_le (Finset.mem_Icc.mp hn).1)]

/-- The probability of a large arithmetic threshold band is bounded by its count-vector event. -/
theorem sourceWindowSample_band_probability_le (X B : ℕ) (t : ℝ) (hH : psH X < psStart X) :
    (sourceWindowSample X : Measure ℕ).real
      {n | t ≤ ((thresholdBand (psPrimes X) n (psH X) B).card : ℝ)} ≤
      (arithmeticOffsetCountMeasure (psOffsets X) (psPrimes X) (psStart X) (psLength X)).real
        {x | t ≤ (nearThresholdBandCount B x : ℝ)} := by
  have hP (p : ℕ) (hp : p ∈ psPrimes X) : p.Prime := (Finset.mem_filter.mp hp).2
  have hI (h : ℕ) (hh : h ∈ psOffsets X) : h < psStart X :=
    (Finset.mem_Icc.mp hh).2.trans_lt hH
  rw [← sourceWindowSample_offsetCount_event X (psOffsets X) (psPrimes X) hP hI]
  apply sourceWindowSample_real_le_of_subset_on_window
  intro n _ hn
  change t ≤ ((thresholdBand (psPrimes X) n (psH X) B).card : ℝ) at hn
  change t ≤ (nearThresholdBandCount B (sourceOffsetCountVector (psOffsets X) (psPrimes X) n) : ℝ)
  exact hn.trans (by exact_mod_cast thresholdBand_card_le_vector (psPrimes X) n (psH X) B)

/-- If the two arithmetic tails vanish and the count-vector event comparison holds,
the actual arithmetic count and the truncated count differ by `oₚ(L^(1/4))`. -/
theorem sourceTruncation_error_tendsto_of_events
    (hTail : Tendsto (fun X => (sourceWindowSample X : Measure ℕ).real
      {n | ∃ h ∈ sourceOffsetEvents n, psH X < h}) atTop (𝓝 0))
    (hSmall : Tendsto (fun X => (sourceWindowSample X : Measure ℕ).real
      {n | ∃ h ∈ psOffsets X, h < n ∧
        restrictedPrimeCount (psPrimes X) (n - h) + psBandWidth X < distinctPrimeCount (n - h)})
      atTop (𝓝 0))
    (hCompare : ∀ A : (X : ℕ) → Set (↥(psOffsets X) → ℕ),
      Tendsto (fun X =>
        (arithmeticOffsetCountMeasure (psOffsets X) (psPrimes X) (psStart X) (psLength X)).real (A X) -
          (Measure.pi (fun _ : ↥(psOffsets X) => poissonMeasure (psRate X))).real (A X)) atTop (𝓝 0))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun X => (sourceWindowSample X : Measure ℕ).real
      {n | t ≤ |sourceTruncationError X n / (psL X)^(1 / 4 : ℝ)|}) atTop (𝓝 0) := by
  let s (X : ℕ) : ℝ := (psL X)^(1 / 4 : ℝ)
  let A (X : ℕ) : Set (↥(psOffsets X) → ℕ) :=
    {v | t * s X ≤ (nearThresholdBandCount (psBandWidth X) v : ℝ)}
  let arith (X : ℕ) : ℝ :=
    (arithmeticOffsetCountMeasure (psOffsets X) (psPrimes X) (psStart X) (psLength X)).real (A X)
  let model (X : ℕ) : ℝ :=
    (Measure.pi (fun _ : ↥(psOffsets X) => poissonMeasure (psRate X))).real (A X)
  have hs : ∀ᶠ X in atTop, 0 < s X :=
    (psL_tendsto.eventually_gt_atTop 0).mono fun _ hx => Real.rpow_pos_of_pos hx _
  have hwidth : Tendsto (fun X => (2 * (psBandWidth X : ℝ) + 1) / (t * s X)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun X => (2 / t) * (((psBandWidth X : ℝ) + 1) / s X)) atTop (𝓝 0) := by
      simpa only [mul_zero] using psBandWidth_quarter.const_mul (2 / t)
    refine squeeze_zero' (hs.mono fun X hX => by positivity) ?_ hupper
    filter_upwards [hs] with X hX
    rw [div_mul_eq_div_div_swap]
    calc
      (2 * (psBandWidth X : ℝ) + 1) / s X / t ≤ 2 * ((psBandWidth X : ℝ) + 1) / s X / t :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hX.le) ht.le
      _ = (2 / t) * (((psBandWidth X : ℝ) + 1) / s X) := by ring
  have hModel : Tendsto model atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hwidth
    filter_upwards [hs] with X hX
    exact poisson_band_count_probability_le (psH X) (psBandWidth X) (psRate X) (mul_pos ht hX)
  have hArith : Tendsto arith atTop (𝓝 0) := by
    have h := (hCompare A).add hModel
    simpa only [arith, model, sub_add_cancel, add_zero] using h
  have hUpper := (hTail.add hSmall).add hArith
  simp only [add_zero] at hUpper
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hUpper
  filter_upwards [hs, psWindowStart_gt] with X hX hstart
  exact (sourceTruncation_error_event_le X (psBandWidth X) hX hstart.1).trans
    (add_le_add le_rfl (sourceWindowSample_band_probability_le X (psBandWidth X) (t * s X) hstart.2))

/-- The quarter-scale discrepancy between the original arithmetic statistic and its
prime-and-offset truncation tends to zero in probability on the literal sample window. -/
theorem sourceTruncation_error_tendsto {t : ℝ} (ht : 0 < t) :
    Tendsto (fun X => (sourceWindowSample X : Measure ℕ).real
      {n | t ≤ |sourceTruncationError X n / (psL X)^(1 / 4 : ℝ)|}) atTop (𝓝 0) := by
  refine sourceTruncation_error_tendsto_of_events ?_ ?_ growing_arithmetic_poisson_event ht
  · have hEvent (X : ℕ) : (sourceWindowSample X : Measure ℕ).real
          {n | ∃ h ∈ sourceOffsetEvents n, psH X < h} = discardedOffsetProbability X (psH X) := by
      rw [sourceWindowSample_real, discardedOffsetProbability, Nat.card_Icc]
      congr 2
      apply congrArg Finset.card
      ext n
      let E : Set ℕ := {m | ∃ h ∈ sourceOffsetEvents m, psH X < h}
      exact (@Finset.mem_filter ℕ (fun m => m ∈ E) (fun m => Classical.propDecidable (m ∈ E))
        (Icc (psStart X) X) n).trans mem_discardedOffsetSamples.symm
    simpa only [hEvent] using growing_discarded_offset_probability
  · simpa only [sourceWindowSample_real, Set.mem_ofPred_eq, psStart, psLength] using
      omitted_prime_event_tendsto

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozyThresholdTransfer.lean =====
section
namespace PomeranceSarkozy

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical

/-- The arithmetic statistic whose prime and offset cutoffs are used in the model. -/
noncomputable def sourceTruncatedScaled (X n : ℕ) : ℝ :=
  (((1 + (truncatedOffsets (psPrimes X) n (psH X)).card : ℕ) : ℝ) - psL X) /
    (psL X) ^ (1 / 4 : ℝ)

theorem offsetThresholdStatistic_cast (I : Finset ℕ) (x : ↥I → ℕ) :
    (offsetThresholdStatistic x : ℝ) = 1 + thresholdVectorCount I x := by
  simp only [offsetThresholdStatistic, Nat.cast_add, Nat.cast_one, thresholdVectorCount,
    Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]

private noncomputable def thresholdNormalized (X : ℕ) (x : ↥(psOffsets X) → ℕ) : ℝ :=
  (thresholdVectorCount (psOffsets X) x - (psL X - 1)) / (psL X)^(1/4 : ℝ)

/-- Event identity on the literal upper window before the Poisson comparison. -/
theorem sourceTruncatedScaled_event (X : ℕ) (hs : psH X < psStart X) (A : Set ℝ)
    (hA : MeasurableSet A) :
    ((sourceWindowSample X).map (f := (sourceTruncatedScaled X)) Measurable.of_discrete.aemeasurable : Measure ℝ).real A =
      (arithmeticOffsetCountMeasure (psOffsets X) (psPrimes X) (psStart X) (psLength X)).real
        ((fun x ↦ (thresholdVectorCount (psOffsets X) x - (psL X - 1)) /
          (psL X)^(1/4 : ℝ)) ⁻¹' A) := by
  have hprime (p : ℕ) (hp : p ∈ psPrimes X) : p.Prime := (Finset.mem_filter.mp hp).2
  have hI (h : ℕ) (hh : h ∈ psOffsets X) : h < psStart X := (Finset.mem_Icc.mp hh).2.trans_lt hs
  rw [← sourceWindowSample_offsetCount_event X _ _ hprime hI]
  rw [measureReal_def, ProbabilityMeasure.map_apply' _ Measurable.of_discrete.aemeasurable hA,
    ← measureReal_def, sourceWindowSample_real, sourceWindowSample_real]
  congr 2
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro n hn
  have hlo : psStart X ≤ n := (Finset.mem_Icc.mp hn).1
  have he := offsetThresholdStatistic_sourceOffsetCountVector (psPrimes X) n (psH X) (hs.trans_le hlo)
  have her := congrArg (fun k : ℕ ↦ (k : ℝ)) he
  change sourceTruncatedScaled X n ∈ A ↔ thresholdNormalized X
    (sourceOffsetCountVector (psOffsets X) (psPrimes X) n) ∈ A
  suffices eq : sourceTruncatedScaled X n =
      thresholdNormalized X (sourceOffsetCountVector (psOffsets X) (psPrimes X) n) by rw [eq]
  unfold sourceTruncatedScaled thresholdNormalized
  congr 1
  rw [← her, offsetThresholdStatistic_cast]
  unfold psOffsets
  ring

/-- A growing comparison holding for moving vector events transfers the
Poisson threshold law to the arithmetic truncated statistic. -/
theorem sourceTruncatedScaled_weak_limit {Z : ProbabilityMeasure ℝ}
    (hmodel : Tendsto (fun X ↦ poissonThresholdScaledLaw (psOffsets X) (psRate X)
      (psL X - 1) ((psL X)^(1/4 : ℝ))) atTop (𝓝 Z))
    (hs : ∀ᶠ X in atTop, psH X < psStart X)
    (hcmp : ∀ E : (X : ℕ) → Set (↥(psOffsets X) → ℕ), Tendsto (fun X ↦
      (arithmeticOffsetCountMeasure (psOffsets X) (psPrimes X) (psStart X) (psLength X)).real (E X) -
      (Measure.pi (fun _ : ↥(psOffsets X) ↦ poissonMeasure (psRate X))).real (E X)) atTop (𝓝 0)) :
    Tendsto (fun X ↦ (sourceWindowSample X).map (f := (sourceTruncatedScaled X)) Measurable.of_discrete.aemeasurable) atTop (𝓝 Z) := by
  apply weak_limit_of_event_error hmodel
  intro A hA
  refine (hcmp (fun X ↦ thresholdNormalized X ⁻¹' A)).congr' ?_
  filter_upwards [hs] with X hX
  rw [sourceTruncatedScaled_event X hX A hA]
  congr 1
  unfold poissonThresholdScaledLaw
  rw [measureReal_def, measureReal_def]
  exact congrArg ENNReal.toReal (Measure.map_apply Measurable.of_discrete hA).symm

end PomeranceSarkozy
end

-- ===== from lean/Conjectures/PomeranceSarkozySourceFluctuations.lean =====
section
namespace PomeranceSarkozy

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical

/-- On the positive uniform sample, the quarter-root fluctuation of the
literal arithmetic count converges to the centered Gaussian of variance 1/√π. -/
theorem source_arithmetic_quarter_gaussian :
    Tendsto (fun X : ℕ ↦ (sourceFullSample X).map (f := (fun n : ℕ ↦
      ((sourceG n : ℝ) - Real.log (Real.log n)) / (Real.log (Real.log n)) ^ (1 / 4 : ℝ))) Measurable.of_discrete.aemeasurable)
      atTop (𝓝 (⟨gaussianReal 0 (Real.toNNReal (1 / Real.sqrt Real.pi)), inferInstance⟩ :
        ProbabilityMeasure ℝ)) := by
  apply sourceFullSample_weak_limit_of_window
  apply sourceWindow_normalization_weak_limit
  let f (X n : ℕ) := ((sourceG n : ℝ) - psL X) / (psL X) ^ (1 / 4 : ℝ)
  apply weak_limit_of_row_perturbation sourceWindowSample sourceTruncatedScaled f
    (fun _ ↦ .of_discrete) (fun _ ↦ .of_discrete)
    (sourceTruncatedScaled_weak_limit growing_model_threshold_gaussian
      (psWindowStart_gt.mono (fun _ h ↦ h.2)) growing_arithmetic_poisson_event)
  intro δ hδ
  let bad (X : ℕ) := {n | δ < dist (sourceTruncatedScaled X n) (f X n)}
  have hreal : Tendsto (fun X ↦ (sourceWindowSample X : Measure ℕ).real (bad X)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ measureReal_nonneg) _ (sourceTruncation_error_tendsto hδ)
    intro X
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro n hn
    have he : dist (sourceTruncatedScaled X n) (f X n) =
        |sourceTruncationError X n / (psL X)^(1/4 : ℝ)| := by
      rw [dist_comm, Real.dist_eq]
      unfold sourceTruncationError sourceTruncatedScaled f
      congr 1
      ring
    exact (lt_of_lt_of_eq hn he).le
  have hun (X : ℕ) : ENNReal.ofReal ((sourceWindowSample X : Measure ℕ).real (bad X)) =
      (sourceWindowSample X : Measure ℕ) (bad X) := ofReal_measureReal (measure_ne_top _ _)
  simpa only [hun, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal

/-- At the square-root scale, the empirical probability of each positive
absolute deviation tends to zero. -/
theorem source_sqrt_converges_in_probability (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun X : ℕ ↦ (((Finset.Icc 1 X).filter fun n ↦
      ε < |((sourceG n : ℝ) - Real.log (Real.log n)) / Real.sqrt (Real.log (Real.log n))|).card : ℝ) /
      X) atTop (𝓝 0) :=
  source_sqrt_converges_in_probability_of_quarter_weak_limit source_arithmetic_quarter_gaussian ε hε

end PomeranceSarkozy
end

open Prove2MePrimeFactorFluctuations

open scoped BigOperators

/-! Bridge (new for this port): the platform's `proportion`, `quarterRoot` and `gaussianCDF` are
the empirical distribution function of the repository's quarter-root statistic and the
distribution function of `gaussianReal 0 (1 / √π)`; the portmanteau theorem (the limit law has
no atoms, so `Set.Iic t` has a null frontier) turns the weak limit into convergence at `t`. -/
open MeasureTheory ProbabilityTheory Filter Topology in
theorem solution (t : ℝ) :
    Filter.Tendsto (fun X : ℕ => proportion X {n | quarterRoot n ≤ t})
      Filter.atTop (nhds (gaussianCDF t)) := by
  have h := PomeranceSarkozy.source_arithmetic_quarter_gaussian
  have hv0 : Real.toNNReal (1 / Real.sqrt Real.pi) ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  have hfr : (gaussianReal 0 (Real.toNNReal (1 / Real.sqrt Real.pi))) (frontier (Set.Iic t)) = 0 := by
    rw [frontier_Iic]
    haveI := nullSingletonClass_gaussianReal (μ := 0) hv0
    exact measure_singleton t
  have h2 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hfr
  have h3 := (ENNReal.tendsto_toReal
    (measure_ne_top (gaussianReal 0 (Real.toNNReal (1 / Real.sqrt Real.pi))) (Set.Iic t))).comp h2
  have hlim : ((gaussianReal 0 (Real.toNNReal (1 / Real.sqrt Real.pi))) (Set.Iic t)).toReal =
      gaussianCDF t := by
    rw [gaussianReal_apply_eq_integral _ hv0, ENNReal.toReal_ofReal
      (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ x)]
    unfold gaussianCDF
    have hc : ((Real.toNNReal (1 / Real.sqrt Real.pi) : NNReal) : ℝ) = (Real.sqrt Real.pi)⁻¹ := by
      rw [Real.coe_toNNReal _ (by positivity), one_div]
    simp only [gaussianPDFReal, hc, sub_zero]
  rw [← hlim]
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
  simp only [Function.comp_apply]
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply Measurable.of_discrete measurableSet_Iic,
    ← measureReal_def, PomeranceSarkozy.sourceFullSample_real hX]
  unfold proportion
  congr 3

