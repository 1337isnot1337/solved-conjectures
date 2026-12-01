import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Tactic

/-! An exact Gamma-integral representation of the normalized permanent. -/

open Finset MeasureTheory Set

namespace NemethSeberryShu

noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

private def partialPermanentSum (B : Matrix ι ι ℝ) (s : Finset ι) : ℝ :=
  ∑ σ : Equiv.Perm ι, ∏ i ∈ s, B (σ i) i

private theorem permanent_add_constant (B : Matrix ι ι ℝ) (c : ℝ) :
    (B + Matrix.of (fun _ _ => c)).permanent =
      ∑ s : Finset ι, c ^ (Fintype.card ι - s.card) * partialPermanentSum B s := by
  unfold Matrix.permanent partialPermanentSum
  simp only [Matrix.add_apply, Matrix.of_apply, Fintype.prod_add]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [Finset.prod_const, Finset.card_compl, mul_comm]

/-- The generating polynomial of partial permutation weights. Each extendible
partial permutation of size `k` contributes through `(n-k)!` extensions
to the sum, so the factorial denominator gives its weight once. -/
def permanentExpansion (B : Matrix ι ι ℝ) (z : ℝ) : ℝ :=
  ∑ s : Finset ι, z ^ s.card *
    (partialPermanentSum B s / ((Fintype.card ι - s.card).factorial : ℝ))

private theorem gamma_monomial (k : ℕ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ k) = (k.factorial : ℝ) := by
  have h := Real.Gamma_eq_integral (show 0 < (k : ℝ) + 1 by positivity)
  simpa only [Real.Gamma_nat_eq_factorial, add_sub_cancel_right, Real.rpow_natCast] using h.symm

private theorem integrable_gamma_monomial (k : ℕ) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ k) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (show 0 < (k : ℝ) + 1 by positivity)
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using h

/-- For a matrix `B` of positive order `n`, the normalized permanent of
`B + J/n` is the Gamma(n+1, 1) average of the partial-permutation polynomial
evaluated at `n/t`. The formula holds for arbitrary real entries. -/
theorem normalized_permanent_eq_gamma_integral (B : Matrix ι ι ℝ)
    (hn : 0 < Fintype.card ι) :
    let n := Fintype.card ι
    (n : ℝ) ^ n * (B + Matrix.of (fun _ _ => (n : ℝ)⁻¹)).permanent / (n.factorial : ℝ) =
      (∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ n * permanentExpansion B ((n : ℝ) / t)) /
        (n.factorial : ℝ) := by
  let n := Fintype.card ι
  change (n : ℝ) ^ n * _ / _ = _ / _
  congr 1
  let a (s : Finset ι) : ℝ :=
    (n : ℝ) ^ s.card * (partialPermanentSum B s / ((n - s.card).factorial : ℝ))
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcard (s : Finset ι) : s.card ≤ n := Finset.card_le_univ s
  have hpow (s : Finset ι) (x : ℝ) (hx : x ≠ 0) :
      x ^ n * ((n : ℝ) / x) ^ s.card = x ^ (n - s.card) * (n : ℝ) ^ s.card := by
    have hxpow : x ^ n = x ^ (n - s.card) * x ^ s.card := by
      rw [← pow_add, Nat.sub_add_cancel (hcard s)]
    rw [hxpow, div_pow]
    field_simp
  have hfun : EqOn (fun t : ℝ => Real.exp (-t) * t ^ n * permanentExpansion B ((n : ℝ) / t))
      (fun t : ℝ => ∑ s : Finset ι, (Real.exp (-t) * t ^ (n - s.card)) * a s) (Ioi 0) := by
    intro t ht
    have ht0 : t ≠ 0 := (mem_Ioi.mp ht).ne'
    simp only [permanentExpansion, mul_sum]
    apply sum_congr rfl
    intro s _
    rw [← mul_assoc, mul_assoc (Real.exp (-t)), hpow s t ht0]
    dsimp [a]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hfun]
  rw [integral_finsetSum univ (fun s _ => (integrable_gamma_monomial (n - s.card)).mul_const _)]
  simp only [integral_mul_const, gamma_monomial]
  rw [permanent_add_constant, mul_sum]
  apply sum_congr rfl
  intro s _
  have hn' : n - s.card + s.card = n := Nat.sub_add_cancel (hcard s)
  have hfac : ((n - s.card).factorial : ℝ) ≠ 0 := by positivity
  have hleft : (n : ℝ) ^ n * (n : ℝ)⁻¹ ^ (n - s.card) = (n : ℝ) ^ s.card := by
    have hpower : (n : ℝ) ^ n = (n : ℝ) ^ (n - s.card) * (n : ℝ) ^ s.card := by
      rw [← pow_add, hn']
    rw [hpower, inv_pow]
    field_simp
  dsimp [a]
  rw [← mul_assoc, hleft]
  field_simp

end

end NemethSeberryShu
