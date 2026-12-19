import Conjectures.FerayWordMixingReduction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Transfer the uniform typical-class mixing estimate in §2 to the original word's rate and limit. -/

namespace FerayConjugatePowerWord.Mixture

open Filter Asymptotics FerayConjugatePowerWord.Cycles
open scoped Topology

/-- The §2 class-product estimate, restricted to the two classes needed for the word.
One constant works for every sufficiently large `n` and every representative satisfying
both cycle cutoffs. The rate uses natural logarithms and the cutoffs use base two. -/
def TypicalClassMixing : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ c : Equiv.Perm (Fin n),
    (cycleCount (c ^ 2) : ℝ) ≤ 8 * Real.logb 2 n →
    (cycleCount c : ℝ) ≤ 4 * Real.logb 2 n →
    atomTV (classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c)) (parityAtom c) ≤
      C * (Real.log n ^ 2 / (n : ℝ))

private theorem exceptional_le_rate {x : ℝ} (hx : 2 ≤ x) (hl : 1 ≤ Real.log x) :
    (x + 1) / x ^ 4 ≤ Real.log x ^ 2 / x := by
  have hx' : 0 < x := by linarith
  rw [div_le_div_iff₀ (by positivity) hx']
  have hs : x + 1 ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 2)]
  have hc : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ (by linarith) (by decide)
  calc
    (x + 1) * x ≤ x ^ 3 * x := mul_le_mul_of_nonneg_right (hs.trans hc) hx'.le
    _ = 1 * x ^ 4 := by ring
    _ ≤ Real.log x ^ 2 * x ^ 4 := mul_le_mul_of_nonneg_right (one_le_pow₀ hl) (by positivity)

/-- With the uniform class-product estimate, the original word's total variation has the
written `O((log n)^2/n)` rate. -/
theorem wordTV_isBigO_of_class_mixing (h : TypicalClassMixing) :
    wordTV =O[atTop] fun n : ℕ => Real.log n ^ 2 / (n : ℝ) := by
  obtain ⟨C, hC, hmix⟩ := h
  apply IsBigO.of_bound (C + 1)
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hmix, eventually_ge_atTop 2, hlog] with n hm hn hl
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 ≤ Real.log n ^ 2 / (n : ℝ) := by positivity
  have hv : 0 ≤ wordTV n := by unfold wordTV; positivity
  rw [Real.norm_of_nonneg hv, Real.norm_of_nonneg hr]
  have he := wordTV_le_of_class_mixing (n := n) (by omega) (mul_nonneg hC hr) hm
  calc
    wordTV n ≤ _ := he
    _ ≤ C * (Real.log n ^ 2 / (n : ℝ)) + Real.log n ^ 2 / (n : ℝ) :=
      add_le_add_right (exceptional_le_rate hn' hl) _
    _ = _ := by ring

/-- Under the same class-product estimate, the original word law tends in total variation
to the uniform law on the full symmetric group. -/
theorem tendsto_wordTV_of_class_mixing (h : TypicalClassMixing) :
    Tendsto wordTV atTop (𝓝 0) := by
  apply (wordTV_isBigO_of_class_mixing h).trans_tendsto
  have ht := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := 1) (by norm_num)).tendsto_div_nhds_zero
  simpa only [Function.comp_def, Real.rpow_two, Real.rpow_one] using ht.comp (tendsto_natCast_atTop_atTop (R := ℝ))

end FerayConjugatePowerWord.Mixture
