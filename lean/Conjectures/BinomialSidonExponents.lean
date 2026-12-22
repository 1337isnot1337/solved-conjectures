import Conjectures.BinomialSidonInterpolation
import Conjectures.BinomialSidonRows
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The six- and ten-term binomial exponents

Use the smallest positive β such that for every ε > 0 and all sufficiently
large N there exists a set of size at least N^(1/β - ε) without nontrivial
solutions. Both the construction and the counting bound use the same set
for every variable.
-/

namespace BinomialSidon
open Filter Finset

def Valid (k : ℕ) (β : ℝ) :=
  0 < β ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∃ A ⊆ Icc 1 N, Avoids k A ∧ (N:ℝ)^(1 / β - ε) ≤ A.card

variable {k h : ℕ} {c : Fin h → ℕ}

/-- An exponent greater than the counting exponent cannot hold on a tail. -/
theorem upper (c : Fin h → ℕ) (r : ℝ) (hr : 1 < r*h) :
    ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Icc 1 N, UniqueOn c A → (A.card:ℝ) < (N:ℝ)^r := by
  have large : Tendsto (fun N : ℕ => (N:ℝ)^(r*h-1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hr)).comp tendsto_natCast_atTop_atTop
  filter_upwards [large.eventually (eventually_gt_atTop (pad c:ℝ)),eventually_gt_atTop 0]
    with N big np
  intro A sub ok
  have np' : 0 < (N:ℝ) := by exact_mod_cast np
  change (pad c:ℝ) < (N:ℝ)^(r*h-1) at big
  by_contra! ge
  have le := pow_le_pow_left₀ (by positivity : 0 ≤ (N:ℝ)^r) ge h
  have bound : (A.card:ℝ)^h ≤ (pad c:ℝ)*N := by exact_mod_cast count sub ok np
  apply (not_lt_of_ge (le.trans bound))
  calc
    _ < (N:ℝ)^(r*h-1) * N := mul_lt_mul_of_pos_right big np'
    _ = (N:ℝ)^(r*h) := by
      have e := Real.rpow_add np' (r*h-1) 1
      rw [sub_add_cancel,Real.rpow_one] at e
      exact e.symm
    _ = _ := Real.rpow_mul_natCast np'.le _ _

theorem exponent_exact (hh : 2 ≤ h) (sp : Split k c) (sep : Separated c)
    (eff : Efficient c) : IsLeast {β | Valid k β} (h:ℝ) := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  constructor
  · refine ⟨hp,fun ε pos => ?_⟩
    have lt : (1/(h:ℝ) - ε) * h < 1 := by
      rw [sub_mul,div_mul_cancel₀ _ hp.ne']
      exact sub_lt_self _ (mul_pos pos hp)
    filter_upwards [lower hh eff _ lt] with N hN
    obtain ⟨A,sub,ok,big⟩ := hN
    exact ⟨A,sub,(avoidance sp sep A).mpr ok,big⟩
  · rintro β ⟨bp,good⟩
    by_contra! small
    have gap := one_div_lt_one_div_of_lt bp small
    let ε := (1/β - 1/(h:ℝ)) / 2
    have ep : 0 < ε := by unfold ε; linarith
    have rbig : 1 < (1/β-ε)*h := by
      apply (div_lt_iff₀ hp).mp
      unfold ε
      linarith
    obtain ⟨N,⟨A,sub,ok,big⟩,up⟩ := ((good ε ep).and (upper c _ rbig)).exists
    exact (up A sub ((avoidance sp sep A).mp ok)).not_ge big

theorem beta_six : IsLeast {β | Valid 6 β} 3 := by
  simpa using exponent_exact (by decide) splitSix six_separated six_efficient

theorem beta_ten : IsLeast {β | Valid 10 β} 5 := by
  simpa using exponent_exact (by decide) splitTen ten_separated ten_efficient

end BinomialSidon
