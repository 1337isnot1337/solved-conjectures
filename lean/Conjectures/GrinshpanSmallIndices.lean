import Conjectures.GrinshpanLinearRange

/-!
# The first two quadratic and cubic indices

Write 1/f = 1/z − a₂ + B₁ z + B₂ z² + ⋯. The sign in
a₄ = a₂³ − 2a₂B₁ − B₂ is relevant here. The cubic adjacent
differences at 4 and 5 are 2B₁ and 2(a₂³+B₂)+3a₂B₁.
-/

namespace Grinshpan.Linear
open Finset PowerSeries Flow Flow.Radial Flow.Generating
noncomputable section

variable {f : Series} {G : ℕ → ℝ → Series} {d : ℕ → ℝ → ℂ} {n : ℕ}

def first (f : Series) := coeff 2 f ^ 2 - coeff 3 f
def secondTerm (f : Series) := coeff 2 f ^ 3 - 2 * coeff 2 f * first f - coeff 4 f

theorem rev_three (h₀ : constantCoeff f = 0) (h₁ : coeff 1 f = 1) :
    coeff 3 (rev f) = coeff 2 f ^ 2 + first f := by
  rw [← rev_coeff h₀ h₁]
  norm_num [sum_range_succ,rev_const,rev_linear h₀ h₁,rev_quadratic h₀ h₁,
    coeff_X,first,sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,h₀,h₁]
  ring

theorem rev_four (h₀ : constantCoeff f = 0) (h₁ : coeff 1 f = 1) :
    coeff 4 (rev f) = -(coeff 2 f ^ 3 + 3 * coeff 2 f * first f - secondTerm f) := by
  rw [← rev_coeff h₀ h₁]
  norm_num [sum_range_succ,rev_const,rev_linear h₀ h₁,rev_quadratic h₀ h₁,rev_three h₀ h₁,
    coeff_X,secondTerm,first,pow_succ,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,h₀,h₁]
  ring

theorem first_norm (h : Approximates G d f) : ‖first f‖ ≤ 1 := by
  obtain ⟨h₀,h₁⟩ := h.normalized
  have hp := inverse_pair h (by decide : 0 < 1) 2
  rw [reflected_power (by decide) (by decide),reflected_power (by decide) (by decide),
    pow_one,coeff_reflect,coeff_reflect,rev_three h₀ h₁,rev_quadratic h₀ h₁] at hp
  norm_num [reflected,Nat.factorial] at hp
  convert hp using 2
  ring

theorem quadratic_coeff (h₀ : constantCoeff f = 0) (h₁ : coeff 1 f = 1) (hn : 1 < n) :
    coeff n (remainder f (rev f) 2 1) = coeff 2 f * coeff n (f^2) - coeff n f := by
  rw [remainder,pow_one,pow_one,initial_next,initial_next,
    rev_quadratic h₀ h₁,rev_linear h₀ h₁]
  simp only [show initial f (rev f) 0 = 0 by simp [initial,rev_const],
    map_one,map_neg,zero_add,pow_one,one_mul,neg_mul,map_sub,map_add,coeff_C_mul,
    coeff_X,ite_eq_right hn.ne']
  ring

theorem cubic_coeff (h₀ : constantCoeff f = 0) (h₁ : coeff 1 f = 1) (hn : 1 < n) :
    coeff n (remainder f (rev f) 3 1) =
      coeff 2 f * (coeff 2 f * coeff n (f^3) - coeff n (f^2)) +
        first f * coeff n (f^3) + coeff n f := by
  rw [remainder,pow_one,pow_one,initial_next,initial_next,initial_next,
    rev_three h₀ h₁,rev_quadratic h₀ h₁,rev_linear h₀ h₁]
  simp only [show initial f (rev f) 0 = 0 by simp [initial,rev_const],
    show (3:ℕ)-1 = 2 by decide,neg_sq,one_pow,map_one,map_neg,zero_add,pow_one,
    one_mul,neg_mul,map_sub,map_add,add_mul,coeff_C_mul,coeff_X,ite_eq_right hn.ne']
  ring

theorem quadratic_three (h₀ : constantCoeff f = 0) (h₁ : coeff 1 f = 1) :
    coeff 3 (remainder f (rev f) 2 1) = coeff 2 f ^ 2 + first f := by
  rw [quadratic_coeff h₀ h₁ (by decide)]
  norm_num [first,sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ,h₀,h₁]
  ring

theorem quadratic_four (h₀ : constantCoeff f = 0) (h₁ : coeff 1 f = 1) :
    coeff 4 (remainder f (rev f) 2 1) = 2 * coeff 2 f ^ 3 + secondTerm f := by
  rw [quadratic_coeff h₀ h₁ (by decide)]
  norm_num [secondTerm,first,sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ,h₀,h₁]
  ring

theorem adjacent_four (h₀ : constantCoeff f = 0) (h₁ : coeff 1 f = 1) :
    coeff 2 f * coeff 4 (f^3) - coeff 4 (f^2) = 2 * first f := by
  norm_num [first,pow_succ,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ,h₀,h₁]
  ring

theorem adjacent_five (h₀ : constantCoeff f = 0) (h₁ : coeff 1 f = 1) :
    coeff 2 f * coeff 5 (f^3) - coeff 5 (f^2) =
      2 * (coeff 2 f ^ 3 + secondTerm f) + 3 * coeff 2 f * first f := by
  norm_num [secondTerm,first,pow_succ,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ,h₀,h₁]
  ring

theorem power_bound (hf : Major f koebe) {k : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    ‖coeff n (f^k)‖ ≤ unrolled n k := by
  rw [← koebe_power hk hn]
  exact hf.pow _ _

theorem direct_bound (hf : Major f koebe) (n : ℕ) : ‖coeff n f‖ ≤ n := by
  apply (hf n).trans
  cases n with
  | zero => simp [koebe_zero]
  | succ n =>
    rw [show koebe = X * kernel from rfl,coeff_succ_X_mul,kernel_coeff,Nat.cast_succ]

private theorem cubic (h : Approximates G d f) (hf : Major f koebe) (hn : 3 < n)
    (r : ℝ) (hr : ‖coeff 2 f * coeff n (f^3) - coeff n (f^2)‖ ≤ r)
    (he : 2*r + unrolled n 3 + n ≤ weight n 3 1) : Bound f 3 n := by
  obtain ⟨h₀,h₁⟩ := h.normalized
  have ha : ‖coeff 2 f‖ ≤ 2 := by simpa using direct_bound hf 2
  rw [Bound,cubic_coeff h₀ h₁ (by omega),explicit (by decide) (by decide),ite_eq_left hn]
  refine le_trans ?_ he
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) (direct_bound hf n))
  rw [norm_mul,norm_mul]
  refine add_le_add (mul_le_mul ha hr (norm_nonneg _) (by norm_num)) ?_
  exact (mul_le_mul (first_norm h) (power_bound hf (by decide) hn.le)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem early (h : Approximates G d f) (hf : Major f koebe) :
    Bound f 2 3 ∧ Bound f 3 4 := by
  obtain ⟨h₀,h₁⟩ := h.normalized
  have ha : ‖coeff 2 f‖ ≤ 2 := by simpa using direct_bound hf 2
  constructor
  · rw [Bound,quadratic_three h₀ h₁,explicit (by decide) (by decide)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow]
    refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha 2) (first_norm h)).trans ?_
    norm_num [weight,Nat.factorial]
  refine cubic h hf (by decide) 2 ?_ (by norm_num [weight,unrolled,Nat.factorial])
  rw [adjacent_four h₀ h₁,norm_mul,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left (first_norm h) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (mul_one _)

theorem next_indices (h : Approximates G d f) (hf : Major f koebe)
    (hb : ‖coeff 2 f ^ 3 + secondTerm f‖ ≤ 8) :
    Bound f 2 4 ∧ Bound f 3 5 := by
  obtain ⟨h₀,h₁⟩ := h.normalized
  have ha : ‖coeff 2 f‖ ≤ 2 := by simpa using direct_bound hf 2
  constructor
  · rw [Bound,quadratic_four h₀ h₁,explicit (by decide) (by decide),two_mul,add_assoc]
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow]
    refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha 3) hb).trans ?_
    norm_num [weight,Nat.factorial]
  refine cubic h hf (by decide) 22 ?_ (by norm_num [weight,unrolled,Nat.factorial])
  rw [adjacent_five h₀ h₁]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_ofNat]
  have hu := mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 3))
    (first_norm h) (norm_nonneg _) (by norm_num)
  linarith only [hu,hb]

end
end Grinshpan.Linear
