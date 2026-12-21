import Conjectures.GrinshpanErrorBudget
import Conjectures.GrinshpanCutoffs

/-!
# Losses in the ordered pairs contributing to f²

The terms indexed by 1 and 2 are explicit after rotation. The terms
with one more specified part provide the shift in the quadratic and
linear arguments. This formulation keeps ordered pairs distinct even
when the two middle parts have the same size.
-/

namespace Grinshpan.Linear
open Finset PowerSeries Flow Flow.Generating
noncomputable section

variable {f : Series} {z r : ℂ} {m i j : ℕ}

def pairLoss (f : Series) (r z : ℂ) (i j : ℕ) :=
  (i:ℝ)*j - (z * (direction f r i * direction f r j)).re

def pairs (f : Series) (r z : ℂ) (m : ℕ) :=
  ∑ i ∈ range (m+1), pairLoss f r z i (m-i)

theorem pair_comm (f : Series) (r z : ℂ) (i j : ℕ) :
    pairLoss f r z i j = pairLoss f r z j i := by
  rw [pairLoss,pairLoss,mul_comm (i:ℝ),mul_comm (direction f r i)]

theorem pair_nonneg (hf : Major f koebe) (hr : ‖r‖ = 1) (hz : ‖z‖ = 1) (i j : ℕ) :
    0 ≤ pairLoss f r z i j := by
  rw [pairLoss,sub_nonneg]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,hz,one_mul,norm_mul]
  exact mul_le_mul (direction_norm hf hr i) (direction_norm hf hr j)
    (norm_nonneg _) (Nat.cast_nonneg _)

theorem pair_eq (f : Series) (r z : ℂ) (hi : 0 < i) (hj : 0 < j) :
    pairLoss f r z i j = i * (j:ℝ) * loss (z * part f r j * part f r i) := by
  have ht : 0 < (i:ℝ) := by positivity
  have hu : 0 < (j:ℝ) := by positivity
  have he : z * part f r j * part f r i =
      (z * (direction f r i * direction f r j)) / j / i := by
    rw [part,part,direction,direction]
    ring
  rw [pairLoss,loss,he,Complex.div_natCast_re,Complex.div_natCast_re]
  field_simp

theorem pair_one (h₁ : coeff 1 f = 1) (r z : ℂ) (j : ℕ) :
    pairLoss f r z 1 j = debt f r z j := by
  have hh : direction f r 1 = 1 := by simp [direction,h₁]
  rw [pairLoss,hh,Nat.cast_one,one_mul,one_mul,debt]

theorem pair_two (he : r*coeff 2 f = (‖coeff 2 f‖:ℂ)) (z : ℂ) (j : ℕ) :
    pairLoss f r z 2 j = j * delta f + ‖coeff 2 f‖ * debt f r z j := by
  have hh : direction f r 2 = (‖coeff 2 f‖:ℂ) := by simpa [direction] using he
  rw [pairLoss,hh,mul_left_comm z,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    delta,debt]
  push_cast
  ring

private theorem value (h₀ : constantCoeff f = 0) (he : r*coeff 2 f = (‖coeff 2 f‖:ℂ))
    (m : ℕ) (z : ℂ) :
    ‖coeff 2 f‖ * pairs f r z m =
      ‖coeff 2 f‖ * coeff m (koebe^2) -
      (z * r^(m-1) * (coeff 2 f * coeff m (f^2))).re := by
  rw [pairs,sq,sq,coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum,mul_sum,mul_sum,mul_sum,
    Complex.re_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hl : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [pairLoss,koebe_first,koebe_first,mul_sub]
  congr 1
  rw [← Complex.re_ofReal_mul,← he,direction,direction]
  by_cases hz : i = 0
  · simp [hz,h₀]
  by_cases hi' : m-i = 0
  · simp [hi',h₀]
  have hv : r^(m-1) = r * r^(i-1) * r^(m-i-1) := by
    rw [← pow_succ',← pow_add,show i-1+1+(m-i-1) = m-1 by omega]
  rw [hv]
  ring

/-- Test a two-term determinant against all unit directions. -/
theorem pair_test (h₀ : constantCoeff f = 0) (he : r*coeff 2 f = (‖coeff 2 f‖:ℂ))
    (hr : ‖r‖ = 1) {a b : ℝ}
    (ht : ∀ z : ℂ, ‖z‖ = 1 →
      b * debt f r z m ≤ a * (coeff m (koebe^2) * delta f + ‖coeff 2 f‖ * pairs f r z m)) :
    ‖(a:ℂ)*(coeff 2 f * coeff m (f^2)) - b * coeff m f‖ ≤
      2*a*coeff m (koebe^2) - b*(m:ℝ) := by
  let V := (a:ℂ)*(coeff 2 f * coeff m (f^2)) - b * coeff m f
  obtain ⟨z,hz,hw⟩ := normalize (r^(m-1)*V)
  rw [norm_mul,norm_pow,hr,one_pow,one_mul] at hw
  have hh := ht z hz
  rw [value h₀ he,delta,debt,direction,← mul_assoc z] at hh
  have hv : (‖V‖:ℂ) = (a:ℂ)*(z*r^(m-1)*(coeff 2 f * coeff m (f^2))) -
      b*(z*r^(m-1)*coeff m f) := by
    rw [← hw]
    unfold V
    ring
  have hx := congrArg Complex.re hv
  simp only [Complex.ofReal_re,Complex.sub_re,Complex.re_ofReal_mul] at hx
  change ‖V‖ ≤ _
  linarith only [hh,hx]

theorem reserve (hf : Major f koebe) (h₁ : coeff 1 f = 1) (hr : ‖r‖ = 1)
    (he : r*coeff 2 f = (‖coeff 2 f‖:ℂ)) (hz : ‖z‖ = 1) (hm : 5 ≤ m)
    (s : Finset ℕ) (hs : ∀ i ∈ s, 2 < i ∧ i+2 < m) :
    2*debt f r z (m-1) + 2*(((m:ℝ)-2)*delta f + ‖coeff 2 f‖*debt f r z (m-2)) +
      (∑ i ∈ s, pairLoss f r z i (m-i)) ≤ pairs f r z m := by
  let a : Finset ℕ := {1,2,m-1,m-2}
  have hu : a ∪ s ⊆ range (m+1) := by
    intro i hi
    apply mem_range.mpr
    rcases mem_union.mp hi with ha|hb
    · simp only [a,mem_insert,mem_singleton] at ha
      omega
    · have := hs i hb
      omega
  have hd : Disjoint a s := by
    apply disjoint_left.mpr
    intro i hi hj
    have := hs i hj
    simp only [a,mem_insert,mem_singleton] at hi
    omega
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun i => pairLoss f r z i (m-i))
    hu (fun i _ _ => pair_nonneg hf hr hz i _)
  rw [sum_union hd] at hh
  have h₁₂ : 1 ∉ ({2,m-1,m-2} : Finset ℕ) := by simp; omega
  have h₂₃ : 2 ∉ ({m-1,m-2} : Finset ℕ) := by simp; omega
  have h₃₄ : m-1 ∉ ({m-2} : Finset ℕ) := by simp; omega
  unfold a at hh
  rw [sum_insert h₁₂,sum_insert h₂₃,sum_insert h₃₄,sum_singleton,
    show m-(m-1)=1 by omega,show m-(m-2)=2 by omega,
    pair_comm f r z (m-1),pair_comm f r z (m-2),pair_one h₁,pair_two he,
    Nat.cast_sub (by omega),Nat.cast_ofNat] at hh
  unfold pairs
  linarith only [hh]

end
end Grinshpan.Linear
