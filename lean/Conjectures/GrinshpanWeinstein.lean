import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Weinstein coefficients

Set s = exp t. Multiplication by 2(1-s)+s(z+1/z) shifts the coefficients
of a Laurent polynomial one place in each direction. Apply the recurrence
for Chebyshev polynomials of the second kind to these coefficients.
Only nonnegativity for t ≤ 0 is left as an input to the weight argument.
-/

namespace Grinshpan.Flow.Weinstein
open Finset Filter Real
open scoped Topology
noncomputable section

def adj (A : ℤ → ℝ → ℝ) (k : ℤ) (t : ℝ) :=
  2*(1-exp t)*A k t + exp t*(A (k-1) t + A (k+1) t)

def W : ℕ → ℤ → ℝ → ℝ
  | 0 => fun k _ => if k = 0 then 1 else 0
  | 1 => adj (W 0)
  | n+2 => fun k t => adj (W (n+1)) k t - W n k t

def Nonnegative : Prop := ∀ (n k : ℕ) (t : ℝ), t ≤ 0 → 0 ≤ W n k t

variable {n : ℕ} {k : ℤ}

/-- Only modes -n through n occur at degree n. -/
theorem support (h : k < -(n:ℤ) ∨ (n:ℤ) < k) (t : ℝ) : W n k t = 0 := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => simp [W,show k ≠ 0 by omega]
  | one =>
    simp only [W,adj,ite_eq_right (show k ≠ 0 by omega),ite_eq_right (show k-1 ≠ 0 by omega),
      ite_eq_right (show k+1 ≠ 0 by omega),mul_zero,add_zero]
  | more n ih₀ ih₁ =>
    simp only [W,adj]
    rw [ih₀ (k := k) (by omega),ih₁ (k := k) (by omega),ih₁ (k := k-1) (by omega),
      ih₁ (k := k+1) (by omega)]
    ring

private def Pair (A : ℤ → ℝ → ℝ) :=
  ∀ (k : ℤ) (t : ℝ), HasDerivAt (fun x => A k x + A (k+1) x)
    (k * A k t - ((k:ℝ)+1)*A (k+1) t) t

private theorem Pair.adjacent {A : ℤ → ℝ → ℝ} (h : Pair A) : Pair (adj A) := by
  intro k t
  have he := ((Real.hasDerivAt_exp t).const_sub 1).const_mul 2
  have h₁ := h (k-1) t
  rw [sub_add_cancel] at h₁
  have hd := (he.mul (h k t)).add ((Real.hasDerivAt_exp t).mul (h₁.add (h (k+1) t)))
  convert hd using 1
  · ext x
    simp only [adj,Pi.add_apply,Pi.mul_apply]
    ring
  · simp only [adj,Pi.add_apply]
    push_cast
    ring

private theorem pair (n : ℕ) : Pair (W n) := by
  have h₀ : Pair (W 0) := by
    intro k t
    have hb (i : ℤ) : (i:ℝ)*W 0 i t = 0 := by
      by_cases hi : i = 0 <;> simp [W,hi]
    rw [← Int.cast_one (R := ℝ),← Int.cast_add,hb,hb,sub_zero]
    exact hasDerivAt_const t (W 0 k t + W 0 (k+1) t)
  induction n using Nat.twoStepInduction with
  | zero => exact h₀
  | one => exact h₀.adjacent
  | more n ih₀ ih₁ =>
    intro k t
    convert (ih₁.adjacent k t).sub (ih₀ k t) using 1
    · ext x
      simp only [W,Pi.sub_apply]
      ring
    · simp only [W]
      ring

theorem derivative (n : ℕ) (k : ℤ) (t : ℝ) :
    HasDerivAt (fun x => W n k x + W n (k+1) x)
      (k * W n k t - ((k:ℝ)+1)*W n (k+1) t) t := pair n k t

private theorem smooth_adj {A : ℤ → ℝ → ℝ} (h : ∀ k, ContDiff ℝ 1 (A k)) (k : ℤ) :
    ContDiff ℝ 1 (adj A k) :=
  ((contDiff_const.mul (contDiff_const.sub Real.contDiff_exp)).mul (h k)).add
    (Real.contDiff_exp.mul ((h _).add (h _)))

theorem smooth (n : ℕ) (k : ℤ) : ContDiff ℝ 1 (W n k) := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => exact contDiff_const
  | one => exact smooth_adj (A := W 0) (fun _ => contDiff_const) _
  | more n ih₀ ih₁ => exact (smooth_adj ih₁ _).sub (ih₀ k)

private theorem limit_adj {A : ℤ → ℝ → ℝ} {a : ℤ → ℝ}
    (h : ∀ k, Tendsto (A k) atBot (𝓝 (a k))) (k : ℤ) :
    Tendsto (adj A k) atBot (𝓝 (2*a k)) := by
  have he := Real.tendsto_exp_atBot
  unfold adj
  simpa only [sub_zero,mul_one,zero_mul,add_zero] using
    ((((he.const_sub 1).const_mul 2).mul (h k)).add (he.mul ((h (k-1)).add (h (k+1)))))

private theorem limit (n : ℕ) (k : ℤ) :
    Tendsto (W n k) atBot (𝓝 (if k = 0 then (n:ℝ)+1 else 0)) := by
  have h₀ (j : ℤ) : Tendsto (W 0 j) atBot (𝓝 (if j = 0 then (1:ℝ) else 0)) :=
    tendsto_const_nhds
  induction n using Nat.twoStepInduction generalizing k with
  | zero => simpa using h₀ k
  | one =>
    convert limit_adj h₀ k using 2
    · rfl
    · push_cast
      split <;> ring
  | more n ih₀ ih₁ =>
    convert (limit_adj ih₁ k).sub (ih₀ k) using 2
    · rfl
    · push_cast
      split <;> ring

theorem decay (n : ℕ) (hk : k ≠ 0) : Tendsto (W n k) atBot (𝓝 0) := by
  simpa [hk] using limit n k

/-- Adjacent coefficients of Uₙ(cos θ) add to one throughout its support. -/
theorem terminal (n : ℕ) (k : ℤ) :
    W n k 0 + W n (k+1) 0 =
      if -(n:ℤ)-1 ≤ k ∧ k ≤ n then 1 else 0 := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => simp only [W]; split_ifs <;> first | omega | norm_num
  | one =>
    simp only [W,adj,exp_zero,sub_self,mul_zero,zero_mul,zero_add,one_mul]
    split_ifs <;> first | omega | norm_num
  | more n ih₀ ih₁ =>
    have he : W (n+2) k 0 + W (n+2) (k+1) 0 =
        (W (n+1) (k-1) 0 + W (n+1) (k-1+1) 0) +
        (W (n+1) (k+1) 0 + W (n+1) (k+1+1) 0) - (W n k 0 + W n (k+1) 0) := by
      simp only [W,adj,exp_zero,sub_add_cancel,add_sub_cancel_right]
      ring
    rw [he,ih₀,ih₁,ih₁]
    split_ifs <;> first | omega | norm_num

/-- The finite Laurent polynomial of the degree n coefficients. -/
def fourier (n : ℕ) (z : ℂ) (t : ℝ) :=
  ∑ k ∈ Icc (-(n:ℤ)) n, (W n k t:ℂ)*z^k

private theorem translate {m : ℕ} (hm : n < m) {z : ℂ} (hz : z ≠ 0) (t : ℝ)
    (d : ℤ) (hd : -1 ≤ d ∧ d ≤ 1) :
    (∑ k ∈ Icc (-(m:ℤ)) m, (W n (k-d) t:ℂ)*z^k) = z^d * fourier n z t := by
  let S := Icc (-(n:ℤ)) (n:ℤ)
  have he : S.image (fun i => i+d) ⊆ Icc (-(m:ℤ)) m := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have := mem_Icc.mp hi
    apply mem_Icc.mpr
    omega
  rw [← sum_subset he, sum_image (by exact fun i _ j _ hij => add_right_cancel hij)]
  · rw [fourier,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [add_sub_cancel_right,zpow_add₀ hz]
    ring
  intro k _ hk
  have hn : k-d < -(n:ℤ) ∨ (n:ℤ) < k-d := by
    by_contra! h
    exact hk (mem_image.mpr ⟨k-d,mem_Icc.mpr h,sub_add_cancel _ _⟩)
  rw [support hn,Complex.ofReal_zero,zero_mul]

private theorem adjacent_fourier {z : ℂ} (hz : z ≠ 0) (n : ℕ) (t : ℝ) :
    (∑ k ∈ Icc (-((n+1:ℕ):ℤ)) (↑(n+1:ℕ):ℤ), (adj (W n) k t:ℂ)*z^k) =
      (2*(1-(exp t:ℂ)) + (exp t:ℂ)*(z+z⁻¹))*fourier n z t := by
  have e₀ := translate n.lt_succ_self hz t 0 (by decide)
  have e₁ := translate n.lt_succ_self hz t 1 (by decide)
  have e₂ := translate n.lt_succ_self hz t (-1) (by decide)
  simp only [sub_zero,zpow_zero,one_mul] at e₀
  simp only [zpow_one] at e₁
  simp only [sub_neg_eq_add,zpow_neg,zpow_one] at e₂
  calc
    _ = 2*(1-(exp t:ℂ))*(∑ k ∈ Icc (-((n+1:ℕ):ℤ)) (↑(n+1:ℕ):ℤ), (W n k t:ℂ)*z^k) +
        (exp t:ℂ)*((∑ k ∈ Icc (-((n+1:ℕ):ℤ)) (↑(n+1:ℕ):ℤ), (W n (k-1) t:ℂ)*z^k) +
        ∑ k ∈ Icc (-((n+1:ℕ):ℤ)) (↑(n+1:ℕ):ℤ), (W n (k+1) t:ℂ)*z^k) := by
      rw [mul_sum,← sum_add_distrib,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      simp only [adj,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_sub,
        Complex.ofReal_one,Complex.ofReal_add]
      ring
    _ = _ := by rw [e₀,e₁,e₂]; ring

/-- Chebyshev polynomials of the second kind, evaluated by the three-term recurrence. -/
def U (x : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 2*x
  | n+2 => 2*x*U x (n+1) - U x n

theorem fourier_eq (n : ℕ) {z : ℂ} (hz : z ≠ 0) (t : ℝ) :
    fourier n z t = U (1-(exp t:ℂ)+(exp t:ℂ)*(z+z⁻¹)/2) n := by
  have h₀ : fourier 0 z t = 1 := by simp [fourier,W]
  induction n using Nat.twoStepInduction with
  | zero => exact h₀
  | one =>
    rw [fourier,W,adjacent_fourier hz,h₀,U]
    ring
  | more n ih₀ ih₁ =>
    have he := translate (by omega : n < n+2) hz t 0 (by decide)
    simp only [sub_zero,zpow_zero,one_mul] at he
    rw [fourier,W]
    simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib]
    rw [adjacent_fourier hz,he,ih₀,ih₁,U]
    ring

/-- On the unit circle the argument of Uₙ is 1-s+s cos θ. -/
theorem fourier_angle (n : ℕ) (θ t : ℝ) :
    fourier n (Complex.exp (θ*Complex.I)) t =
      U ((1-exp t+exp t*Real.cos θ : ℝ):ℂ) n := by
  rw [fourier_eq _ (Complex.exp_ne_zero _) t]
  congr 1
  push_cast
  rw [Complex.cos,neg_mul,Complex.exp_neg]
  ring

end
end Grinshpan.Flow.Weinstein
