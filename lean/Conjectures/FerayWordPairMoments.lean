import Conjectures.FerayWordQuadraticModes

/-! Exact second moments of the exceptional quadratic functions used
in the restricted dimension sum for Féray's word. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

/-- Test the number of fixed points and the number of letters in two-cycles. -/
def pairMean (n : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
  profileMean n (fun w => f (w 1) (w 2))

private theorem mean_one_step (hn : 1 ≤ n) (f : ℝ → ℝ → ℝ) :
    pairMean n (fun x y => x * f x y) = pairMean (n-1) (fun x y => f (1+x) y) := by
  cases n with
  | zero => omega
  | succ n =>
    simpa [pairMean, oneCycle] using
      profileMean_weighted n 0 (fun w => f (w 1) (w 2))

private theorem mean_two_step (hn : 2 ≤ n) (f : ℝ → ℝ → ℝ) :
    pairMean n (fun x y => y * f x y) = pairMean (n-2) (fun x y => f x (2+y)) := by
  cases n with
  | zero => omega
  | succ n =>
    simpa [pairMean, oneCycle] using
      profileMean_weighted n ⟨1, by omega⟩ (fun w => f (w 1) (w 2))

private theorem mean_fixed (hn : 1 ≤ n) : pairMean n (fun x _ => x) = 1 :=
  profileMean_bin (by decide) hn

private theorem mean_two (hn : 2 ≤ n) : pairMean n (fun _ y => y) = 1 :=
  profileMean_bin (by decide) hn

private theorem mean_const (n : ℕ) (a : ℝ) : pairMean n (fun _ _ => a) = a :=
  profileMean_const n a

private theorem mean_add (n : ℕ) (f g : ℝ → ℝ → ℝ) :
    pairMean n (fun x y => f x y + g x y) = pairMean n f + pairMean n g := by
  simp only [pairMean, profileMean, Finset.sum_add_distrib, add_div]

private theorem mean_sub (n : ℕ) (f g : ℝ → ℝ → ℝ) :
    pairMean n (fun x y => f x y - g x y) = pairMean n f - pairMean n g := by
  simp only [pairMean, profileMean, Finset.sum_sub_distrib, sub_div]

private theorem mean_mul (n : ℕ) (a : ℝ) (f : ℝ → ℝ → ℝ) :
    pairMean n (fun x y => a * f x y) = a * pairMean n f := by
  simp only [pairMean, profileMean, ← Finset.mul_sum, mul_div_assoc]

private theorem mean_sq (hn : 2 ≤ n) : pairMean n (fun x _ => x^2) = 2 := by
  have e := mean_one_step (n := n) (by omega) (fun x _ => x)
  rw [mean_add, mean_const, mean_fixed (by omega)] at e
  simpa only [sq, one_add_one_eq_two] using e

private theorem mean_cube (hn : 3 ≤ n) : pairMean n (fun x _ => x^3) = 5 := by
  have e := mean_one_step (n := n) (by omega) (fun x _ => x^2)
  have h (x : ℝ) : (1+x)^2 = 1 + 2*x + x^2 := by ring
  simp_rw [h] at e
  rw [mean_add, mean_add, mean_const, mean_mul, mean_fixed (by omega), mean_sq (by omega)] at e
  norm_num at e
  simpa only [show ∀ x : ℝ, x*x^2 = x^3 from fun _ => by ring] using e

private theorem mean_four (hn : 4 ≤ n) : pairMean n (fun x _ => x^4) = 15 := by
  have e := mean_one_step (n := n) (by omega) (fun x _ => x^3)
  have h (x : ℝ) : (1+x)^3 = 1 + 3*x + 3*x^2 + x^3 := by ring
  simp_rw [h] at e
  rw [mean_add, mean_add, mean_add, mean_const, mean_mul, mean_fixed (by omega),
    mean_mul, mean_sq (by omega), mean_cube (by omega)] at e
  norm_num at e
  simpa only [show ∀ x : ℝ, x*x^3 = x^4 from fun _ => by ring] using e

private theorem mean_two_sq (hn : 4 ≤ n) : pairMean n (fun _ y => y^2) = 3 := by
  have e := mean_two_step (n := n) (by omega) (fun _ y => y)
  rw [mean_add, mean_const, mean_two (by omega)] at e
  norm_num at e
  simpa only [sq] using e

private theorem mean_mixed (hn : 3 ≤ n) : pairMean n (fun x y => x*y) = 1 :=
  (mean_one_step (by omega) (fun _ y => y)).trans (mean_two (by omega))

private theorem mean_mixed_sq (hn : 4 ≤ n) : pairMean n (fun x y => x^2*y) = 2 := by
  have e := mean_two_step (n := n) (by omega) (fun x _ => x^2)
  simp_rw [mul_comm _ (_^2)] at e
  exact e.trans (mean_sq (by omega))

def pairPolynomial (b : Bool) (x y : ℝ) : ℝ :=
  if b then (x^2 - 3*x + 2 - y) / 2 else (x^2 - 3*x + y) / 2

/-- The quadratic formulas expressed using only the first two length bins. -/
theorem quadraticValue_pair (b : Bool × Bool) (π : S n) :
    quadraticValue b π = (if b.2 then signReal π else 1) *
      pairPolynomial b.1 (cycleProfile π 1) (cycleProfile π 2) := by
  have h := fixedExcess_square π
  unfold fixedExcess at h
  have hp : (cycleProfile (π^2) 1 : ℝ) = cycleProfile π 1 + (cycleProfile π 2 : ℝ) := by
    linarith
  unfold quadraticValue pairPolynomial
  dsimp only
  rw [hp]
  congr 1
  split <;> ring

private theorem mean_polynomial_sq (hn : 4 ≤ n) (b : Bool) :
    pairMean n (fun x y => (pairPolynomial b x y)^2) = 1 := by
  have h₁ := mean_fixed (n := n) (by omega)
  have h₂ := mean_two (n := n) (by omega)
  have h₃ := mean_sq (n := n) (by omega)
  have h₄ := mean_cube (n := n) (by omega)
  have h₅ := mean_mixed (n := n) (by omega)
  cases b
  · have he (x y : ℝ) : (pairPolynomial false x y)^2 =
        (1/4) * (x^4 - 6*x^3 + 9*x^2 + 2*(x^2*y) - 6*(x*y) + y^2) := by
      simp only [pairPolynomial, Bool.false_eq_true, ↓reduceIte]
      ring
    simp_rw [he]
    simp only [mean_mul, mean_add, mean_sub, mean_four hn, h₄, h₃,
      mean_mixed_sq hn, h₅, mean_two_sq hn]
    norm_num
  · have he (x y : ℝ) : (pairPolynomial true x y)^2 =
        (1/4) * (x^4 - 6*x^3 + 13*x^2 - 12*x + 4 - 2*(x^2*y) + 6*(x*y) - 4*y + y^2) := by
      simp only [pairPolynomial, ↓reduceIte]
      ring
    simp_rw [he]
    simp only [mean_mul, mean_add, mean_sub, mean_const, mean_four hn, h₄, h₃,
      mean_mixed_sq hn, h₅, mean_two_sq hn, h₁, h₂]
    norm_num

theorem quadraticValue_norm_sq (hn : 4 ≤ n) (b : Bool × Bool) :
    (∑ π : S n, (quadraticValue b π)^2) = (n.factorial : ℝ) := by
  have h := mean_polynomial_sq hn b.1
  rw [pairMean, profileMean, div_eq_iff (by positivity), one_mul] at h
  apply Eq.trans _ h
  apply Finset.sum_congr rfl
  intro π _
  have ht : (if b.2 then signReal π else (1 : ℝ))^2 = 1 := by
    rw [← sq_abs]
    split <;> simp [abs_signReal]
  rw [quadraticValue_pair, mul_pow, ht, one_mul]

/-- Count fixed ordered pairs of distinct letters. When interchange is
allowed, each invariant two-element subset contributes twice. -/
def pairWeight (b : Bool) (π : S n) : ℝ :=
  (cycleProfile π 1 : ℝ)^2 - cycleProfile π 1 + if b then (cycleProfile π 2 : ℝ) else 0

theorem sum_pairWeight (hn : 2 ≤ n) (b : Bool) :
    (∑ π : S n, pairWeight b π) = (n.factorial : ℝ) * (if b then 2 else 1) := by
  have h : pairMean n (fun x y => x^2 - x + if b then y else 0) =
      if b then 2 else 1 := by
    rw [mean_add, mean_sub, mean_sq hn, mean_fixed (by omega)]
    cases b <;> norm_num [mean_two hn, mean_const]
  rw [pairMean, profileMean, div_eq_iff (by positivity), mul_comm] at h
  exact h


end
end FerayConjugatePowerWord.Mixture
