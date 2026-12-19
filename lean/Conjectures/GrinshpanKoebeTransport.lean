import Conjectures.GrinshpanTransport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.PowerSeries.Order

/-!
# The constant-direction reference solution for reciprocal transport

Successive integration constructs the reference coefficients. An identity
of formal series then identifies their values at x = 1 with the positive
Koebe inverse. No endpoint data for the reference chain are needed.
-/

namespace Grinshpan.Flow.KoebeTransport
open Finset PowerSeries MeasureTheory
noncomputable section

private def slope : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => fun _ => 2
  | j+2 => fun x => (1-x) * slope (j+1) x +
      2 * (j:ℝ) * (∫ t in (0:ℝ)..x, slope (j+1) t)

def reference (j : ℕ) (x : ℝ) := ∫ t in (0:ℝ)..x, slope j t

private theorem cont (j : ℕ) : Continuous (slope j) := by
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    cases j with
    | zero => exact continuous_const
    | succ j =>
      rw [slope]
      apply Continuous.add ((continuous_const.sub continuous_id).mul ih)
      exact continuous_const.mul (intervalIntegral.differentiable_integral_of_continuous ih).continuous

private theorem dref (j : ℕ) (x : ℝ) : HasDerivAt (reference j) (slope j x) x :=
  intervalIntegral.integral_hasDerivAt_right ((cont j).intervalIntegrable _ _)
    (cont j).aestronglyMeasurable.stronglyMeasurableAtFilter (cont j).continuousAt

private theorem rate_next (j : ℕ) (x : ℝ) :
    koebeRate reference (j+2) x = (1-x) * koebeRate reference (j+1) x +
      2 * (j:ℝ) * reference (j+1) x := by
  cases j with
  | zero =>
    simp [koebeRate]
    ring
  | succ j =>
    rw [koebeRate,koebeRate,sum_Ico_succ_top (by omega),← add_assoc]
    congr 1
    · rw [mul_add,mul_sum]
      congr 1
      · rw [show j.succ+2-1 = (j.succ+1-1)+1 by omega,pow_succ _ (j.succ+1-1)]
        ring
      apply sum_congr rfl
      intro i hi
      have hl := (mem_Ico.mp hi).2
      rw [show j.succ+2-i-1 = j.succ+1-i-1+1 by omega,pow_succ]
      ring
    · simp

private theorem rate_eq (j : ℕ) (hj : 0 < j) :
    koebeRate reference j = slope j := by
  induction j with
  | zero => omega
  | succ j ih =>
    funext x
    cases j with
    | zero => simp [koebeRate,slope]
    | succ j =>
      rw [rate_next,ih (by omega),slope]
      rfl

theorem transport {q : ℕ → ℝ → ℂ} {d : ℝ → ℂ}
    (hu : ∀ᵐ t ∂volume, t ∈ Set.Ioc (0:ℝ) 1 → ‖d t‖ = 1)
    (ha : ∀ j, 0 < j → ∀ x ∈ Set.Icc (0:ℝ) 1,
      q j x = ∫ t in (0:ℝ)..x, reciprocalRate q d j t) :
    Transport q d reference := by
  refine ⟨hu,ha,?_,?_⟩
  · intro j hj x _
    rw [rate_eq j hj]
    rfl
  intro j hj
  rw [rate_eq j hj]
  exact (cont j).intervalIntegrable _ _

private abbrev Series := PowerSeries ℝ

private def Eul (f : Series) : Series := mk fun j => (j:ℝ) * coeff j f

private theorem eul_coeff (f : Series) (j : ℕ) : coeff j (Eul f) = (j:ℝ) * coeff j f :=
  coeff_mk _ _

private theorem eul_sub (f g : Series) : Eul (f-g) = Eul f - Eul g := by
  ext j
  rw [eul_coeff,map_sub,map_sub,eul_coeff,eul_coeff,mul_sub]

private theorem eul_add (f g : Series) : Eul (f+g) = Eul f + Eul g := by
  ext j
  rw [eul_coeff,map_add,map_add,eul_coeff,eul_coeff,mul_add]

private theorem eul_mul (f g : Series) : Eul (f*g) = Eul f * g + f * Eul g := by
  ext j
  rw [eul_coeff,coeff_mul,map_add,coeff_mul,coeff_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro ab hab
  have h : (ab.1:ℝ)+ab.2 = j := by exact_mod_cast mem_antidiagonal.mp hab
  rw [eul_coeff,eul_coeff,← h]
  ring

private theorem eul_C (a : ℝ) : Eul (C a) = 0 := by
  ext j
  rw [eul_coeff,coeff_C,map_zero]
  split <;> simp_all

private theorem eul_one : Eul 1 = 0 := by simpa using eul_C 1

private theorem eul_X : Eul X = X := by
  ext j
  rw [eul_coeff,coeff_X]
  split <;> simp_all

private def Q (x : ℝ) : Series := mk fun j => reference j x
private def R (x : ℝ) : Series := mk fun j => slope j x

private theorem pde (x : ℝ) :
    (1 - C (1-x)*X) * R x = X * (C 2 * (1 - Q x + Eul (Q x))) := by
  ext j
  rw [sub_mul,one_mul,mul_assoc,map_sub,coeff_C_mul]
  cases j with
  | zero => simp [R,slope]
  | succ j =>
    rw [coeff_succ_X_mul,coeff_succ_X_mul,coeff_C_mul,map_add,map_sub,coeff_one,eul_coeff]
    simp only [Q,R,coeff_mk]
    cases j with
    | zero => simp [reference,slope]
    | succ j =>
      rw [slope]
      simp only [reference,Nat.cast_succ,ite_eq_right (Nat.succ_ne_zero _)]
      ring

private def Diff (f g : ℝ → Series) : Prop :=
  ∀ j x, HasDerivAt (fun t => coeff j (f t)) (coeff j (g x)) x

private theorem dconst (a : Series) : Diff (fun _ => a) (fun _ => 0) := by
  intro j x
  rw [map_zero]
  exact hasDerivAt_const _ _

private theorem dC {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x) :
    Diff (fun x => C (f x)) (fun x => C (g x)) := by
  intro j x
  by_cases hj : j = 0
  · simpa only [coeff_C,ite_eq_left hj] using h x
  simp only [coeff_C,ite_eq_right hj]
  exact hasDerivAt_const _ _

section
variable {f g u v : ℝ → Series}

private theorem Diff.add (hf : Diff f g) (hu : Diff u v) :
    Diff (fun x => f x + u x) (fun x => g x + v x) := by
  intro j x
  simp only [map_add]
  exact (hf j x).add (hu j x)

private theorem Diff.sub (hf : Diff f g) (hu : Diff u v) :
    Diff (fun x => f x - u x) (fun x => g x - v x) := by
  intro j x
  simp only [map_sub]
  exact (hf j x).sub (hu j x)

private theorem Diff.mul (hf : Diff f g) (hu : Diff u v) :
    Diff (fun x => f x * u x) (fun x => g x * u x + f x * v x) := by
  intro j x
  simp only [map_add,coeff_mul,← sum_add_distrib]
  exact HasDerivAt.fun_sum (fun ab _ => (hf ab.1 x).mul (hu ab.2 x))

end

private def U (x : ℝ) := Q x - C (2*x)*X + C ((1-x)^2)*(X*X)
private def dU (x : ℝ) := R x - C 2*X + C (-(2*(1-x)))*(X*X)
private def F (x : ℝ) := U x * (1-Q x) - X*X
private def dF (x : ℝ) := dU x * (1-Q x) + U x * (-R x)

private theorem derivative : Diff F dF := by
  have hq : Diff Q R := by
    intro j x
    simp only [Q,R,coeff_mk]
    exact dref j x
  have hl : Diff (fun x : ℝ => C (2*x)) (fun _ => C 2) := by
    apply dC
    intro x
    simpa using (hasDerivAt_id' x).const_mul 2
  have ht : Diff (fun x : ℝ => C ((1-x)^2)) (fun x => C (-(2*(1-x)))) := by
    apply dC
    intro x
    simpa using! ((hasDerivAt_id' x).const_sub 1).fun_pow 2
  have hU : Diff U dU := by
    unfold U dU
    simpa only [mul_zero,add_zero] using
      (hq.sub (hl.mul (dconst X))).add (ht.mul (dconst (X*X)))
  unfold F dF
  simpa only [zero_sub,sub_zero] using (hU.mul ((dconst 1).sub hq)).sub (dconst (X*X))

private theorem conserved (x : ℝ) :
    (1-C (1-x)*X) * dF x = X * (C 2 * (Eul (F x) - C 2 * F x)) := by
  have h := pde x
  simp only [F,dF,U,dU,eul_sub,eul_add,eul_mul,eul_one,eul_C,eul_X]
  simp only [map_neg,map_mul,map_pow,map_sub,map_one,map_ofNat] at h ⊢
  linear_combination (1 - Q x - (Q x - 2*C x*X + (1-C x)^2*(X*X))) * h

private theorem F_zero : F 0 = 0 := by
  have h : Q 0 = 0 := by
    ext j
    simp [Q,reference]
  simp [F,U,h]

private theorem zero_of_derivative {j : ℕ} (h : ∀ x, coeff j (dF x) = 0) :
    ∀ x, coeff j (F x) = 0 ∧ coeff j (dF x) = 0 := by
  intro x
  have he := is_const_of_deriv_eq_zero (fun y => (derivative j y).differentiableAt)
    (fun y => (derivative j y).deriv.trans (h y)) x 0
  exact ⟨he.trans (by rw [F_zero,map_zero]),h x⟩

private theorem vanish_coeff (j : ℕ) :
    ∀ x, coeff j (F x) = 0 ∧ coeff j (dF x) = 0 := by
  induction j with
  | zero =>
    have h (x : ℝ) : coeff 0 (dF x) = 0 := by
      have he := congrArg (coeff 0) (conserved x)
      rw [sub_mul,one_mul,mul_assoc,map_sub,coeff_C_mul,coeff_zero_X_mul,coeff_zero_X_mul,
        mul_zero,sub_zero] at he
      exact he
    exact zero_of_derivative h
  | succ j ih =>
    have h (x : ℝ) : coeff (j+1) (dF x) = 0 := by
      have he := congrArg (coeff (j+1)) (conserved x)
      rw [sub_mul,one_mul,mul_assoc,map_sub,coeff_C_mul,coeff_succ_X_mul,coeff_succ_X_mul,
        coeff_C_mul,map_sub,eul_coeff,coeff_C_mul,(ih x).1,(ih x).2] at he
      simpa using he
    exact zero_of_derivative h

private theorem final_series : Q 1 = X * (C 2 + positiveInverse) := by
  have hf : F 1 = 0 := by
    ext j
    exact ((vanish_coeff j 1).1).trans (map_zero _).symm
  have hq : (Q 1 - C 2 * X) * (1 - Q 1) - X*X = 0 := by
    simpa [F,U] using hf
  have hc : 1 + positiveInverse = cat := by
    rw [positiveInverse,mul_comm,add_comm,cat_eq]
  have hh : positiveInverse = X * (1 + positiveInverse)^2 := by rw [hc]; rfl
  let Y : Series := X * (C 2 + positiveInverse)
  have hy : (Y - C 2 * X) * (1 - Y) - X*X = 0 := by
    unfold Y
    rw [map_ofNat]
    linear_combination X * hh
  have hm : (Q 1 - Y) * (1 + C 2 * X - Q 1 - Y) = 0 := by
    linear_combination hq - hy
  have hn : 1 + C 2 * X - Q 1 - Y ≠ 0 := by
    intro h
    have he := congrArg (coeff 0) h
    simp [Y,Q,reference,slope] at he
  rw [← order_eq_top,order_mul] at hm
  exact sub_eq_zero.mp (order_eq_top.mp ((WithTop.add_eq_top.mp hm).resolve_right
    (order_eq_top.not.mpr hn)))

/-- The endpoint identity for the reference coefficients, deduced from
the constant driving direction. -/
theorem endpoint (n : ℕ) : reference (n+1) 1 = coeff n (C 2 + positiveInverse) := by
  simpa only [Q,coeff_mk,coeff_succ_X_mul] using congrArg (coeff (n+1)) final_series

variable {d : ℝ → ℂ} {q : ℕ → ℝ → ℂ} {A l : ℂ} {E H : PowerSeries ℂ}

/-- The coefficient comparison at x = 1 for the reciprocal series. -/
theorem reciprocal
    (hu : ∀ᵐ t ∂volume, t ∈ Set.Ioc (0:ℝ) 1 → ‖d t‖ = 1)
    (ha : ∀ j, 0 < j → ∀ x ∈ Set.Icc (0:ℝ) 1,
      q j x = ∫ t in (0:ℝ)..x, reciprocalRate q d j t)
    (hE : constantCoeff E = 0)
    (he : ∀ n, q (n+1) 1 = coeff n (C (2*A) + E)) :
    ‖A‖ ≤ 1 ∧ Major E positiveInverse :=
  (transport hu ha).reciprocal hE he endpoint

/-- Source bound from the actual reciprocal trajectory alone. The
radial-chain integral equation and its terminal coefficients are inputs. -/
theorem source {p : ℕ} (hp : 3 ≤ p) (hl : ‖l‖ = 1)
    (hu : ∀ᵐ t ∂volume, t ∈ Set.Ioc (0:ℝ) 1 → ‖d t‖ = 1)
    (ha : ∀ j, 0 < j → ∀ x ∈ Set.Icc (0:ℝ) 1,
      q j x = ∫ t in (0:ℝ)..x, reciprocalRate q d j t)
    (hr : H = X + X * (C (2*A) + E) * H) (hE : constantCoeff E = 0)
    (he : ∀ n, q (n+1) 1 = coeff n (C (2*A) + E)) :
    Source p l (sourceCoeff l H p) A :=
  (transport hu ha).source hp hl hr hE he endpoint

end
end Grinshpan.Flow.KoebeTransport
