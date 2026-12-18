import Conjectures.CostelloCore

namespace Costello
open Finset
noncomputable section

open scoped ComplexConjugate
open AddChar
variable {q : ℕ} [NeZero q]

def chi (t x : ZMod q) := ZMod.stdAddChar (t*x)

@[simp] theorem chi_zero (x : ZMod q) : chi 0 x = 1 := by
  rw [chi,zero_mul,map_zero_eq_one]

@[simp] theorem chi_norm (t x : ZMod q) : ‖chi t x‖ = 1 := Circle.norm_coe _

theorem chi_swap (x y : ZMod q) : chi x y = chi y x := by rw [chi,mul_comm,chi]

theorem chi_add (s t x : ZMod q) : chi (s+t) x = chi s x * chi t x := by
  rw [chi,add_mul,map_add_eq_mul];rfl

theorem chi_mul (s t x : ZMod q) : chi s (t*x) = chi (s*t) x := by
  rw [chi,chi,mul_assoc]

@[simp] theorem chi_star (t x : ZMod q) : conj (chi t x) = chi (-t) x := by
  rw [chi,chi,neg_mul,ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,← Circle.coe_inv_eq_conj,
    map_neg_eq_inv]

theorem chi_sub (s t x : ZMod q) : chi (s-t) x = chi s x * conj (chi t x) := by
  rw [sub_eq_add_neg,chi_add,chi_star]

theorem chi_sum {I : Type} (s : Finset I) (f : I → ZMod q) (x : ZMod q) :
    chi (∑ i ∈ s, f i) x = ∏ i ∈ s, chi (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha,prod_insert ha,chi_add,ih]

theorem sum_chi (t : ZMod q) : ∑ x, chi t x = if t = 0 then (q:ℂ) else 0 := by
  split
  · rename_i h;simp [h,ZMod.card]
  · rename_i h
    exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

theorem mean_chi (t : ZMod q) : mean (chi t) = if t = 0 then 1 else 0 := by
  rw [mean,sum_chi]
  split <;> simp [NeZero.ne q]

theorem ortho (t u : ZMod q) :
    mean (fun x => chi t x * chi (-u) x) = if t = u then 1 else 0 := by
  simp only [← chi_add,mean_chi,← sub_eq_add_neg,sub_eq_zero]

def hat (f : ZMod q → ℝ) (t : ZMod q) := mean fun x => (f x:ℂ)*chi (-t) x

def UnitRange (f : ZMod q → ℝ) := ∀ x, 0 ≤ f x ∧ f x ≤ 1

theorem hat_le {f : ZMod q → ℝ} (h : UnitRange f) (t : ZMod q) : ‖hat f t‖ ≤ 1 := by
  apply (norm_mean_le _).trans
  apply avg_le
  intro x
  rw [norm_mul,chi_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h x).1]
  exact (h x).2

theorem hat_dist (f g : ZMod q → ℝ) (t : ZMod q) :
    ‖hat f t - hat g t‖ ≤ avg (fun x => |f x - g x|) := by
  rw [hat,hat,← mean_sub]
  apply (norm_mean_le _).trans
  exact avg_mono fun x => by rw [← sub_mul,← Complex.ofReal_sub,norm_mul,chi_norm,mul_one,
    Complex.norm_real,Real.norm_eq_abs]

end
end Costello
