import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A lazy Metropolis chain on a finite state space with a finite
family of involutions. Several labels may induce the same move. -/

namespace CompoundTrace.RandomTape.JSV
open Finset
open scoped Classical
noncomputable section

structure Chain (Ω F : Type) [Fintype Ω] [Fintype F] [Nonempty F] where
  μ : Ω → ℝ
  pos : ∀ x, 0 < μ x
  one : ∑ x, μ x = 1
  flip : F → Ω → Ω
  invol : ∀ j, Function.Involutive (flip j)

namespace Chain
variable {Ω F : Type} [Fintype Ω] [Fintype F] [Nonempty F] (c : Chain Ω F)

def Poincare (D : ℕ) : Prop :=
  ∀ g : Ω → ℝ, ∑ x, ∑ y, c.μ x*c.μ y*(g x-g y)^2 ≤
    (D:ℝ)*∑ x, ∑ j, min (c.μ x) (c.μ (c.flip j x))*(g x-g (c.flip j x))^2

def average (g : Ω → ℝ) := ∑ x, c.μ x * g x

def jump (x : Ω) (j : F) :=
  min (c.μ x) (c.μ (c.flip j x)) / (2*(Fintype.card F : ℝ)*c.μ x)

def hold (x : Ω) := 1 - ∑ j, c.jump x j

def kernel (x y : Ω) :=
  (if x = y then c.hold x else 0) + ∑ j, if c.flip j x = y then c.jump x j else 0

def step (g : Ω → ℝ) (x : Ω) :=
  c.hold x * g x + ∑ j, c.jump x j * g (c.flip j x)

theorem labels_pos : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos

theorem jump_pos (x : Ω) (j : F) : 0 < c.jump x j :=
  div_pos (lt_min (c.pos x) (c.pos _)) (mul_pos (mul_pos (by norm_num) labels_pos) (c.pos _))

theorem lazy (x : Ω) : ∑ j, c.jump x j ≤ 1/2 := by
  have hx := c.pos x
  have hf := labels_pos (F:=F)
  calc
    _ ≤ ∑ _j : F, (1:ℝ) / (2*Fintype.card F) := by
      refine sum_le_sum fun j _ => ?_
      unfold jump
      apply (div_le_iff₀ (by positivity)).mpr
      rw [← mul_assoc,one_div,inv_mul_cancel₀ (by positivity),one_mul]
      exact min_le_left _ _
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; field_simp

theorem hold_nonneg (x : Ω) : 0 ≤ c.hold x := by
  unfold hold
  linarith only [c.lazy x]

theorem kernel_nonneg (x y : Ω) : 0 ≤ c.kernel x y := by
  refine add_nonneg ?_ (sum_nonneg fun j _ => ?_)
  · split; exacts [c.hold_nonneg _,le_rfl]
  split; exacts [(c.jump_pos _ _).le,le_rfl]

theorem kernel_step (g : Ω → ℝ) (x : Ω) :
    ∑ y, c.kernel x y * g y = c.step g x := by
  simp only [kernel,add_mul,sum_mul,sum_add_distrib,ite_mul,zero_mul]
  rw [sum_comm (f:=fun y j => if c.flip j x = y then c.jump x j * g y else 0)]
  simp [step]

theorem kernel_sum (x : Ω) : ∑ y, c.kernel x y = 1 := by
  simpa [step,hold] using c.kernel_step (fun _ => 1) x

theorem step_range {g : Ω → ℝ} (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (x : Ω) :
    0 ≤ c.step g x ∧ c.step g x ≤ 1 := by
  rw [← c.kernel_step]
  exact ⟨sum_nonneg fun y _ => mul_nonneg (c.kernel_nonneg x y) (hg y).1,
    (sum_le_sum fun y _ => mul_le_of_le_one_right (c.kernel_nonneg x y)
      (hg y).2).trans_eq (c.kernel_sum x)⟩

theorem flux (x : Ω) (j : F) :
    c.μ x * c.jump x j = min (c.μ x) (c.μ (c.flip j x)) / (2*Fintype.card F) := by
  have hx := c.pos x
  have hf := labels_pos (F:=F)
  unfold jump
  field_simp

theorem balance (x : Ω) (j : F) :
    c.μ (c.flip j x) * c.jump (c.flip j x) j = c.μ x * c.jump x j := by
  rw [c.flux,c.flux,c.invol j x,min_comm]

theorem step_change (g : Ω → ℝ) (x : Ω) :
    c.step g x = g x + ∑ j, c.jump x j * (g (c.flip j x) - g x) := by
  simp only [step,hold,mul_sub,sum_sub_distrib,← sum_mul]
  ring

theorem stationary (g : Ω → ℝ) : c.average (c.step g) = c.average g := by
  have same (j : F) : ∑ x, c.μ x * c.jump x j * g (c.flip j x) =
      ∑ x, c.μ x * c.jump x j * g x := by
    refine Fintype.sum_equiv ⟨c.flip j,c.flip j,c.invol j,c.invol j⟩ _ _ fun x => ?_
    exact congrArg (· * g (c.flip j x)) (c.balance x j).symm
  simp only [average,c.step_change,mul_add,mul_sum,sum_add_distrib,← mul_assoc,mul_sub]
  rw [sum_comm]
  conv_lhs => rhs; arg 2; ext j; rw [sum_sub_distrib,same,sub_self]
  rw [sum_const_zero,add_zero]

end Chain
end
end CompoundTrace.RandomTape.JSV
