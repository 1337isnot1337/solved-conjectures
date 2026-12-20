import Conjectures.ABSSMatrix
import Conjectures.ABSSProbLaw

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

def prop (P : V → V → ℝ) (θ : ℝ) (z : V) : Option V → ℝ
  | none => 1 - θ * ∑ j, P z j
  | some j => θ * P z j

def picked (P : V → V → ℝ) (a : Cell V) (o : Option V) := o = some a.2 ∧ P a.1 a.2 ≠ 0

def hit (P : V → V → ℝ) (E : Cell V → Prop) (z : V) (o : Option V) :=
  ∃ j, picked P (z,j) o ∧ E (z,j)

def probed (P : V → V → ℝ) (E : Cell V → Prop) (ω : V → Option V) :=
  ∃ z, hit P E z (ω z)

def risk (P : V → V → ℝ) (E : Cell V → Prop) :=
  ∑ z, ∑ j, if E (z,j) then P z j else 0

omit [DecidableEq V] in
theorem prop_sum (P : V → V → ℝ) (θ : ℝ) (z : V) :
    ∑ o, prop P θ z o = 1 := by
  rw [Fintype.sum_option]
  simp only [prop,← mul_sum]
  ring

theorem Matrix.prop_nonneg {S : State G} {m θ : ℝ} {P : V → V → ℝ} (M : Matrix S m P)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1) (z : V) (o : Option V) : 0 ≤ prop P θ z o := by
  cases o with
  | some i => exact mul_nonneg ht (M.pos z i)
  | none =>
    have h : ∑ j, P z j = if z ∈ S.X then (1:ℝ) else 0 := M.sum false z
    rw [prop,h]
    split <;> linarith

omit [DecidableEq V] in
theorem hit_mass (P : V → V → ℝ) (θ : ℝ) (E : Cell V → Prop) (z : V) :
    chance (prop P θ z) (hit P E z) = θ * ∑ j, if E (z,j) then P z j else 0 := by
  rw [chance,sum_filter,Fintype.sum_option]
  have null : ¬hit P E z none := by simp [hit,picked]
  rw [ite_eq_right null,zero_add,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases eq : P z i = 0
  · simp [prop,eq]
  simp [hit,picked,eq,prop,mul_ite]

omit [DecidableEq V] in
theorem hits_total (P : V → V → ℝ) (θ : ℝ) (E : Cell V → Prop) :
    ∑ z, chance (prop P θ z) (hit P E z) = θ * risk P E := by
  simp only [hit_mass,risk,← mul_sum]

end
end ABSS
