import Conjectures.EightCycleBoundaryPrivate
import Conjectures.EightCycleBoundaryRandom
import Conjectures.PCFFirstLaw

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {a x y z : A} {b c d : B} {h k n t C D : ℕ}

open PCF Real

theorem prob_complement {W : Type} [Fintype W] [Nonempty W] (E : W → Prop) :
    prob (fun w => ¬ E w) = 1 - prob E := by
  apply eq_sub_of_add_eq
  unfold prob
  rw [← avg_add]
  refine Eq.trans ?_ (avg_const (S:=W) 1)
  congr 1
  funext w
  by_cases h : E w <;> simp [h]

theorem miss_all [NeZero t] (hc : C ≤ (t^64)^2) (U : Finset (A × B)) :
    prob (fun w : A × B → Fin ((t^64)^2) =>
      ∀ p ∈ U, ¬Random.draw C t w p.1 p.2) =
      (1-(C:ℝ)/((t:ℝ)^64)^2)^U.card := by
  have h := prob_all U (fun _ i => ¬ (i : Fin ((t^64)^2)).val < C)
  simpa only [Random.draw,Prod.mk.eta,prob_complement (fun i : Fin ((t^64)^2) => i.val < C), Random.atom hc,
    prod_const] using h

def room (C D : ℕ) : ℝ := exp (-(2*C*D^2))

theorem miss_lower (ht : 2 ≤ t) (hc : C ≤ t) (size : n ≤ (D*t^64)^2) :
    room C D ≤ (1-(C:ℝ)/((t:ℝ)^64)^2)^n := by
  let p := (C:ℝ)/((t:ℝ)^64)^2
  have pos : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have np : 0 ≤ p := by unfold p; positivity
  have h : p ≤ 1/2 := by
    unfold p
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    have l : C*2 ≤ (t^64)^2 := by
      have s : t ≤ t^64 := Nat.le_self_pow (by decide) _
      rw [sq]
      exact Nat.mul_le_mul (hc.trans s) (ht.trans s)
    exact_mod_cast l
  have pow : exp (-(2*p)) ≤ 1-p := by
    rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
    exact le_trans (by nlinarith : 1 ≤ (1-p)*(2*p+1))
      (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith))
  have db : (n:ℝ)*p ≤ C*(D:ℝ)^2 := by
    calc
      _ ≤ ((D:ℝ)*t^64)^2*p := mul_le_mul_of_nonneg_right (by exact_mod_cast size) np
      _ = _ := by unfold p; field_simp
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le pow n)
  rw [room,← exp_nat_mul,exp_le_exp]
  linarith

end
end EightCycle.Boundary
