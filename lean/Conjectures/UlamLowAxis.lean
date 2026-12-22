import Conjectures.UlamLowDefs
import Conjectures.UlamMomentPermutation

namespace Ulam.Low
open Finset Function PCF Moment
open scoped Classical
noncomputable section

variable {n : ℕ}

theorem atom_bounds (hn : 8 ≤ n) (x y : Fin n) :
    1 ≤ (n:ℝ) * prob (fun σ : Equiv.Perm (Fin n) => σ x = y) ∧
    (n:ℝ) * prob (fun σ : Equiv.Perm (Fin n) => σ x = y) ≤ 2 := by
  let a := fun _ : Fin 1 => x
  let b := fun _ : Fin 1 => y
  have e : (fun σ : Equiv.Perm (Fin n) => σ x = y) = agrees a b := by
    funext σ
    exact propext ⟨fun h => funext fun _ => h,fun h => congrFun h 0⟩
  have ha : Injective a := injective_of_subsingleton _
  have hb : Injective b := injective_of_subsingleton _
  rw [e]
  simpa only [Fintype.card_fin,pow_one] using And.intro (agrees_low ha hb)
    (agrees_high (by omega) (by rw [Fintype.card_fin]; omega) ha hb)

theorem two_distinct (hn : 8 ≤ n) {x y a b : Fin n} (h : x ≠ y) :
    (n:ℝ)^2 * prob (fun σ : Equiv.Perm (Fin n) => σ x = a ∧ σ y = b) ≤ 2 := by
  by_cases t : a = b
  · have no (σ : Equiv.Perm (Fin n)) : ¬ (σ x = a ∧ σ y = b) :=
      fun g => h (σ.injective (g.1.trans (t.trans g.2.symm)))
    simp [prob,no,avg_const]
  have f (u v : Fin n) (g : u ≠ v) : Injective (![u,v] : Fin 2 → Fin n) := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm g]
  have e : (fun σ : Equiv.Perm (Fin n) => σ x = a ∧ σ y = b) =
      agrees (![x,y] : Fin 2 → Fin n) ![a,b] := by
    funext σ
    apply propext
    constructor
    · intro h
      funext j
      fin_cases j
      · exact h.1
      exact h.2
    exact fun h => ⟨congrFun h 0,congrFun h 1⟩
  rw [e]
  simpa only [Fintype.card_fin] using agrees_high (by omega) (by simp; omega)
    (f x y h) (f a b t)

def price (x y : Fin n) : ℝ := if x = y then n else 1

theorem axis_bound (hn : 8 ≤ n) (x y a b : Fin n) :
    (n:ℝ)^2 * prob (fun σ : Equiv.Perm (Fin n) => σ x = a ∧ σ y = b) ≤ 2 * price x y := by
  by_cases h : x = y
  · rw [price,ite_eq_left h,pow_two,mul_assoc,mul_comm 2]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
    exact (mul_le_mul_of_nonneg_left (prob_mono (F:=fun σ : Equiv.Perm (Fin n) => σ x = a)
      (fun _ e => e.1)) (Nat.cast_nonneg n)).trans (atom_bounds hn x a).2
  rw [price,ite_eq_right h,mul_one]
  exact two_distinct hn h

end
end Ulam.Low
