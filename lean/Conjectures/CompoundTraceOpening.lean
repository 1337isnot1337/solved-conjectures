import Conjectures.CompoundTraceRayleigh
import Conjectures.CompoundTracePatch

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}


theorem balance {A B D L ε : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hl : 0 ≤ L) (he : 0 < ε) (hk : B*D ≤ A*L) :
    ∃ x : ℝ, 0 < x ∧ x*B + x⁻¹*D ≤ A + L + ε := by
  by_cases h : D = 0
  · have h1 : 0 < B+1 := by linarith
    refine ⟨ε/(B+1),div_pos he h1,?_⟩
    have ht : ε/(B+1)*B ≤ ε := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ h1).mpr (by nlinarith)
    rw [h,mul_zero]
    linarith
  have hp : 0 < L+ε := by linarith
  refine ⟨D/(L+ε),div_pos (lt_of_le_of_ne hd (Ne.symm h)) hp,?_⟩
  have ht : D/(L+ε)*B ≤ A := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hp).mpr (by nlinarith)
  rw [inv_div,div_mul_cancel₀ _ h]
  linarith

def put (r : I → ℝ) (i : I) (x : ℝ) := fun a => if a = i then x else r a

theorem put_self (r : I → ℝ) (i : I) (x : ℝ) : put r i x i = x := by simp [put]

theorem put_else (r : I → ℝ) (i : I) (x : ℝ) : ∀ a, a ≠ i → put r i x a = r a :=
  fun _ h => ite_eq_right h

theorem opened (E : I → I → ℝ) (hi : i ∈ R) (hj : j ∈ C)
    (hr : r i = 0) (hc : c j = 0) {x : ℝ} (hx : 0 < x) :
    Z E (put r i x) (put c j x⁻¹) R C =
      Z E r c R C + Z E r c (R.erase i) (C.erase j) +
        (x * Z E r c (R.erase i) C + x⁻¹ * Z E r c R (C.erase j)) := by
  rw [row_change hi hr (put_else _ _ x),col_change hj hc (put_else _ _ _),
    col_change (R:=R.erase i) hj hc (put_else _ _ _),put_self,put_self]
  rw [mul_add x,← mul_assoc x x⁻¹,mul_inv_cancel₀ hx.ne']
  ring

theorem open_wire (hE : Positive E) (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j)
    (hi : i ∈ R) (hj : j ∈ C) (h₁ : r i = 0) (h₂ : c j = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ Z E (put r i x) (put c j x⁻¹) R C ≤ 2*Z (wire E i j) r c R C + ε := by
  have hn := nonneg hE hr hc
  obtain ⟨x,hx,hq⟩ := balance (hn _ _) (hn _ _) (hn _ _) (hn _ _) he (across hE r c R C _ hi _ hj)
  refine ⟨x,hx,?_⟩
  rw [opened E hi hj h₁ h₂ hx,attach E hi hj]
  linarith

end
end CompoundTrace
