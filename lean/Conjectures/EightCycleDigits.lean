import Conjectures.EightCycleTwice
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace EightCycle.Copies
open Finset
noncomputable section

open scoped Classical
open Function
variable {u p b n k l : ℕ} {I J F : Type*}


def digit (u n i : ℕ) := n / u^i % u

theorem digit_lt (hu : 0 < u) (n i : ℕ) : digit u n i < u := Nat.mod_lt _ hu

theorem reassemble (hu : 0 < u) (hn : n < u^l) :
    ∑ i : Fin l, u^i.val * digit u n i.val = n := by
  induction l generalizing n with
  | zero => simp at hn;subst n;simp
  | succ l ih =>
    have hv : n/u < u^l := by rwa [Nat.div_lt_iff_lt_mul hu,← pow_succ]
    rw [Fin.sum_univ_succ]
    have he (i : Fin l) :
        u^i.succ.val * digit u n i.succ.val = u * (u^i.val * digit u (n/u) i.val) := by
      rw [Fin.val_succ,digit,digit,Nat.div_div_eq_div_mul,← pow_succ',pow_succ u i.val]
      ring
    simp only [he,← mul_sum,ih hv,Fin.val_zero,pow_zero,one_mul]
    simp only [digit,pow_zero,Nat.div_one]
    exact Nat.mod_add_div _ _

abbrev Vector (k u : ℕ) := Fin k → Fin (u^k)
abbrev Digits (k : ℕ) := (Fin k × Fin k) ⊕ Fin (2*k+2)

def energy {k u : ℕ} (v : Vector k u) := ∑ i, (v i).val ^ 2

def code (v : Vector k u) : Digits k → ℕ
  | .inl (i,j) => digit u (v i).val j.val
  | .inr j => digit u (energy v) j.val

theorem code_lt (hu : 0 < u) (v : Vector k u) (a : Digits k) : code v a < u := by
  rcases a with ⟨i,j⟩|j <;> exact digit_lt hu _ _

theorem energy_lt (hu : 0 < u) (hk : k < u) (v : Vector k u) : energy v < u^(2*k+2) := by
  calc
    _ ≤ ∑ _ : Fin k, (u^k)^2 := sum_le_sum fun i _ => Nat.pow_le_pow_left (v i).isLt.le _
    _ = k * (u^k)^2 := by simp
    _ < u^2 * (u^k)^2 := Nat.mul_lt_mul_of_pos_right
      (by nlinarith only [hk,hu]) (by positivity)
    _ = _ := by rw [← pow_mul,← pow_add];congr 1;omega

end
end EightCycle.Copies
