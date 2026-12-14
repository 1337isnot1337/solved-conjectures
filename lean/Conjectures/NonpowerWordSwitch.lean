import Conjectures.NonpowerWordPhaseLimit

/-! Inserting a right transposition at every occurrence of one letter.
Pull it back through the original prefix. No disjointness of marks is needed.
The generator update preserves the uniform distribution, even at fixed endpoints. -/

namespace FerayNonpower

open Finset Equiv
open scoped Classical Fin.NatCast
noncomputable section

variable {n : ℕ} [NeZero n] {V : Type*} [DecidableEq V]

def changeInput (g : Bool → Perm V) (b : Bool) (u v : V) (a : Bool) : Perm V :=
  if a = b then g a * swap u v else g a

theorem changeInput_twice (b : Bool) (u v : V) :
    Function.Involutive (fun g : Bool → Perm V => changeInput g b u v) := by
  intro g
  funext a
  by_cases h : a = b <;> simp [changeInput, h, mul_assoc, swap_mul_self]

/-- Original labels of the cuts, indexed by all phases. -/
def cutRow (w : Fin n → Bool) (g : Bool → Perm V) (u : V) (i : Fin n) : V :=
  (prefixPerm w g i.val).symm u

/-- Accumulate switches on the left, ignoring positions with the other letter. -/
def switches (w : Fin n → Bool) (b : Bool) (x y : Fin n → V) : ℕ → Perm V
  | 0 => 1
  | k + 1 => (if w k = b then swap (x k) (y k) else 1) * switches w b x y k

theorem prefix_switches (w : Fin n → Bool) (g : Bool → Perm V) (b : Bool) (u v : V)
    {k : ℕ} (hk : k ≤ n) :
    prefixPerm w (changeInput g b u v) k =
      prefixPerm w g k * switches w b (cutRow w g u) (cutRow w g v) k := by
  induction k with
  | zero => simp [prefixPerm, switches]
  | succ k ih =>
    rw [prefixPerm, ih (Nat.le_of_succ_le hk), prefixPerm, switches]
    have hval : ((k : Fin n).val) = k := by rw [Fin.val_natCast, Nat.mod_eq_of_lt hk]
    unfold changeInput
    by_cases h : w k = b
    · rw [ite_eq_left h, ite_eq_left h, ← mul_assoc, mul_assoc (g (w k)),
        Equiv.swap_mul_eq_mul_swap]
      simp only [cutRow, hval, mul_assoc]
      rfl
    · rw [ite_eq_right h, ite_eq_right h, one_mul, mul_assoc]

/-- Exact ordered-switch formula, including all collisions and the identity swap. -/
theorem word_switches (w : Fin n → Bool) (g : Bool → Perm V) (b : Bool) (u v : V) :
    prefixPerm w (changeInput g b u v) n =
      prefixPerm w g n * switches w b (cutRow w g u) (cutRow w g v) n :=
  prefix_switches w g b u v le_rfl

/-- A common observable of the ordered list of cuts, with original word W. -/
def cutChange (F : Perm V → ℝ) (w : Fin n → Bool) (b : Bool)
    (W : Perm V) (x y : Fin n → V) : ℝ :=
  F (W * switches w b x y n) - F W

theorem switch_stationary [Fintype V] (w : Fin n → Bool) (b : Bool)
    (F : Perm V → ℝ) (u v : V) :
    ∑ g : Bool → Perm V,
      cutChange F w b (prefixPerm w g n) (cutRow w g u) (cutRow w g v) = 0 := by
  let e := Function.Involutive.toPerm _ (changeInput_twice b u v)
  simp only [cutChange, ← word_switches, sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp e (fun g => F (prefixPerm w g n)))

end
end FerayNonpower
