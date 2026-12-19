module

public import Conjectures.MajorityTournament.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# The local generating functions for one uniformly rotated triple
-/

@[expose] public section

namespace MajorityTournament
open Finset

theorem sum_triples {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    (∑ v ∈ range (3*m), f v) =
    ∑ i : Fin m, ∑ r : Color, f (3*i.val + r.val) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Fin.sum_univ_three, sum_range_succ,
      sum_range_zero, zero_add, Fin.val_zero, Nat.add_zero]
    rfl

namespace Rotation
def paint (r t : Color) : Color := ⟨(r.val + t.val) % 3, Nat.mod_lt _ (by decide)⟩

def bit (T : Finset Color) (t j : Color) : ℕ :=
  ∑ r : Color, if r ∈ T ∧ paint r t = j then 1 else 0

def accept (T : Finset Color) (r t j h : Color) (own : Bool) : Prop :=
  (own = true → paint r t = j) ∧ (j = h ∨ bit T t h = 0)

instance (T : Finset Color) (r t j h : Color) (own : Bool) :
    Decidable (accept T r t j h own) := by unfold accept; infer_instance

def count (T : Finset Color) (r j h : Color) (own : Bool) (k : ℕ) : ℕ :=
  ∑ t : Color, if accept T r t j h own ∧ bit T t j = k then 1 else 0

def factor (T : Finset Color) (r j h : Color) (own : Bool) (z : ℕ) : ℕ :=
  ∑ t : Color, if accept T r t j h own then z ^ bit T t j else 0

set_option maxRecDepth 6000 in
theorem bit_le : ∀ (T : Finset Color) (t j : Color), bit T t j ≤ 1 := by
  decide +kernel

theorem factor_linear (T : Finset Color) (r j h : Color) (own : Bool) (z : ℕ) :
    factor T r j h own z = count T r j h own 0 + count T r j h own 1 * z := by
  unfold factor count
  rw [sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  have e := bit_le T t j
  rcases (show bit T t j = 0 ∨ bit T t j = 1 by omega) with a|a <;>
    by_cases d : accept T r t j h own <;> simp [a, d]

set_option maxRecDepth 6000 in
theorem free_counts : ∀ (T : Finset Color) (j h : Color),
    count T 0 j h false 0 = (if j = h then 3-T.card else 3-2*T.card) ∧
    count T 0 j h false 1 = (if j = h then T.card else if T.card = 1 ∨ T.card = 2 then 1 else 0) := by
  decide +kernel

set_option maxRecDepth 6000 in
theorem own_counts : ∀ (T : Finset Color) (r j : Color), r ∉ T →
    count T r j j true 0 = 1 ∧
    (∀ h : Color, count T r j h true 1 = 0) ∧
    (∑ h : Color, if j = h then 0 else count T r j h true 0) = 2 - T.card := by
  decide +kernel

theorem own_factor {T : Finset Color} {r : Color} (hr : r ∉ T) (j h : Color) (z : ℕ) :
    factor T r j h true z = count T r j h true 0 := by
  rw [factor_linear, (own_counts T r j hr).2.1 h, Nat.zero_mul, Nat.add_zero]

theorem free_factor (T : Finset Color) (r j h : Color) (z : ℕ) :
    factor T r j h false z = (if j = h then 3-T.card + T.card*z else
      3-2*T.card + (if T.card = 1 ∨ T.card = 2 then 1 else 0) * z) := by
  have eq : factor T r j h false z = factor T 0 j h false z := by
    simp [factor, accept]
  rw [eq, factor_linear, (free_counts T j h).1, (free_counts T j h).2]
  split <;> rfl

end Rotation
end MajorityTournament
