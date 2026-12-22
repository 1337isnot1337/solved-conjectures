import Conjectures.Erdos1033Butterfly
import Conjectures.Erdos1033Rounding

/-!
# Degree errors after rounding

The only cumulative error comes from the X columns. The bound a ≤ 7 x
controls the effect of rounding down each row of the incidence matrix.
-/
namespace Erdos1033
open scoped Classical
open Finset

noncomputable section

variable {n a p x w k d : ℕ}

lemma Rounded.column (H : Rounded n a p x w k d) :
    thetaOpt * (aOpt * n) - 9 < ((a*k/x : ℕ) : ℝ) ∧
    ((a*k/x : ℕ) : ℝ) ≤ thetaOpt * (aOpt * n) := by
  obtain ⟨-, -, -, -, ht, ht', _⟩ := butterfly_feasibility
  have hx : (0 : ℝ) < x := by exact_mod_cast H.cols
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hr : (a : ℝ) ≤ 7*x := by exact_mod_cast H.ratio
  let q := a*k / x
  have qlo : (q : ℝ)*x ≤ (a : ℝ)*k := by exact_mod_cast Nat.div_mul_le_self (a*k) x
  have qhi : (a : ℝ)*k < ((q : ℝ)+1)*x := by
    have h1 := Nat.mod_lt (a*k) H.cols
    have h2 : a*k % x + q*x = a*k := by rw [Nat.mul_comm q x]; exact Nat.mod_add_div _ _
    have aux : a*k < (q+1)*x := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact_mod_cast aux
  have lower : thetaOpt * a - 8 < (q : ℝ) := by
    apply lt_of_mul_lt_mul_right _ hx.le
    linarith only [qhi, hr, mul_le_mul_of_nonneg_left H.kLo.le ha]
  have upper : (q : ℝ) ≤ thetaOpt * a := by
    apply le_of_mul_le_mul_right _ hx
    linarith only [qlo, mul_le_mul_of_nonneg_left H.kHi ha]
  constructor
  · change _ < (q : ℝ)
    linarith only [lower, ht', mul_le_mul_of_nonneg_left H.aLo.le ht.le]
  · exact upper.trans (mul_le_mul_of_nonneg_left H.aHi ht.le)

/-- The four ideal degrees, measured as fractions of the order. -/
def target : Blocks a p x w → ℝ
  | .inl _ => DOpt
  | .inr (.inl _) => tOpt + sOpt
  | .inr (.inr (.inl _)) => tOpt - sOpt
  | .inr (.inr (.inr _)) => tOpt

/-- A lower bound on the excess over the ideal degree. -/
def allowance : Blocks a p x w → ℝ
  | .inr (.inr (.inr _)) => 97
  | _ => -10

theorem Rounded.bounds (H : Rounded n a p x w k d) (u : Blocks a p x w) :
    target u * n + allowance u ≤ ((butterfly a p x w k d).degree u : ℝ) ∧
    ((butterfly a p x w k d).degree u : ℝ) ≤ target u * n + 100 := by
  obtain ⟨-, -, -, -, ht, ht', _⟩ := butterfly_feasibility
  rcases u with i | i | i | i
  · rw [degree_A i H.run]
    simp only [target, allowance, Nat.cast_add]
    have lower := mul_le_mul_of_nonneg_left H.xLo.le ht.le
    have upper := mul_le_mul_of_nonneg_left H.xHi ht.le
    have eq := congrArg (· * (n : ℝ)) DOpt_eq
    constructor
    · linarith only [lower, ht', H.pLo, H.wLo, H.kLo, eq]
    · linarith only [upper, H.pHi, H.wHi, H.kHi, eq]
  · rw [degree_P]
    simp only [target, allowance, Nat.cast_add, ← P_target]
    constructor
    · linarith only [H.aLo, H.xLo]
    · linarith only [H.aHi, H.xHi]
  · rw [degree_X]
    simp only [target, allowance, Nat.cast_add, ← X_target]
    have ⟨lo, hi⟩ := run_col (A := a) H.run i
    have lo' := (Nat.cast_le (α := ℝ)).mpr lo
    have hi' := (Nat.cast_le (α := ℝ)).mpr hi
    rw [Nat.cast_add, Nat.cast_one] at hi'
    constructor
    · linarith only [H.column.1, H.pLo, lo']
    · linarith only [H.column.2, H.pHi, hi']
  · rw [degree_W i H.half]
    simp only [target, allowance, tOpt, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    constructor
    · linarith only [H.aLo, H.dLo]
    · linarith only [H.aHi, H.dHi]

end
end Erdos1033
