import StarSharpPath

/-!
# Minimum width when a row omits two or more columns

Restricting to such a row lowers the shift by one and increases the
excess over the threshold by at least two. The induction stops at
shift one or when each row omits at most one column.
-/

namespace Stars.Extras.Sharp
open Finset

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]
  {I : Finset V} {X : Finset ι} {C : ι → Finset V} {q : ℕ}

def Wide (q j h n s : ℕ) : Prop :=
  1 ≤ j → q ≤ 3*j+2 → 2 ≤ s → 2*j+s ≤ h+1 ∧ (h+q+j+2 ≤ n → 2*j+s ≤ h)

/-- When each row omits at most one column, write k = q − j − E.
The coefficient of j in the incidence bound exceeds 2k. If b ≥ 2
the difference, multiplied by j, exceeds k as well. -/
private theorem single_width {j h E b : ℕ} (hj : 1 ≤ j)
    (large : b+2 ≤ E) (room : 2*q+3*b ≤ 6*j+3*E+4)
    (inc : (h+(h+q+j+E))*(h+j) ≤ 2*h*(h+q+j)) :
    2*j+1 ≤ h ∧ (2 ≤ b → 2*j+2 ≤ h) := by
  have bound : (q+j+E)*j + (j+E)*h ≤ q*h := by linarith only [inc]
  have pos : j+E ≤ q := by
    by_contra! lt
    have strict := Nat.mul_pos (show 0 < q+j+E by omega) hj
    linarith only [bound, strict, Nat.mul_le_mul_right h lt.le]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le pos
  have cap : (q+j+E)*j ≤ k*h := by
    linarith only [bound, congrArg (fun z => z*h) hk]
  constructor
  · have gap : 2*k < q+j+E := by omega
    by_contra! short
    linarith only [cap, Nat.mul_lt_mul_of_pos_right gap hj,
      Nat.mul_le_mul_left k (show h ≤ 2*j by omega)]
  intro hb
  have gap : 2*k+E+2 ≤ q+j+E := by omega
  have extra : k < (E+2)*j := by
    linarith only [Nat.mul_le_mul_left E hj, show k < 2*j+E by omega]
  by_contra! short
  linarith only [cap, Nat.mul_le_mul_right j gap, extra,
    Nat.mul_le_mul_left k (show h ≤ 2*j+1 by omega)]

/-- The allowance b stays fixed during restriction. The increase of E
by at least two compensates for replacing j by j−1. -/
private theorem width_aux {j E b : ℕ} (fail : ¬ ExtraRows I X C q (j+1))
    (count : X.card = I.card+q+j+E) (large : b+2 ≤ E) (room : 2*q+3*b ≤ 6*j+3*E+4) :
    2*j+1 ≤ I.card ∧ (2 ≤ b → 2*j+2 ≤ I.card) := by
  induction j generalizing I X E with
  | zero =>
    have two : 2 ≤ I.card := by
      by_contra! small
      have := shift_one fail
      have := Nat.mul_le_mul_left (q+1) (show I.card ≤ 1 by omega)
      omega
    omega
  | succ j ih =>
    have many : I.card+q+(j+1) ≤ X.card := by omega
    have bad : ¬ ∀ i ∈ X, Disjoint I (C i) := by
      intro full
      have := full_bound (by omega) fail full
      omega
    obtain ⟨s, mi, fit⟩ := choose_miss many bad
    by_cases one : s = 1
    · have inc := one_omission (by omega) many fail bad
        (fun i hi => by simpa only [one] using mi.2 i hi)
      rw [count] at inc
      exact single_width (by omega) large room inc
    have ps := fit.ps
    obtain ⟨i, hi, cut⟩ := mi.1
    have rows := card_erase_add_one hi
    have prev := ih (E := E+s) (restrict_row fail hi) (by omega) (by omega) (by omega)
    omega

/-- At maximum omission s ≥ 2, apply the width bound to the restricted
instance with allowances zero and two, respectively. -/
theorem wide_input {j s : ℕ} (fail : ¬ ExtraRows I X C q (j+1))
    (_bad : ¬ ∀ i ∈ X, Disjoint I (C i)) (mi : MaxMiss I X C s)
    (fit : Fit q j I.card X.card s) : Wide q j I.card X.card s := by
  intro hj room hs
  obtain _ | j := j
  · omega
  obtain ⟨i, hi, cut⟩ := mi.1
  have rows := card_erase_add_one hi
  have many := fit.many
  let E := X.card - (I.card+q+(j+1)) + s
  have count : (X.erase i).card = (I \ C i).card+q+j+E := by unfold E; omega
  have child := restrict_row fail hi
  have big : 2 ≤ E := by unfold E; omega
  constructor
  · have := (width_aux (b := 0) child count big (by omega)).1
    omega
  intro more
  have larger : 4 ≤ E := by unfold E; omega
  have := (width_aux (b := 2) child count larger (by omega)).2 le_rfl
  omega

end Stars.Extras.Sharp
