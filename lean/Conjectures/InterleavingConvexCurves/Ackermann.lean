import Conjectures.InterleavingConvexCurves.Stabbing
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat

/-!
# The inverse Ackermann function

The functions `α_k` and `α` of Section 4 of the written proof, and their comparison with the
hierarchy `tow` of `Stabbing.lean`.
-/

namespace InterleavingConvexCurves

/-- `alpha k` is the function `α_{k+2}` of the written proof: `α_2 x = ⌈log₂ x⌉`, and `α_{k+1} x`
is the number of times that `α_k` must be applied to `x` to reach a value at most `1`. The recursion
`α_{k+1} x = 1 + α_{k+1} (α_k x)` for `x > 1` is `alpha_succ`. -/
noncomputable def alpha : ℕ → ℕ → ℕ
  | 0 => Nat.clog 2
  | k + 1 => fun x => sInf {i | (alpha k)^[i] x ≤ 1}

/-- The inverse Ackermann function: the least index `k ≥ 2` with `α_k x ≤ 3`. -/
noncomputable def invAckermann (x : ℕ) : ℕ := sInf {k | 2 ≤ k ∧ alpha (k - 2) x ≤ 3}

lemma alpha_zero (x : ℕ) : alpha 0 x = Nat.clog 2 x := rfl

lemma alpha_succ_of_le_one (k : ℕ) {x : ℕ} (hx : x ≤ 1) : alpha (k + 1) x = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl hx)

lemma alpha_of_le_one (k : ℕ) {x : ℕ} (hx : x ≤ 1) : alpha k x = 0 := by
  rcases k with _ | k
  · exact Nat.clog_of_right_le_one hx 2
  · exact alpha_succ_of_le_one k hx

/-- If `f y < y` for all `y > 1`, some iterate of `f` is at most `1`. -/
lemma exists_iterate_le_one {f : ℕ → ℕ} (hf : ∀ y, 1 < y → f y < y) (x : ℕ) :
    ∃ i, f^[i] x ≤ 1 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.lt_or_ge 1 x with hx | hx
    · obtain ⟨i, hi⟩ := ih (f x) (hf x hx)
      exact ⟨i + 1, hi⟩
    · exact ⟨0, hx⟩

lemma sInf_iterate {f : ℕ → ℕ} (hf : ∀ y, 1 < y → f y < y) {x : ℕ} (hx : 1 < x) :
    sInf {i | f^[i] x ≤ 1} = 1 + sInf {i | f^[i] (f x) ≤ 1} := by
  apply le_antisymm
  · have h : f^[sInf {i | f^[i] (f x) ≤ 1}] (f x) ≤ 1 :=
      Nat.sInf_mem (s := {i | f^[i] (f x) ≤ 1}) (exists_iterate_le_one hf (f x))
    refine Nat.sInf_le ?_
    rw [Set.mem_ofPred_eq, add_comm]
    exact h
  · have h : f^[sInf {i | f^[i] x ≤ 1}] x ≤ 1 :=
      Nat.sInf_mem (s := {i | f^[i] x ≤ 1}) (exists_iterate_le_one hf x)
    rcases hs : sInf {i | f^[i] x ≤ 1} with _ | i
    · rw [hs] at h; exact absurd h (not_le.2 hx)
    · rw [hs] at h
      have : sInf {i | f^[i] (f x) ≤ 1} ≤ i := Nat.sInf_le h
      omega

lemma clog_lt {x : ℕ} (hx : 1 < x) : Nat.clog 2 x < x := by
  have h : Nat.clog 2 x ≤ x - 1 := by
    refine Nat.clog_le_of_le_pow ?_
    have := Nat.lt_two_pow_self (n := x - 1)
    omega
  omega

lemma alpha_lt (k : ℕ) : ∀ x, 1 < x → alpha k x < x := by
  induction k with
  | zero => exact fun x hx => clog_lt hx
  | succ k ih =>
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ihx =>
      intro hx
      have h1 : alpha (k + 1) x = 1 + alpha (k + 1) (alpha k x) := sInf_iterate ih hx
      have h2 := ih x hx
      rcases Nat.lt_or_ge 1 (alpha k x) with h3 | h3
      · have := ihx _ h2 h3; omega
      · rw [alpha_succ_of_le_one k h3] at h1; omega

/-- The recursion for the functions `α_k`. -/
theorem alpha_succ (k : ℕ) {x : ℕ} (hx : 1 < x) :
    alpha (k + 1) x = 1 + alpha (k + 1) (alpha k x) := sInf_iterate (alpha_lt k) hx

lemma alpha_le_sub_two (k : ℕ) : ∀ y, 4 ≤ y → alpha k y ≤ y - 2 := by
  induction k with
  | zero =>
    intro y hy
    refine Nat.clog_le_of_le_pow ?_
    obtain ⟨z, rfl⟩ : ∃ z, y = z + 4 := ⟨y - 4, by omega⟩
    have := Nat.lt_two_pow_self (n := z)
    have h2 : 2 ^ (z + 4 - 2) = 4 * 2 ^ z := by
      rw [show z + 4 - 2 = z + 2 by omega, pow_add]; ring
    omega
  | succ k ih =>
    intro y hy
    rw [alpha_succ k (by omega)]
    have h1 := ih y hy
    rcases Nat.lt_or_ge 1 (alpha k y) with h3 | h3
    · have := alpha_lt (k + 1) _ h3; omega
    · rw [alpha_succ_of_le_one k h3]; omega

lemma exists_alpha_le_three (x : ℕ) : ∃ k, alpha k x ≤ 3 := by
  have key : ∀ k, alpha k x ≤ 3 ∨ alpha k x + k ≤ x := by
    intro k
    induction k with
    | zero =>
      rcases Nat.lt_or_ge 1 x with hx | hx
      · right; have := alpha_lt 0 x hx; omega
      · left; rw [alpha_of_le_one 0 hx]; omega
    | succ k ih =>
      rcases Nat.lt_or_ge 1 x with hx | hx
      swap
      · left; rw [alpha_of_le_one _ hx]; omega
      have h1 := alpha_succ k hx
      rcases Nat.lt_or_ge (alpha k x) 4 with h2 | h2
      · left
        rcases Nat.lt_or_ge 1 (alpha k x) with h3 | h3
        · have := alpha_lt (k + 1) _ h3; omega
        · rw [alpha_succ_of_le_one k h3] at h1; omega
      · right
        have := alpha_le_sub_two (k + 1) _ h2
        omega
  rcases key x with h | h
  · exact ⟨x, h⟩
  · exact ⟨x, by omega⟩

/-- The defining properties of `α x`. -/
lemma invAckermann_spec (x : ℕ) :
    2 ≤ invAckermann x ∧ alpha (invAckermann x - 2) x ≤ 3 := by
  obtain ⟨k, hk⟩ := exists_alpha_le_three x
  exact Nat.sInf_mem (s := {k | 2 ≤ k ∧ alpha (k - 2) x ≤ 3}) ⟨k + 2, by omega, by simpa using hk⟩

/-! ### Comparison with the hierarchy `tow` -/

lemma tow_one (i : ℕ) : tow 1 i = 2 ^ i := by
  induction i with
  | zero => rw [tow, pow_zero]
  | succ i ih =>
    have h : ∀ i, tow 0 i = 2 := fun i => by rw [tow]
    rw [tow, h, ih, pow_succ]

lemma le_tow_alpha (k : ℕ) : ∀ x, x ≤ tow (k + 1) (alpha k x) := by
  induction k with
  | zero =>
    intro x
    rw [tow_one]
    exact Nat.le_pow_clog (by norm_num) x
  | succ k ih =>
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ihx =>
      rcases Nat.lt_or_ge 1 x with hx | hx
      swap
      · exact hx.trans (tow_pos _ _)
      rw [alpha_succ k hx, Nat.add_comm 1, tow]
      set h := tow (k + 1 + 1) (alpha (k + 1) (alpha k x))
      calc x ≤ tow (k + 1) (alpha k x) := ih x
        _ ≤ tow (k + 1) h := tow_mono _ (ihx _ (alpha_lt k x hx))
        _ ≤ h * tow (k + 1) h := Nat.le_mul_of_pos_left _ (tow_pos _ _)

lemma two_le_tow (m : ℕ) {i : ℕ} (hi : 1 ≤ i) : 2 ≤ tow m i := by
  induction m with
  | zero => rw [tow]
  | succ m ih =>
    refine le_trans ?_ (tow_mono _ hi)
    rw [tow, tow, one_mul]
    clear ih hi
    induction m with
    | zero => rw [tow]
    | succ m ih => rw [tow, tow, one_mul]; exact ih

lemma tow_mul_two_pow (m i x : ℕ) : tow (m + 1) i * 2 ^ x ≤ tow (m + 1) (i + x) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [← add_assoc, tow, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul ih (two_le_tow m (tow_pos _ _))

end InterleavingConvexCurves
