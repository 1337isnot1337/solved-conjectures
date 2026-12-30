import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# The digit set and the mixed radix expansion (`pilatte.md`)

Pilatte's Lemma 3.1 is used with the explicit pair `p = 103` and `digits`. The radices alternate
between `B q i = q ^ (2 * i + 1) - 1` and `103`.
-/

namespace ErdosNathansonSimultaneousOrders

open Finset

/-- The digit set of Pilatte's Lemma 3.1 for `p = 103`. -/
def digits : Finset ℕ := {10, 13, 14, 15, 16, 17, 22, 41, 42, 43, 46, 47, 48, 49, 50}

lemma digits_card : digits.card = 15 := by decide

lemma digits_range : ∀ d ∈ digits, 1 ≤ d ∧ d ≤ 50 := by decide

/-- The digit set does not meet `D + D + {0, 1}`. -/
lemma digits_sumfree : ∀ a ∈ digits, ∀ b ∈ digits, a + b ∉ digits ∧ a + b + 1 ∉ digits := by
  decide

/-- A triple of digits for every sum in `[33, 138)`. -/
private def table : List (ℕ × ℕ × ℕ) :=
  [
    (10, 10, 13), (10, 10, 14), (10, 10, 15), (10, 10, 16), (10, 10, 17),
    (10, 13, 15), (10, 13, 16), (10, 13, 17), (10, 14, 17), (10, 10, 22),
    (10, 16, 17), (10, 17, 17), (10, 13, 22), (10, 14, 22), (10, 15, 22),
    (10, 16, 22), (10, 17, 22), (13, 15, 22), (13, 16, 22), (13, 17, 22),
    (14, 17, 22), (10, 22, 22), (16, 17, 22), (17, 17, 22), (13, 22, 22),
    (14, 22, 22), (15, 22, 22), (16, 22, 22), (10, 10, 41), (10, 10, 42),
    (10, 10, 43), (10, 13, 41), (10, 13, 42), (10, 10, 46), (10, 10, 47),
    (10, 10, 48), (10, 10, 49), (10, 10, 50), (10, 13, 48), (10, 13, 49),
    (10, 13, 50), (10, 14, 50), (10, 15, 50), (10, 16, 50), (10, 17, 50),
    (10, 22, 46), (10, 22, 47), (10, 22, 48), (10, 22, 49), (10, 22, 50),
    (13, 22, 48), (13, 22, 49), (13, 22, 50), (14, 22, 50), (15, 22, 50),
    (16, 22, 50), (17, 22, 50), (22, 22, 46), (22, 22, 47), (10, 41, 41),
    (10, 41, 42), (10, 41, 43), (10, 42, 43), (10, 43, 43), (10, 41, 46),
    (10, 41, 47), (10, 41, 48), (10, 41, 49), (10, 41, 50), (10, 42, 50),
    (10, 43, 50), (10, 46, 48), (10, 46, 49), (10, 46, 50), (10, 47, 50),
    (10, 48, 50), (10, 49, 50), (10, 50, 50), (13, 48, 50), (13, 49, 50),
    (13, 50, 50), (14, 50, 50), (15, 50, 50), (16, 50, 50), (17, 50, 50),
    (22, 46, 50), (22, 47, 50), (22, 48, 50), (22, 49, 50), (22, 50, 50),
    (41, 41, 41), (41, 41, 42), (41, 41, 43), (41, 42, 43), (41, 43, 43),
    (41, 41, 46), (41, 41, 47), (41, 41, 48), (41, 41, 49), (41, 41, 50),
    (41, 42, 50), (41, 43, 50), (41, 46, 48), (41, 46, 49), (41, 46, 50)]

private lemma table_spec : ∀ i < 105, (table.getD i (0, 0, 0)).1 ∈ digits ∧
    (table.getD i (0, 0, 0)).2.1 ∈ digits ∧ (table.getD i (0, 0, 0)).2.2 ∈ digits ∧
    (table.getD i (0, 0, 0)).1 + (table.getD i (0, 0, 0)).2.1 +
      (table.getD i (0, 0, 0)).2.2 = 33 + i := by
  decide

/-- Three digits can be chosen with any sum in `[33, 138)`. -/
lemma exists_three_digits {n : ℕ} (h1 : 33 ≤ n) (h2 : n < 138) :
    ∃ a ∈ digits, ∃ b ∈ digits, ∃ c ∈ digits, a + b + c = n := by
  obtain ⟨ha, hb, hc, h⟩ := table_spec (n - 33) (by omega)
  exact ⟨_, ha, _, hb, _, hc, by omega⟩

/-- The odd radices. -/
def B (q i : ℕ) : ℕ := q ^ (2 * i + 1) - 1

/-- The place value of the pair of digits number `i`. -/
def H (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => H q i * (103 * B q i)

/-- The value of the `k` lowest pairs of digits `e i + B q i * r i`. -/
def lower (q : ℕ) (e r : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range k, (e i + B q i * r i) * H q i

variable {q : ℕ}

lemma le_B (hq : 2 ≤ q) (i : ℕ) : 1 ≤ B q i := by
  have : 2 ≤ q ^ (2 * i + 1) := hq.trans (Nat.le_self_pow (by omega) _)
  unfold B; omega

lemma H_pos (hq : 2 ≤ q) (k : ℕ) : 0 < H q k := by
  induction k with
  | zero => exact one_pos
  | succ k ih => exact Nat.mul_pos ih (Nat.mul_pos (by norm_num) (le_B hq k))

lemma H_dvd {i k : ℕ} (h : i ≤ k) : H q i ∣ H q k := by
  induction k, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ k _ ih => exact ih.trans (dvd_mul_right _ _)

lemma H_mono (hq : 2 ≤ q) : Monotone (H q) :=
  fun _ _ h => Nat.le_of_dvd (H_pos hq _) (H_dvd h)

lemma pow_le_H (hq : 2 ≤ q) (k : ℕ) : q ^ (k ^ 2) ≤ H q k := by
  induction k with
  | zero => simp [H]
  | succ k ih =>
    have h1 : q ^ (2 * k + 1) ≤ 103 * B q k := by
      have h2 : 2 ≤ q ^ (2 * k + 1) := hq.trans (Nat.le_self_pow (by omega) _)
      unfold B; omega
    rw [show (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) by ring, pow_add]
    exact Nat.mul_le_mul ih h1

lemma H_le (hq : 103 ≤ q) (k : ℕ) : H q k ≤ q ^ (k ^ 2 + k) := by
  induction k with
  | zero => simp [H]
  | succ k ih =>
    have h1 : 103 * B q k ≤ q ^ (2 * k + 2) := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, pow_succ']
      exact Nat.mul_le_mul hq (Nat.sub_le _ _)
    refine (Nat.mul_le_mul ih h1).trans (le_of_eq ?_) |>.trans
      (Nat.pow_le_pow_right (by omega)
        (by nlinarith : k ^ 2 + k + (2 * k + 2) ≤ (k + 1) ^ 2 + (k + 1)))
    rw [← pow_add]

lemma lower_succ (q : ℕ) (e r : ℕ → ℕ) (k : ℕ) :
    lower q e r (k + 1) = lower q e r k + (e k + B q k * r k) * H q k :=
  sum_range_succ _ _

/-- With digits in range the lower part takes less than half of its place value. -/
lemma two_mul_lower_lt {e r : ℕ → ℕ} {k : ℕ} (he : ∀ i < k, e i < B q i)
    (hr : ∀ i < k, r i ≤ 50) : 2 * lower q e r k < H q k := by
  induction k with
  | zero => simp [lower, H]
  | succ k ih =>
    have h1 := ih (fun i hi => he i (by omega)) fun i hi => hr i (by omega)
    have h2 : e k + B q k * r k + 1 ≤ 51 * B q k := by
      have := he k (by omega)
      have := Nat.mul_le_mul_left (B q k) (hr k (by omega))
      omega
    have h3 := Nat.mul_le_mul_right (H q k) h2
    have h4 := Nat.mul_le_mul_right (H q k) (Nat.mul_le_mul_right (B q k) (by norm_num : 102 ≤ 103))
    have e1 : H q (k + 1) = 103 * B q k * H q k := by rw [H]; ring
    have e2 : 51 * B q k * H q k * 2 = 102 * B q k * H q k := by ring
    have e3 : (e k + B q k * r k + 1) * H q k = (e k + B q k * r k) * H q k + H q k := by ring
    rw [lower_succ, e1]
    omega

/-- The part of a number below place `k` is its lower part. -/
lemma mod_H {e r : ℕ → ℕ} {k k' s : ℕ} (hk : k ≤ k') (he : ∀ i < k', e i < B q i)
    (hr : ∀ i < k', r i ≤ 50) : (lower q e r k' + s * H q k') % H q k = lower q e r k := by
  have hlt : lower q e r k < H q k := by
    have := two_mul_lower_lt (q := q) (k := k) (fun i hi => he i (by omega)) fun i hi => hr i (by omega)
    omega
  have h1 : H q k ∣ ∑ i ∈ Ico k k', (e i + B q i * r i) * H q i :=
    Finset.dvd_sum fun i hi => (H_dvd (mem_Ico.1 hi).1).mul_left _
  have h2 : lower q e r k' = lower q e r k + ∑ i ∈ Ico k k', (e i + B q i * r i) * H q i :=
    (sum_range_add_sum_Ico _ hk).symm
  obtain ⟨t, ht⟩ := Nat.dvd_add h1 ((H_dvd hk).mul_left s)
  rw [h2, add_assoc, ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Equal lower parts have equal digits. -/
lemma digits_eq_of_lower_eq (hq : 2 ≤ q) {e r e' r' : ℕ → ℕ} {k : ℕ}
    (he : ∀ i < k, e i < B q i) (hr : ∀ i < k, r i ≤ 50) (he' : ∀ i < k, e' i < B q i)
    (hr' : ∀ i < k, r' i ≤ 50) (h : lower q e r k = lower q e' r' k) :
    ∀ i < k, e i = e' i ∧ r i = r' i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := two_mul_lower_lt (q := q) (k := k) (fun i hi => he i (by omega)) fun i hi => hr i (by omega)
    have h2 := two_mul_lower_lt (q := q) (k := k) (fun i hi => he' i (by omega))
      fun i hi => hr' i (by omega)
    rw [lower_succ, lower_succ] at h
    have hH := H_pos hq k
    have hmod : lower q e r k = lower q e' r' k := by
      have := congrArg (· % H q k) h
      simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (show lower q e r k < H q k by omega),
        Nat.mod_eq_of_lt (show lower q e' r' k < H q k by omega)] using this
    have hdig : e k + B q k * r k = e' k + B q k * r' k :=
      Nat.eq_of_mul_eq_mul_right hH (by omega)
    have hB := le_B hq k
    have hek : e k = e' k := by
      have := congrArg (· % B q k) hdig
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (he k (by omega)),
        Nat.mod_eq_of_lt (he' k (by omega))] using this
    have hrk : r k = r' k := Nat.eq_of_mul_eq_mul_left hB (by omega)
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih (fun i hi => he i (by omega)) (fun i hi => hr i (by omega))
        (fun i hi => he' i (by omega)) (fun i hi => hr' i (by omega)) hmod i hi
    · exact ⟨hek, hrk⟩

/-- Pilatte's Lemma 5.1, with the leading digit at least `3 * m`. -/
lemma exists_expansion (hq : 2 ≤ q) {m : ℕ} (hm : 0 < m) (i t : ℕ) (ht : 3 * m ≤ t) :
    ∃ k s, ∃ x y : ℕ → ℕ, i ≤ k ∧ 3 * m ≤ s ∧ s ≤ (3 * m + 3) * 103 * q ^ (2 * k + 1) ∧
      (∀ j, i ≤ j → j < k → x j < B q j ∧ 35 ≤ y j ∧ y j < 138) ∧
      t * H q i = s * H q k + ∑ j ∈ Ico i k, (x j + B q j * y j) * H q j := by
  induction t using Nat.strong_induction_on generalizing i with
  | _ t IH =>
    by_cases hstop : t ≤ (3 * m + 3) * 103 * q ^ (2 * i + 1)
    · exact ⟨i, t, 0, 0, le_rfl, ht, hstop, fun j h1 h2 => by omega, by simp⟩
    rw [not_le] at hstop
    have hB := le_B hq i
    have hBq : B q i ≤ q ^ (2 * i + 1) := Nat.sub_le _ _
    set v := t / B q i with hv
    have hvlow : (3 * m + 3) * 103 ≤ v := by
      rw [hv, Nat.le_div_iff_mul_le hB]
      exact (Nat.mul_le_mul_left _ hBq).trans hstop.le
    -- the digit congruent to `v` modulo `103`
    set y := 35 + (v - 35) % 103 with hy
    have hyv : y % 103 = v % 103 := by omega
    have hylt : y < 138 := by omega
    set t' := (v - y) / 103 with ht'
    have hvy : v = y + 103 * t' := by omega
    have ht'3 : 3 * m ≤ t' := by omega
    have htd : t = t % B q i + B q i * v := (Nat.mod_add_div t (B q i)).symm
    have htlt : t' < t := by
      have h1 : v ≤ t := Nat.div_le_self _ _
      omega
    obtain ⟨k, s, x, ys, hik, hs1, hs2, hdig, hsum⟩ := IH t' htlt (i + 1) ht'3
    refine ⟨k, s, Function.update x i (t % B q i), Function.update ys i y, by omega, hs1, hs2,
      fun j h1 h2 => ?_, ?_⟩
    · rcases eq_or_lt_of_le h1 with rfl | h1
      · rw [Function.update_self, Function.update_self]
        exact ⟨Nat.mod_lt _ hB, by omega, hylt⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hdig j h1 h2
    have hrest : ∑ j ∈ Ico (i + 1) k,
        (Function.update x i (t % B q i) j + B q j * Function.update ys i y j) * H q j =
        ∑ j ∈ Ico (i + 1) k, (x j + B q j * ys j) * H q j := by
      refine sum_congr rfl fun j hj => ?_
      have := (mem_Ico.1 hj).1
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    rw [sum_eq_sum_Ico_succ_bot (by omega : i < k), Function.update_self, Function.update_self,
      hrest]
    have e : t * H q i = (t % B q i + B q i * y) * H q i + t' * H q (i + 1) := by
      conv_lhs => rw [htd, hvy]
      rw [H]
      ring
    rw [e, hsum]
    ring

end ErdosNathansonSimultaneousOrders
