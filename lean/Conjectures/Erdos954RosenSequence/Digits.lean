import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Digit arithmetic for the finite check

A sequence `s` with values below `X` is stored as the number `∑ n < N, s n * X ^ n`. This file
gives the identities that turn a few operations on such numbers into statements about every
digit, and the pair count `cnt2` whose values are the digits in the application.
-/

namespace Erdos954RosenSequence

open Finset

/-- Twice the number of pairs `0 ≤ x ≤ y`, `y ∈ S`, `x ∈ S ∪ {0}` with `x + y ≤ n`, written as
ordered pairs in `S`, plus the diagonal, plus twice the pairs with zero. -/
def cnt2 (S : Finset ℕ) (n : ℕ) : ℕ :=
  #{p ∈ S ×ˢ S | p.1 + p.2 ≤ n} + #{x ∈ S | 2 * x ≤ n} + 2 * #{x ∈ S | x ≤ n}

theorem cnt2_le (S : Finset ℕ) (n : ℕ) : cnt2 S n ≤ #S * #S + 3 * #S := by
  have h1 := card_filter_le (S ×ˢ S) (fun p => p.1 + p.2 ≤ n)
  have h2 := card_filter_le S (fun x => 2 * x ≤ n)
  have h3 := card_filter_le S (fun x => x ≤ n)
  rw [card_product] at h1
  unfold cnt2
  omega

/-- The number with digits `s 0, …, s (N - 1)` in base `X`. -/
def val (X : ℕ) (s : ℕ → ℕ) (N : ℕ) : ℕ := ∑ n ∈ range N, s n * X ^ n

variable {X : ℕ}

theorem val_succ (s : ℕ → ℕ) (N : ℕ) : val X s (N + 1) = val X s N + s N * X ^ N := by
  simp [val, sum_range_succ]

theorem val_lt {s : ℕ → ℕ} (hs : ∀ n, s n < X) (N : ℕ) : val X s N < X ^ N := by
  induction N with
  | zero => simp [val]
  | succ N ih =>
    rw [val_succ, pow_succ]
    have : (s N + 1) * X ^ N ≤ X * X ^ N := Nat.mul_le_mul_right _ (hs N)
    nlinarith

theorem val_split (s : ℕ → ℕ) (n m : ℕ) :
    val X s (n + m) = val X s n + X ^ n * val X (fun i => s (n + i)) m := by
  simp only [val, sum_range_add, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pow_add]; ring

theorem val_mod {s : ℕ → ℕ} (hs : ∀ n, s n < X) (n m : ℕ) :
    val X s (n + m) % X ^ n = val X s n := by
  rw [val_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (val_lt hs n)]

theorem val_digit {s : ℕ → ℕ} (hs : ∀ n, s n < X) {n N : ℕ} (h : n < N) :
    val X s N / X ^ n % X = s n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
  have hX : 0 < X := lt_of_le_of_lt (Nat.zero_le _) (hs 0)
  have h1 := val_split (X := X) s n (1 + m)
  have h2 := val_split (X := X) (fun i => s (n + i)) 1 m
  rw [show n + m + 1 = n + (1 + m) by ring, h1, Nat.add_mul_div_left _ _ (pow_pos hX n),
    Nat.div_eq_of_lt (val_lt hs n), zero_add, h2]
  simp [val, Nat.mod_eq_of_lt (hs n)]

/-- Every number below `X ^ N` is given by its digits. -/
theorem exists_val (hX : 0 < X) (N D : ℕ) (h : D < X ^ N) :
    ∃ d : ℕ → ℕ, (∀ n, d n < X) ∧ D = val X d N := by
  refine ⟨fun n => D / X ^ n % X, fun n => Nat.mod_lt _ hX, ?_⟩
  have key : ∀ N, D % X ^ N = val X (fun n => D / X ^ n % X) N := by
    intro N
    induction N with
    | zero => simp [val, Nat.mod_one]
    | succ N ih => rw [val_succ, ← ih, pow_succ, Nat.mod_mul]; ring
  rw [← key, Nat.mod_eq_of_lt h]

theorem val_add (s t : ℕ → ℕ) (N : ℕ) :
    val X s N + val X t N = val X (fun n => s n + t n) N := by
  simp [val, add_mul, sum_add_distrib]

theorem val_mul (c : ℕ) (s : ℕ → ℕ) (N : ℕ) :
    val X s N * c = val X (fun n => s n * c) N := by
  simp only [val, sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem val_congr_iff {s t : ℕ → ℕ} (hs : ∀ n, s n < X) (ht : ∀ n < N, t n < X)
    (h : val X s N = val X t N) {n : ℕ} (hn : n < N) : s n = t n := by
  have h0 : 0 < X := lt_of_le_of_lt (Nat.zero_le _) (hs 0)
  have e : val X t N = val X (fun n => if n < N then t n else 0) N :=
    sum_congr rfl fun i hi => by simp [mem_range.mp hi]
  have := val_digit hs hn
  rw [h, e, val_digit (fun n => by split_ifs with q; exacts [ht n q, h0]) hn] at this
  simpa [hn] using this.symm

theorem val_one (hX : 0 < X) (N : ℕ) : val X (fun _ => 1) N * (X - 1) + 1 = X ^ N := by
  obtain ⟨x, rfl⟩ : ∃ x, X = x + 1 := ⟨X - 1, by omega⟩
  induction N with
  | zero => simp [val]
  | succ N ih =>
    rw [val_succ, pow_succ]
    simp only [Nat.add_sub_cancel] at ih ⊢
    nlinarith [ih]

theorem val_id (hX : 0 < X) (N : ℕ) :
    val X (fun n => n) (N + 1) * (X - 1) + val X (fun _ => 1) (N + 1) = X ^ (N + 1) * N + 1 := by
  obtain ⟨x, rfl⟩ : ∃ x, X = x + 1 := ⟨X - 1, by omega⟩
  induction N with
  | zero => simp [val]
  | succ N ih =>
    rw [val_succ, val_succ (fun _ => 1), pow_succ (x + 1) (N + 1)]
    simp only [Nat.add_sub_cancel] at ih ⊢
    nlinarith [ih]

/-- The digits `[e ≤ n]` are the partial sums of the single digit at `e`. -/
theorem val_step (hX : 0 < X) {e N : ℕ} (h : e ≤ N) :
    val X (fun n => if e ≤ n then 1 else 0) N * (X - 1) + X ^ e = X ^ N := by
  obtain ⟨x, rfl⟩ : ∃ x, X = x + 1 := ⟨X - 1, by omega⟩
  induction N, h using Nat.le_induction with
  | base =>
    have : val (x + 1) (fun n => if e ≤ n then 1 else 0) e = 0 :=
      sum_eq_zero fun i hi => by simp [mem_range.mp hi]
    rw [this]; simp
  | succ N hN ih =>
    rw [val_succ, pow_succ, ite_eq_left hN]
    simp only [Nat.add_sub_cancel] at ih ⊢
    nlinarith [ih]

theorem val_card {ι : Type*} (hX : 0 < X) (S : Finset ι) (e : ι → ℕ) {N : ℕ}
    (h : ∀ i ∈ S, e i ≤ N) :
    val X (fun n => #{i ∈ S | e i ≤ n}) N * (X - 1) + ∑ i ∈ S, X ^ e i = X ^ N * #S := by
  have : val X (fun n => #{i ∈ S | e i ≤ n}) N =
      ∑ i ∈ S, val X (fun n => if e i ≤ n then 1 else 0) N := by
    simp only [val, card_filter, sum_mul]
    rw [sum_comm]
  rw [this, sum_mul, ← sum_add_distrib, sum_congr rfl fun i hi => val_step hX (h i hi)]
  simp [mul_comm]

/-- The number whose digits are the pair counts of `S`. -/
theorem val_cnt2 (hX : 0 < X) (S : Finset ℕ) {N : ℕ} (h : ∀ x ∈ S, 2 * x ≤ N) :
    val X (cnt2 S) N * (X - 1) + ((∑ x ∈ S, X ^ x) * (∑ x ∈ S, X ^ x) +
      ∑ x ∈ S, X ^ (2 * x) + 2 * ∑ x ∈ S, X ^ x) = X ^ N * (#S * #S + 3 * #S) := by
  have h1 := val_card hX (S ×ˢ S) (fun p => p.1 + p.2) (N := N) (fun p hp => by
    have := h _ (mem_product.mp hp).1; have := h _ (mem_product.mp hp).2; omega)
  have h2 := val_card hX S (fun x => 2 * x) h
  have h3 := val_card hX S (fun x => x) (N := N) (fun x hx => by have := h x hx; omega)
  have e : (∑ p ∈ S ×ˢ S, X ^ (p.1 + p.2)) = (∑ x ∈ S, X ^ x) * ∑ x ∈ S, X ^ x := by
    rw [sum_mul_sum, sum_product]; simp only [pow_add]
  rw [e, card_product] at h1
  have e2 : val X (cnt2 S) N = val X (fun n => #{p ∈ S ×ˢ S | p.1 + p.2 ≤ n}) N +
      val X (fun n => #{x ∈ S | 2 * x ≤ n}) N + val X (fun n => #{x ∈ S | x ≤ n}) N * 2 := by
    rw [val_mul, val_add, val_add]
    refine sum_congr rfl fun n _ => ?_
    simp only [cnt2]; ring
  rw [e2]
  nlinarith [h1, h2, h3]

/-- A zero bitwise product is zero in every digit. -/
theorem digit_and {k N : ℕ} {s t : ℕ → ℕ} (hs : ∀ n, s n < 2 ^ k) (ht : ∀ n, t n < 2 ^ k)
    (h : (val (2 ^ k) s N) &&& (val (2 ^ k) t N) = 0) {n : ℕ} (hn : n < N) :
    s n &&& t n = 0 := by
  rw [← val_digit hs hn, ← val_digit ht hn, ← Nat.and_mod_two_pow, ← pow_mul,
    ← Nat.and_div_two_pow, h]
  simp

theorem lt_of_and {a k : ℕ} (ha : a < 2 ^ (k + 1)) (h : a &&& 2 ^ k = 0) : a < 2 ^ k := by
  have h1 : a.testBit k = false := by
    have := congrArg (·.testBit k) h
    simpa [Nat.testBit_and, Nat.testBit_two_pow_self] using this
  refine Nat.lt_pow_two_of_testBit a fun i hi => ?_
  rcases hi.eq_or_lt with rfl | hi
  · exact h1
  · exact Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right two_pos hi))

end Erdos954RosenSequence
