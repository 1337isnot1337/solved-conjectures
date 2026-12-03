import Mathlib

/-!
# Pairs of binary words

A 123-avoiding permutation of `Fin n` is encoded by a pair `x = (p, w)` of binary words of
length `n` (see `FtzGamma.Encoding`): `p j` is the colour of the position `j` and `w v` the
colour of the value `v`, colour `true` (called A) meaning "starts an ascent".

This file defines the statistics of such pairs:
* `cnt p a b`, the number of letters `true` of `p` in the interval `[a, b)`;
* `Phi x i = T_A(i) - k` and `Psi x i = k_B - T_B(i)`, where `T_A(i)`, `T_B(i)` count the
  occurrences of each colour among the first `i` positions and values, and `k = #A`;
* the Dyck condition `Dyck`, the absence of fixed points `NoFix` and the excedance number
  `excW`.

It also proves the general inequalities used to analyse the groups and the counting identity
`two_mul_excW_add_card_act`, which shows that every group polynomial has centre `n/2`.
-/

namespace FtzGamma

open Finset

/-- A pair of binary words of length `n` (positions, values). -/
abbrev Word (n : ℕ) := (Fin n → Bool) × (Fin n → Bool)

variable {n : ℕ}

/-! ### Counting letters in intervals -/

/-- Letter `j` of a binary word as `0/1`, and `0` outside the word. -/
def bit (p : Fin n → Bool) (j : ℕ) : ℕ := if h : j < n then (p ⟨j, h⟩).toNat else 0

/-- Number of letters `true` of `p` in the interval `[a, b)`. -/
def cnt (p : Fin n → Bool) (a b : ℕ) : ℕ := ∑ j ∈ Ico a b, bit p j

section cnt

variable (p : Fin n → Bool)

lemma bit_le_one (j : ℕ) : bit p j ≤ 1 := by
  unfold bit; split_ifs
  · exact Bool.toNat_le _
  · exact zero_le_one

lemma bit_of_ge {j : ℕ} (h : n ≤ j) : bit p j = 0 := by
  simp [bit, show ¬ j < n by omega]

lemma bit_fin (j : Fin n) : bit p j = (p j).toNat := by
  simp [bit, j.isLt]

lemma cnt_add {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) : cnt p a b + cnt p b c = cnt p a c :=
  sum_Ico_consecutive _ hab hbc

@[simp] lemma cnt_self (a : ℕ) : cnt p a a = 0 := by simp [cnt]

lemma cnt_succ {a b : ℕ} (h : a ≤ b) : cnt p a (b + 1) = cnt p a b + bit p b :=
  sum_Ico_succ_top h _

lemma cnt_le (a b : ℕ) : cnt p a b ≤ b - a := by
  calc cnt p a b ≤ ∑ _j ∈ Ico a b, 1 := sum_le_sum fun j _ => bit_le_one p j
    _ = b - a := by simp

lemma cnt_mono {a a' b b' : ℕ} (ha : a' ≤ a) (hb : b ≤ b') : cnt p a b ≤ cnt p a' b' :=
  sum_le_sum_of_subset (Ico_subset_Ico ha hb)

lemma cnt_of_ge {a b : ℕ} (h : n ≤ b) : cnt p a b = cnt p a n := by
  rcases le_total a n with ha | ha
  · rw [← cnt_add p ha h]
    have : cnt p n b = 0 := sum_eq_zero fun j hj => bit_of_ge p (by simp at hj; omega)
    omega
  · have h1 : cnt p a b = 0 := sum_eq_zero fun j hj => bit_of_ge p (by simp at hj; omega)
    have h2 : cnt p a n = 0 := sum_eq_zero fun j hj => bit_of_ge p (by simp at hj; omega)
    rw [h1, h2]

/-- `cnt` as the cardinality of a set of indices. -/
lemma cnt_eq_card (a b : ℕ) :
    cnt p a b = (univ.filter fun v : Fin n => a ≤ v.val ∧ v.val < b ∧ p v = true).card := by
  rw [card_filter]
  have e : ∑ v : Fin n, (if a ≤ v.val ∧ v.val < b ∧ p v = true then 1 else 0)
      = ∑ j ∈ range n, (if j ∈ Ico a b then bit p j else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if j ∈ Ico a b then bit p j else 0)]
    refine sum_congr rfl fun v _ => ?_
    simp only [mem_Ico, bit_fin]
    cases p v <;> simp
  rw [e, ← sum_filter, cnt]
  symm
  refine sum_subset (fun j hj => by simp at hj ⊢; omega) fun j hj hj' => ?_
  simp at hj hj'
  exact bit_of_ge p (by omega)

end cnt

/-! ### Statistics of a pair of words -/

/-- Number of occurrences of colour A at index `j` (`0`, `1` or `2`). -/
def sv (x : Word n) (j : ℕ) : ℕ := bit x.1 j + bit x.2 j

/-- The number `k` of positions of colour A. -/
def kA (x : Word n) : ℕ := cnt x.1 0 n

/-- `Phi x i = T_A(i) - k`: occurrences of A among the first `i` indices, minus `k`. -/
def Phi (x : Word n) (i : ℕ) : ℤ := cnt x.1 0 i + cnt x.2 0 i - kA x

/-- `Psi x i = (n - k) - T_B(i)`. -/
def Psi (x : Word n) (i : ℕ) : ℤ := Phi x i + n - 2 * i

/-- Both words have the same number of letters A. -/
def Balanced (x : Word n) : Prop := cnt x.1 0 n = cnt x.2 0 n

/-- The Dyck condition at `i`: among the first `i` positions there are at least as many A as
among the `i + 1` largest values. -/
def DyckAt (x : Word n) (i : ℕ) : Prop := cnt x.2 (n - (i + 1)) n ≤ cnt x.1 0 i

/-- The mirror form of the Dyck condition. -/
def DyckAt' (x : Word n) (i : ℕ) : Prop := cnt x.1 (n - (i + 1)) n ≤ cnt x.2 0 i

/-- The Dyck condition: the pair is the canonical encoding of a 123-avoiding permutation. -/
def Dyck (x : Word n) : Prop := ∀ i < n, DyckAt x i

/-- No index is a fixed point of the decoded permutation. -/
def NoFix (x : Word n) : Prop :=
  ∀ j < n, ¬(bit x.1 j = 1 ∧ bit x.2 j = 1 ∧ Phi x j = -1) ∧
    ¬(bit x.1 j = 0 ∧ bit x.2 j = 0 ∧ Psi x j = 1)

/-- Position `j` is an excedance of the decoded permutation. -/
def ePos (x : Word n) (j : ℕ) : ℕ :=
  if bit x.1 j = 1 then (if Phi x (j + 1) ≤ 0 then 1 else 0)
  else (if 0 ≤ Psi x (j + 1) then 1 else 0)

/-- Value `j` is the image of an anti-excedance (the analogue of `ePos` for the values). -/
def eVal (x : Word n) (j : ℕ) : ℕ :=
  if bit x.2 j = 1 then (if Phi x (j + 1) ≤ 0 then 1 else 0)
  else (if 0 ≤ Psi x (j + 1) then 1 else 0)

/-- The number of excedances of the decoded permutation. -/
def excW (x : Word n) : ℕ := ∑ j ∈ range n, ePos x j

/-- The left height `H_i = P(i) - W'(i)`. -/
def Hh (x : Word n) (i : ℕ) : ℤ := cnt x.1 0 i - cnt x.2 (n - i) n

/-- The right height `J_i = W(i) - P'(i)`. -/
def Jh (x : Word n) (i : ℕ) : ℤ := cnt x.2 0 i - cnt x.1 (n - i) n

open Classical in
/-- The encodings of the 123-avoiding derangements of `Fin n`. -/
noncomputable def goodWords (n : ℕ) : Finset (Word n) :=
  univ.filter fun x => Balanced x ∧ Dyck x ∧ NoFix x

/-! ### Basic properties -/

section basic

variable (x : Word n)

lemma sv_le_two (j : ℕ) : sv x j ≤ 2 := by
  have := bit_le_one x.1 j; have := bit_le_one x.2 j; unfold sv; omega

lemma Phi_succ (j : ℕ) : Phi x (j + 1) = Phi x j + sv x j := by
  simp only [Phi, sv, cnt_succ _ (Nat.zero_le j)]; push_cast; ring

lemma Psi_succ (j : ℕ) : Psi x (j + 1) = Psi x j + sv x j - 2 := by
  simp only [Psi, Phi_succ]; push_cast; ring

lemma Phi_mono {i i' : ℕ} (h : i ≤ i') : Phi x i ≤ Phi x i' := by
  induction i', h using Nat.le_induction with
  | base => exact le_rfl
  | succ i' _ ih => rw [Phi_succ]; have : (0 : ℤ) ≤ sv x i' := by positivity
                    linarith

lemma Psi_anti {i i' : ℕ} (h : i ≤ i') : Psi x i' ≤ Psi x i := by
  induction i', h using Nat.le_induction with
  | base => exact le_rfl
  | succ i' _ ih =>
    rw [Psi_succ]; have : (sv x i' : ℤ) ≤ 2 := by exact_mod_cast sv_le_two x i'
    linarith

lemma Phi_zero : Phi x 0 = -(kA x : ℤ) := by simp [Phi]

lemma kA_le : kA x ≤ n := by have := cnt_le x.1 0 n; unfold kA; omega

lemma Phi_n (hb : Balanced x) : Phi x n = kA x := by
  unfold Phi kA; rw [← hb]; ring

lemma Psi_zero : Psi x 0 = n - (kA x : ℤ) := by simp [Psi, Phi_zero]; ring

lemma Psi_n (hb : Balanced x) : Psi x n = (kA x : ℤ) - n := by
  rw [Psi, Phi_n x hb]; ring

/-- `Φ(i) + Φ(n-i) = H_i + J_i`. -/
lemma Phi_add_Phi (hb : Balanced x) (i : ℕ) :
    Phi x i + Phi x (n - i) = Hh x i + Jh x i := by
  have h1 := cnt_add x.1 (Nat.zero_le (n - i)) (Nat.sub_le n i)
  have h2 := cnt_add x.2 (Nat.zero_le (n - i)) (Nat.sub_le n i)
  unfold Phi Hh Jh kA
  unfold Balanced at hb
  push_cast [← h1, ← h2] at *
  have : ((cnt x.1 0 (n - i) : ℤ) + cnt x.1 (n - i) n) = cnt x.2 0 (n - i) + cnt x.2 (n - i) n := by
    exact_mod_cast (h1.trans (hb.trans h2.symm))
  linarith

lemma Psi_add_Psi (hb : Balanced x) {i : ℕ} (hi : i ≤ n) :
    Psi x i + Psi x (n - i) = Hh x i + Jh x i := by
  rw [Psi, Psi, ← Phi_add_Phi x hb i, Nat.cast_sub hi]; ring

/-- The two forms of the Dyck condition are exchanged by `i ↦ n - 1 - i`. -/
lemma dyckAt_iff_dyckAt' (hb : Balanced x) {i : ℕ} (hi : i < n) :
    DyckAt x i ↔ DyckAt' x (n - 1 - i) := by
  unfold DyckAt DyckAt'
  have e1 : n - (n - 1 - i + 1) = i := by omega
  have e2 : n - (i + 1) = n - 1 - i := by omega
  rw [e1, e2]
  have h1 := cnt_add x.1 (Nat.zero_le i) hi.le
  have h2 := cnt_add x.2 (Nat.zero_le (n - 1 - i)) (show n - 1 - i ≤ n by omega)
  unfold Balanced at hb
  omega

/-- For odd `n = 2i + 1`, the Dyck condition at the middle index says `Φ(i) ≥ 0`. -/
lemma dyckAt_middle (hb : Balanced x) {i : ℕ} (hn : n = 2 * i + 1) :
    DyckAt x i ↔ 0 ≤ Phi x i := by
  unfold DyckAt Phi kA
  rw [show n - (i + 1) = i by omega]
  have h1 := cnt_add x.2 (Nat.zero_le i) (show i ≤ n by omega)
  unfold Balanced at hb
  constructor <;> intro h <;> omega

/-! Lower bounds for the Dyck slacks in the centre (`2i + 2 ≤ n`). -/

lemma slack_ge_Phi (hb : Balanced x) {i : ℕ} (hi : 2 * i + 2 ≤ n) :
    Phi x (i + 1) - 1 ≤ (cnt x.1 0 i : ℤ) - cnt x.2 (n - (i + 1)) n ∧
    Phi x (i + 1) - 1 ≤ (cnt x.2 0 i : ℤ) - cnt x.1 (n - (i + 1)) n := by
  have p1 := cnt_succ x.1 (Nat.zero_le i)
  have w1 := cnt_succ x.2 (Nat.zero_le i)
  have bp := bit_le_one x.1 i
  have bw := bit_le_one x.2 i
  have hp := cnt_add x.1 (Nat.zero_le (i + 1)) (show i + 1 ≤ n by omega)
  have hw := cnt_add x.2 (Nat.zero_le (i + 1)) (show i + 1 ≤ n by omega)
  have mp := cnt_mono x.1 (show i + 1 ≤ n - (i + 1) by omega) (le_refl n)
  have mw := cnt_mono x.2 (show i + 1 ≤ n - (i + 1) by omega) (le_refl n)
  unfold Balanced at hb
  unfold Phi kA
  constructor <;> omega

lemma slack_ge_Psi (hb : Balanced x) {i : ℕ} (hi : 2 * i + 2 ≤ n) :
    Psi x (n - (i + 1)) - 1 ≤ (cnt x.1 0 i : ℤ) - cnt x.2 (n - (i + 1)) n ∧
    Psi x (n - (i + 1)) - 1 ≤ (cnt x.2 0 i : ℤ) - cnt x.1 (n - (i + 1)) n := by
  have hp := cnt_add x.1 (Nat.zero_le (n - (i + 1))) (show n - (i + 1) ≤ n by omega)
  have hw := cnt_add x.2 (Nat.zero_le (n - (i + 1))) (show n - (i + 1) ≤ n by omega)
  have hp' := cnt_add x.1 (Nat.zero_le i) (show i ≤ n - (i + 1) by omega)
  have hw' := cnt_add x.2 (Nat.zero_le i) (show i ≤ n - (i + 1) by omega)
  have lp := cnt_le x.1 i (n - (i + 1))
  have lw := cnt_le x.2 i (n - (i + 1))
  unfold Balanced at hb
  unfold Psi Phi kA
  rw [Nat.cast_sub (show i + 1 ≤ n by omega)]
  constructor <;> push_cast <;> omega

end basic

/-! ### The occurrence count -/

/-- A nondecreasing integer sequence with steps at most `2`, never jumping from `-1` to `1`:
the total increase while staying `≤ 0` is `min (φ N) 0 - φ 0`. -/
lemma sum_steps_nonpos (φ : ℕ → ℤ) (N : ℕ) (h0 : φ 0 ≤ 0)
    (h : ∀ j < N, φ j ≤ φ (j + 1) ∧ φ (j + 1) ≤ φ j + 2 ∧ ¬(φ j = -1 ∧ φ (j + 1) = 1)) :
    ∑ j ∈ range N, (if φ (j + 1) ≤ 0 then φ (j + 1) - φ j else 0) = min (φ N) 0 - φ 0 := by
  induction N with
  | zero => simp; omega
  | succ N ih =>
    rw [sum_range_succ, ih fun j hj => h j (by omega)]
    obtain ⟨h1, h2, h3⟩ := h N (by omega)
    split_ifs with h4 <;> omega

/-- Each index carries `0`, `1` or `2` "eligible" occurrences, and there are `n` of them in
total: `k` of colour A and `n - k` of colour B. -/
lemma sum_ePos_add_eVal {x : Word n} (hb : Balanced x) (hf : NoFix x) :
    ∑ j ∈ range n, ((ePos x j + eVal x j : ℕ) : ℤ) = n := by
  have hterm : ∀ j, ((ePos x j + eVal x j : ℕ) : ℤ)
      = (if Phi x (j + 1) ≤ 0 then Phi x (j + 1) - Phi x j else 0)
        + (if -Psi x (j + 1) ≤ 0 then -Psi x (j + 1) - -Psi x j else 0) := by
    intro j
    have b1 := bit_le_one x.1 j
    have b2 := bit_le_one x.2 j
    have e1 := Phi_succ x j
    have e2 := Psi_succ x j
    unfold ePos eVal
    unfold sv at e1 e2
    interval_cases hp : bit x.1 j <;> interval_cases hq : bit x.2 j <;>
      split_ifs <;> first | contradiction | omega
  rw [sum_congr rfl fun j _ => hterm j, sum_add_distrib]
  have hA : ∀ j < n, Phi x j ≤ Phi x (j + 1) ∧ Phi x (j + 1) ≤ Phi x j + 2 ∧
      ¬(Phi x j = -1 ∧ Phi x (j + 1) = 1) := by
    intro j hj
    have := Phi_succ x j
    have hs := sv_le_two x j
    have b1 := bit_le_one x.1 j
    have b2 := bit_le_one x.2 j
    have := (hf j hj).1
    unfold sv at *
    refine ⟨by omega, by omega, ?_⟩
    rintro ⟨h1, h2⟩
    interval_cases hp : bit x.1 j <;> interval_cases hq : bit x.2 j <;> simp_all
  have hB : ∀ j < n, -Psi x j ≤ -Psi x (j + 1) ∧ -Psi x (j + 1) ≤ -Psi x j + 2 ∧
      ¬(-Psi x j = -1 ∧ -Psi x (j + 1) = 1) := by
    intro j hj
    have := Psi_succ x j
    have hs := sv_le_two x j
    have b1 := bit_le_one x.1 j
    have b2 := bit_le_one x.2 j
    have := (hf j hj).2
    unfold sv at *
    refine ⟨by omega, by omega, ?_⟩
    rintro ⟨h1, h2⟩
    interval_cases hp : bit x.1 j <;> interval_cases hq : bit x.2 j <;> simp_all
  have hk := kA_le x
  rw [sum_steps_nonpos _ n (by rw [Phi_zero]; omega) hA,
    sum_steps_nonpos (fun i => -Psi x i) n (by simp only [Psi_zero]; omega) hB, Phi_n x hb,
    Phi_zero, Psi_n x hb, Psi_zero]
  have := kA_le x
  omega

/-- The active indices: mixed indices where exactly one colour is still below its quota. -/
noncomputable def act (x : Word n) : Finset ℕ := by
  classical exact (range n).filter fun j => sv x j = 1 ∧ ¬(Phi x (j + 1) ≤ 0 ↔ 0 ≤ Psi x (j + 1))

/-- The occurrence count: `2 exc + L = n + 2 ∑_{active} ePos`. -/
theorem two_mul_excW_add_card_act {x : Word n} (hb : Balanced x) (hf : NoFix x) :
    2 * excW x + (act x).card = n + 2 * ∑ j ∈ act x, ePos x j := by
  classical
  have hsum := sum_ePos_add_eVal hb hf
  have hsplit : ∀ f : ℕ → ℤ, ∑ j ∈ range n, f j
      = ∑ j ∈ act x, f j + ∑ j ∈ (range n).filter (fun j => j ∉ act x), f j := by
    intro f
    rw [← sum_filter_add_sum_filter_not (range n) (· ∈ act x)]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext j; simp only [act, mem_filter]; tauto
  have hact : ∀ j ∈ act x, ((ePos x j + eVal x j : ℕ) : ℤ) = 1 := by
    intro j hj
    simp only [act, mem_filter] at hj
    obtain ⟨-, hs, hne⟩ := hj
    unfold sv at hs
    have b1 := bit_le_one x.1 j
    have b2 := bit_le_one x.2 j
    unfold ePos eVal
    interval_cases hp : bit x.1 j <;> interval_cases hq : bit x.2 j <;> simp_all <;>
      split_ifs <;> simp_all
  have hnact : ∀ j ∈ (range n).filter (fun j => j ∉ act x),
      ((ePos x j + eVal x j : ℕ) : ℤ) = 2 * (ePos x j : ℤ) := by
    intro j hj
    simp only [act, mem_filter, not_and, mem_range] at hj
    obtain ⟨hjn, hj⟩ := hj
    have hj := hj hjn
    have b1 := bit_le_one x.1 j
    have b2 := bit_le_one x.2 j
    unfold ePos eVal
    unfold sv at hj
    interval_cases hp : bit x.1 j <;> interval_cases hq : bit x.2 j <;> simp_all <;>
      split_ifs <;> simp_all
  rw [hsplit, sum_congr rfl hact, sum_congr rfl hnact] at hsum
  have hexc : (excW x : ℤ) = ∑ j ∈ act x, (ePos x j : ℤ)
      + ∑ j ∈ (range n).filter (fun j => j ∉ act x), (ePos x j : ℤ) := by
    rw [excW, Nat.cast_sum, hsplit]
  have : ((2 * excW x + (act x).card : ℕ) : ℤ) = ((n + 2 * ∑ j ∈ act x, ePos x j : ℕ) : ℤ) := by
    push_cast
    rw [hexc, ← mul_sum] at *
    simp only [sum_const, nsmul_eq_mul, mul_one] at hsum
    linarith
  exact_mod_cast this

end FtzGamma
