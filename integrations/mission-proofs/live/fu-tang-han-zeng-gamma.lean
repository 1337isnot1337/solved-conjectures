import Mathlib
import Definitions.Def_Prove2MeFtzGamma

/-
Ported from Yassine Smara (@Krabs-dev), "ftz123-gamma-lean",
https://github.com/Krabs-dev/ftz123-gamma-lean, commit 33b1d65 (archived as
DOI 10.5281/zenodo.24798586), files FtzGamma/{Statement,Words,Encoding,Ballot,Groups,Cone,Weights,
GroupSum,Main}.lean. The same development is included in 1337isnot1337/solved-conjectures
(commit 63769c62, lean/Conjectures/FuTangHanZengGamma/), curated by OpenAI Codex and Cinna Davis.
The conjecture is Conjecture 5.11 of S. Fu, D. Tang, B. Han and J. Zeng.

Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Copyright the original author. This file was modified: the nine modules were merged into one file
in dependency order (imports removed, each module wrapped in its own `section`), and a final
theorem `solution` was added that applies `FtzGamma.main` to the platform's identical statement
(`ftz_G_eq` is a definitional bridge). Distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
CONDITIONS OF ANY KIND.
-/

-- ===== from ftz123/FtzGamma/Statement.lean =====
section
namespace FtzGamma

open Polynomial

/-- `π` contains the pattern 123: three positions `i < j < k` with `π i < π j < π k`. -/
def Contains123 {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ i j k : Fin n, i < j ∧ j < k ∧ π i < π j ∧ π j < π k

/-- Number of excedances: positions `i` with `i < π i`. -/
def exc {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i => i < π i)).card

open Classical in
/-- Excedance polynomial of the 123-avoiding derangements of `[n]`. -/
noncomputable def G (n : ℕ) : ℤ[X] :=
  ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => (∀ i, π i ≠ i) ∧ ¬ Contains123 π),
    (X : ℤ[X]) ^ exc π

/-- Conjecture 5.11 of Fu–Tang–Han–Zeng: `G n` is γ-positive, and for even `n ≥ 2` the central
coefficient is positive (equivalently `(-1)^(n/2) G_n(-1) > 0`). -/
def Conjecture : Prop :=
  ∀ n : ℕ, ∃ γ : ℕ → ℕ,
    G n = ∑ j ∈ Finset.range (n / 2 + 1), (γ j : ℤ[X]) * X ^ j * (1 + X) ^ (n - 2 * j) ∧
    (Even n → 2 ≤ n → 0 < γ (n / 2))

end FtzGamma
end

-- ===== from ftz123/FtzGamma/Words.lean =====
section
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
end

-- ===== from ftz123/FtzGamma/Encoding.lean =====
section
/-!
# Encoding 123-avoiding permutations by pairs of words

Colour a position `j` of `π` with A (`true`) when it starts an ascent, i.e. some later value
is larger. For a 123-avoiding permutation this happens exactly when `π j + j + 1 < n`
(`encode`), and the two colour classes are decreasing subsequences (`Chains`). Conversely,
every balanced pair of words is realised by a unique permutation made of two decreasing
chains, and that permutation is canonically encoded by the pair if and only if the Dyck
condition holds.

The excedances and fixed points of `π` are read on the words (`Chains.lt_iff`,
`Chains.eq_iff`), which gives (`map_G_eq`)

`G n = ∑_{x ∈ goodWords n} X ^ excW x`.
-/

namespace FtzGamma

open Finset Polynomial

variable {n : ℕ}

/-- The canonical colouring: position `j` has colour A iff `π j + j + 1 < n`, and a value has
the colour of its position. -/
def encode (π : Equiv.Perm (Fin n)) : Word n :=
  (fun j => decide ((π j : ℕ) + j + 1 < n), fun v => decide ((v : ℕ) + (π.symm v : ℕ) + 1 < n))

/-- `π` is the union of two decreasing subsequences, coloured by `x`. -/
structure Chains (π : Equiv.Perm (Fin n)) (x : Word n) : Prop where
  val_color : ∀ j, x.2 (π j) = x.1 j
  anti : ∀ j l, j < l → x.1 j = x.1 l → π l < π j

/-! ### Interval counts on `Fin n` -/

lemma cnt_add_cnt_not (p : Fin n → Bool) {a b : ℕ} (hb : b ≤ n) :
    cnt p a b + cnt (fun v => !p v) a b = b - a := by
  unfold cnt
  rw [← sum_add_distrib, sum_congr rfl fun j hj => show bit p j + bit (fun v => !p v) j = 1 by
    have : j < n := by simp at hj; omega
    simp only [bit, this, dite_true]; cases p ⟨j, this⟩ <;> rfl]
  simp

lemma card_interval_true (p : Fin n → Bool) (a b : ℕ) :
    (univ.filter fun v : Fin n => a ≤ v.val ∧ v.val < b ∧ p v = true).card = cnt p a b :=
  (cnt_eq_card p a b).symm

lemma card_interval_false (p : Fin n → Bool) {a b : ℕ} (hb : b ≤ n) :
    (univ.filter fun v : Fin n => a ≤ v.val ∧ v.val < b ∧ p v = false).card + cnt p a b
      = b - a := by
  have h1 := cnt_eq_card (fun v => !p v) a b
  have h2 := cnt_add_cnt_not p (a := a) hb
  simp only [Bool.not_eq_true'] at h1
  omega

lemma card_lt_true (p : Fin n → Bool) (j : Fin n) :
    (univ.filter fun l : Fin n => p l = true ∧ l < j).card = cnt p 0 j := by
  rw [← card_interval_true]
  congr 1; ext l; simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def]; have := l.isLt
  exact ⟨fun h => ⟨by omega, by omega, h.1⟩, fun h => ⟨h.2.2, by omega⟩⟩

lemma card_lt_false (p : Fin n → Bool) (j : Fin n) :
    (univ.filter fun l : Fin n => p l = false ∧ l < j).card + cnt p 0 j = j := by
  have := card_interval_false p (a := 0) (b := j) (by omega)
  rw [Nat.sub_zero] at this
  rw [← this]
  congr 2; ext l; simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def]; have := l.isLt
  exact ⟨fun h => ⟨by omega, by omega, h.1⟩, fun h => ⟨h.2.2, by omega⟩⟩

lemma card_gt_true (p : Fin n → Bool) (j : Fin n) :
    (univ.filter fun v : Fin n => p v = true ∧ j < v).card = cnt p (j + 1) n := by
  rw [← card_interval_true]
  congr 1; ext v; simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def]; have := v.isLt
  exact ⟨fun h => ⟨by omega, by omega, h.1⟩, fun h => ⟨h.2.2, by omega⟩⟩

lemma card_gt_false (p : Fin n → Bool) (j : Fin n) :
    (univ.filter fun v : Fin n => p v = false ∧ j < v).card + cnt p (j + 1) n + (j + 1) = n := by
  have := card_interval_false p (a := j + 1) (b := n) le_rfl
  have hj := j.isLt
  rw [show (univ.filter fun v : Fin n => p v = false ∧ j < v)
      = univ.filter fun v : Fin n => (j : ℕ) + 1 ≤ v.val ∧ v.val < n ∧ p v = false by
    ext v; simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def]; have := v.isLt
    exact ⟨fun h => ⟨by omega, by omega, h.1⟩, fun h => ⟨h.2.2, by omega⟩⟩]
  omega

lemma card_lt_false' (p : Fin n → Bool) (j : Fin n) :
    (univ.filter fun l : Fin n => p l = false ∧ l < j).card = j - cnt p 0 j := by
  have := card_lt_false p j; omega

lemma card_gt_false' (p : Fin n → Bool) (j : Fin n) :
    (univ.filter fun v : Fin n => p v = false ∧ j < v).card = n - (j + 1) - cnt p (j + 1) n := by
  have := card_gt_false p j; omega

lemma card_ge_true (p : Fin n → Bool) (θ : Fin n) :
    (univ.filter fun v : Fin n => p v = true ∧ θ ≤ v).card = cnt p θ n := by
  rw [← card_interval_true]
  congr 1; ext v; simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def]; have := v.isLt
  exact ⟨fun h => ⟨by omega, by omega, h.1⟩, fun h => ⟨h.2.2, by omega⟩⟩

lemma card_ge_false (p : Fin n → Bool) (θ : Fin n) :
    (univ.filter fun v : Fin n => p v = false ∧ θ ≤ v).card + cnt p θ n + θ = n := by
  have := card_interval_false p (a := θ) (b := n) le_rfl
  have hθ := θ.isLt
  rw [show (univ.filter fun v : Fin n => p v = false ∧ θ ≤ v)
      = univ.filter fun v : Fin n => (θ : ℕ) ≤ v.val ∧ v.val < n ∧ p v = false by
    ext v; simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def]; have := v.isLt
    exact ⟨fun h => ⟨by omega, by omega, h.1⟩, fun h => ⟨h.2.2, by omega⟩⟩]
  omega

lemma card_ge_false' (p : Fin n → Bool) (θ : Fin n) :
    (univ.filter fun v : Fin n => p v = false ∧ θ ≤ v).card = n - θ - cnt p θ n := by
  have := card_ge_false p θ; omega

lemma cnt_full (p : Fin n → Bool) : cnt p 0 n = (univ.filter fun v => p v = true).card := by
  rw [cnt_eq_card]; congr 1; ext v; simp

/-! ### Ranks in a finite set -/

section rank

variable {q : Fin n → Prop} [DecidablePred q] {v₀ θ : Fin n}

lemma lt_iff_rank (hq : q v₀) :
    θ < v₀ ↔ (univ.filter fun v => q v ∧ v₀ < v).card + 1
      ≤ (univ.filter fun v => q v ∧ θ < v).card := by
  constructor
  · intro h
    have hsub : insert v₀ (univ.filter fun v => q v ∧ v₀ < v)
        ⊆ univ.filter fun v => q v ∧ θ < v := by
      intro v hv
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hv ⊢
      rcases hv with rfl | ⟨h1, h2⟩
      · exact ⟨hq, h⟩
      · exact ⟨h1, h.trans h2⟩
    have := card_le_card hsub
    rwa [card_insert_of_notMem (by simp)] at this
  · intro h
    by_contra hc
    have hsub : (univ.filter fun v => q v ∧ θ < v) ⊆ univ.filter fun v => q v ∧ v₀ < v := by
      intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      exact ⟨hv.1, lt_of_le_of_lt (not_lt.mp hc) hv.2⟩
    have := card_le_card hsub
    omega

lemma lt_iff_rank' (hq : q v₀) :
    v₀ < θ ↔ (univ.filter fun v => q v ∧ θ ≤ v).card
      ≤ (univ.filter fun v => q v ∧ v₀ < v).card := by
  constructor
  · intro h
    exact card_le_card fun v hv => by
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      exact ⟨hv.1, lt_of_lt_of_le h hv.2⟩
  · intro h
    by_contra hc
    have hsub : insert v₀ (univ.filter fun v => q v ∧ v₀ < v)
        ⊆ univ.filter fun v => q v ∧ θ ≤ v := by
      intro v hv
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hv ⊢
      rcases hv with rfl | ⟨h1, h2⟩
      · exact ⟨hq, not_lt.mp hc⟩
      · exact ⟨h1, (not_lt.mp hc).trans h2.le⟩
    have := card_le_card hsub
    rw [card_insert_of_notMem (by simp)] at this
    omega

lemma eq_iff_rank (hq : q v₀) :
    v₀ = θ ↔ q θ ∧ (univ.filter fun v => q v ∧ θ < v).card
      = (univ.filter fun v => q v ∧ v₀ < v).card := by
  constructor
  · rintro rfl; exact ⟨hq, rfl⟩
  · rintro ⟨hθ, h⟩
    rcases lt_trichotomy θ v₀ with h1 | h1 | h1
    · have := (lt_iff_rank hq).mp h1; omega
    · exact h1.symm
    · have := (lt_iff_rank hθ (θ := v₀)).mp h1; omega

end rank

/-! ### Two decreasing chains -/

namespace Chains

variable {π : Equiv.Perm (Fin n)} {x : Word n}

lemma balanced (hc : Chains π x) : Balanced x := by
  unfold Balanced
  rw [cnt_full, cnt_full]
  refine card_nbij' π π.symm (fun j hj => ?_) (fun v hv => ?_) (fun j _ => by simp)
    (fun v _ => by simp)
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hj ⊢
    rw [hc.val_color, hj]
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hv ⊢
    rw [← hc.val_color, Equiv.apply_symm_apply, hv]

/-- The values above `π j` in its colour are the images of the earlier positions of that
colour. -/
lemma rank (hc : Chains π x) (j : Fin n) :
    (univ.filter fun v => x.2 v = x.1 j ∧ π j < v).card
      = (univ.filter fun l => x.1 l = x.1 j ∧ l < j).card := by
  refine card_nbij' π.symm π (fun v hv => ?_) (fun l hl => ?_) (fun v _ => by simp)
    (fun l _ => by simp)
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hv ⊢
    have hcol : x.1 (π.symm v) = x.1 j := by rw [← hc.val_color, Equiv.apply_symm_apply, hv.1]
    refine ⟨hcol, ?_⟩
    rcases lt_trichotomy (π.symm v) j with h | h | h
    · exact h
    · exact absurd (by rw [← h, Equiv.apply_symm_apply]) (ne_of_lt hv.2)
    · have := hc.anti j (π.symm v) h hcol.symm
      rw [Equiv.apply_symm_apply] at this
      exact absurd hv.2 (not_lt.mpr this.le)
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hl ⊢
    exact ⟨by rw [hc.val_color, hl.1], hc.anti l j hl.2 hl.1⟩

/-- A union of two decreasing chains avoids 123. -/
lemma not_contains123 (hc : Chains π x) : ¬Contains123 π := by
  rintro ⟨i, j, k, hij, hjk, h1, h2⟩
  have a1 := hc.anti i j hij
  have a2 := hc.anti j k hjk
  have a3 := hc.anti i k (hij.trans hjk)
  cases hi : x.1 i <;> cases hj : x.1 j <;> cases hk : x.1 k <;> simp_all <;>
    first
    | exact absurd h1 (not_lt.mpr a1.le)
    | exact absurd h2 (not_lt.mpr a2.le)
    | exact absurd (h1.trans h2) (not_lt.mpr a3.le)

/-- A permutation made of two decreasing chains is determined by its colouring. -/
lemma unique {σ : Equiv.Perm (Fin n)} (hπ : Chains π x) (hσ : Chains σ x) : π = σ := by
  ext1 j
  have hq : x.2 (π j) = x.1 j := hπ.val_color j
  refine (eq_iff_rank (q := fun v => x.2 v = x.1 j) hq).mpr ⟨hσ.val_color j, ?_⟩
  rw [hπ.rank, hσ.rank]

lemma toNat_eq (b : Bool) : (b.toNat = 1 ↔ b = true) ∧ (b.toNat = 0 ↔ b = false) := by
  cases b <;> simp

/-- Excedances of `π` read on the words. -/
lemma lt_iff (hc : Chains π x) (j : Fin n) : j < π j ↔ ePos x j = 1 := by
  have hb := hc.balanced
  rw [lt_iff_rank (q := fun v => x.2 v = x.1 j) (hc.val_color j), hc.rank]
  have p1 := cnt_succ x.1 (Nat.zero_le (j : ℕ))
  have w1 := cnt_add x.2 (Nat.zero_le ((j : ℕ) + 1)) (show (j : ℕ) + 1 ≤ n by omega)
  unfold Balanced at hb
  unfold ePos Psi Phi kA
  rw [bit_fin] at p1 ⊢
  have l1 := cnt_le x.1 0 j
  have l2 := cnt_le x.2 (j + 1) n
  cases hx : x.1 j
  · have e1 := card_lt_false x.1 j
    have e2 := card_gt_false x.2 j
    generalize (univ.filter fun l : Fin n => x.1 l = false ∧ l < j).card = A at e1 ⊢
    generalize (univ.filter fun v : Fin n => x.2 v = false ∧ j < v).card = B at e2 ⊢
    simp only [hx, Bool.toNat_false] at p1 ⊢
    rw [if_neg (show ¬(0 : ℕ) = 1 by decide)]
    have hk : (cnt x.1 0 n : ℤ) = cnt x.2 0 (j + 1) + cnt x.2 (j + 1) n := by omega
    have t1 : (A : ℤ) + cnt x.1 0 j = j := by exact_mod_cast e1
    have t2 : (B : ℤ) + cnt x.2 (j + 1) n + (j + 1) = n := by exact_mod_cast e2
    have t4 : (cnt x.1 0 (j + 1) : ℤ) = cnt x.1 0 j := by exact_mod_cast p1
    push_cast
    split_ifs <;> constructor <;> intro <;> first | rfl | contradiction | (exfalso; linarith) | (zify; linarith)
  · rw [card_lt_true, card_gt_true]
    simp only [hx, Bool.toNat_true] at p1 ⊢
    rw [if_pos trivial]
    have hk : (cnt x.1 0 n : ℤ) = cnt x.2 0 (j + 1) + cnt x.2 (j + 1) n := by omega
    have t4 : (cnt x.1 0 (j + 1) : ℤ) = cnt x.1 0 j + 1 := by exact_mod_cast p1
    split_ifs <;> constructor <;> intro <;> first | rfl | contradiction | (exfalso; linarith) | (zify; linarith)

/-- Fixed points of `π` read on the words. -/
lemma eq_iff (hc : Chains π x) (j : Fin n) :
    π j = j ↔ (bit x.1 j = 1 ∧ bit x.2 j = 1 ∧ Phi x j = -1) ∨
      (bit x.1 j = 0 ∧ bit x.2 j = 0 ∧ Psi x j = 1) := by
  have hb := hc.balanced
  rw [eq_iff_rank (q := fun v => x.2 v = x.1 j) (hc.val_color j), hc.rank]
  have w2 := cnt_succ x.2 (Nat.zero_le (j : ℕ))
  have w1 := cnt_add x.2 (Nat.zero_le ((j : ℕ) + 1)) (show (j : ℕ) + 1 ≤ n by omega)
  unfold Balanced at hb
  unfold Psi Phi kA
  rw [bit_fin, bit_fin]
  rw [bit_fin] at w2
  cases hx : x.1 j <;> cases hy : x.2 j <;> simp only [hy, Bool.toNat_true, Bool.toNat_false] at w2
  · have l1 := cnt_le x.1 0 j
    have l2 := cnt_le x.2 (j + 1) n
    have e1 := card_lt_false x.1 j
    have e2 := card_gt_false x.2 j
    generalize (univ.filter fun l : Fin n => x.1 l = false ∧ l < j).card = A at e1 ⊢
    generalize (univ.filter fun v : Fin n => x.2 v = false ∧ j < v).card = B at e2 ⊢
    simp only [Bool.toNat_false, true_and]
    constructor <;> intro h <;> omega
  · simp
  · simp
  · rw [card_lt_true, card_gt_true]
    simp only [Bool.toNat_true, true_and]
    constructor <;> intro h <;> omega

/-- Under the Dyck condition the chains are coloured canonically. -/
lemma encode_eq (hc : Chains π x) (hd : Dyck x) : encode π = x := by
  have h1 : ∀ j, (encode π).1 j = x.1 j := by
    intro j
    have hdj := hd j j.isLt
    unfold DyckAt at hdj
    have hθ : n - 1 - (j : ℕ) < n := by omega
    have key := lt_iff_rank' (q := fun v => x.2 v = x.1 j) (θ := ⟨n - 1 - j, hθ⟩)
      (hc.val_color j)
    rw [hc.rank] at key
    rw [show n - (j + 1) = n - 1 - j by omega] at hdj
    have hiff : (π j : ℕ) + j + 1 < n ↔ π j < ⟨n - 1 - j, hθ⟩ := by
      rw [Fin.lt_def]; have := (π j).isLt; simp only; omega
    simp only [encode]
    have l1 := cnt_le x.1 0 j
    have l2 := cnt_le x.2 (n - 1 - j) n
    cases hx : x.1 j
    · simp only [hx] at key
      have e1 := card_lt_false x.1 j
      have e2 := card_ge_false x.2 ⟨n - 1 - j, hθ⟩
      generalize (univ.filter fun l : Fin n => x.1 l = false ∧ l < j).card = A at e1 key
      generalize (univ.filter fun v : Fin n => x.2 v = false ∧ (⟨n - 1 - j, hθ⟩ : Fin n) ≤ v).card
        = B at e2 key
      simp only [decide_eq_false_iff_not, hiff, key]
      try simp only [Fin.val_mk] at *
      omega
    · simp only [hx] at key
      rw [card_lt_true, card_ge_true] at key
      simp only [decide_eq_true_eq, hiff, key]
      try simp only [Fin.val_mk] at *
      omega
  refine Prod.ext (funext h1) (funext fun v => ?_)
  have := h1 (π.symm v)
  simp only [encode, Equiv.apply_symm_apply] at this ⊢
  rw [this, ← hc.val_color, Equiv.apply_symm_apply]

end Chains

/-! ### Every balanced pair is realised -/

/-- The decreasing bijection between two finite sets of the same size. -/
noncomputable def revIso (S T : Finset (Fin n)) (h : S.card = T.card) : S ≃ T :=
  (S.orderIsoOfFin rfl).symm.toEquiv.trans (Fin.revPerm.trans (T.orderIsoOfFin h.symm).toEquiv)

lemma revIso_lt {S T : Finset (Fin n)} (h : S.card = T.card) {a b : S} (hab : a < b) :
    (revIso S T h b : Fin n) < revIso S T h a := by
  change ((T.orderIsoOfFin h.symm) (Fin.rev ((S.orderIsoOfFin rfl).symm b)) : Fin n)
    < (T.orderIsoOfFin h.symm) (Fin.rev ((S.orderIsoOfFin rfl).symm a))
  rw [Subtype.coe_lt_coe, OrderIso.lt_iff_lt, Fin.rev_lt_rev, OrderIso.lt_iff_lt]
  exact hab

/-- A permutation realising a balanced pair of words as two decreasing chains. -/
lemma exists_chains {x : Word n} (hb : Balanced x) : ∃ π, Chains π x := by
  classical
  set P := univ.filter fun j => x.1 j = true
  set V := univ.filter fun v => x.2 v = true
  set P' := Pᶜ
  set V' := Vᶜ
  have hPV : P.card = V.card := by unfold Balanced at hb; rwa [cnt_full, cnt_full] at hb
  have hPV' : P'.card = V'.card := by rw [card_compl, card_compl, hPV]
  let e : {j // x.1 j = true} ≃ {v // x.2 v = true} :=
    (Equiv.subtypeEquivRight fun j => by simp [P]).trans
      ((revIso P V hPV).trans (Equiv.subtypeEquivRight fun v => by simp [V]))
  let f : {j // ¬x.1 j = true} ≃ {v // ¬x.2 v = true} :=
    (Equiv.subtypeEquivRight fun j => by simp [P', P]).trans
      ((revIso P' V' hPV').trans (Equiv.subtypeEquivRight fun v => by simp [V', V]))
  have happ : ∀ j, Equiv.subtypeCongr e f j
      = if h : x.1 j = true then (e ⟨j, h⟩ : Fin n) else (f ⟨j, h⟩ : Fin n) := by
    intro j
    by_cases h : x.1 j = true <;> simp [Equiv.subtypeCongr, Equiv.sumCompl, h]
  refine ⟨Equiv.subtypeCongr e f, ⟨fun j => ?_, fun j l hjl hcol => ?_⟩⟩
  · rw [happ]
    by_cases h : x.1 j = true
    · rw [dif_pos h, h]; exact (e ⟨j, h⟩).2
    · rw [dif_neg h]
      have := (f ⟨j, h⟩).2
      simp only [Bool.not_eq_true] at this h
      rw [this, h]
  · rw [happ, happ]
    by_cases h : x.1 j = true
    · have h' : x.1 l = true := hcol ▸ h
      rw [dif_pos h, dif_pos h']
      exact revIso_lt hPV (a := ⟨j, by simp [P, h]⟩) (b := ⟨l, by simp [P, h']⟩) hjl
    · have h' : ¬x.1 l = true := hcol ▸ h
      rw [dif_neg h, dif_neg h']
      exact revIso_lt hPV' (a := ⟨j, by simp [P', P, h]⟩) (b := ⟨l, by simp [P', P, h']⟩) hjl

/-! ### The canonical colouring of a 123-avoiding permutation -/

/-- A right-to-left maximum at `j` forces `π j + j + 1 ≥ n`. -/
lemma le_of_rlMax (π : Equiv.Perm (Fin n)) {j : Fin n} (h : ∀ m, j < m → π m < π j) :
    n ≤ (π j : ℕ) + j + 1 := by
  have := card_le_card_of_injOn π (s := Ioi j) (t := Iio (π j))
    (fun m hm => by simp only [coe_Ioi, Set.mem_Ioi, coe_Iio, Set.mem_Iio] at hm ⊢; exact h m hm)
    (π.injective.injOn)
  rw [Fin.card_Ioi, Fin.card_Iio] at this
  omega

/-- In a 123-avoiding permutation, the start of an ascent satisfies `π j + j + 1 < n`. -/
lemma lt_of_ascent {π : Equiv.Perm (Fin n)} (hπ : ¬Contains123 π) {j l : Fin n} (hjl : j < l)
    (h : π j < π l) : (π j : ℕ) + j + 1 < n := by
  by_contra hc
  have hbig : ∀ i, i < j → π j < π i := by
    intro i hi
    rcases lt_trichotomy (π i) (π j) with h' | h' | h'
    · exact absurd ⟨i, j, l, hi, hjl, h', h⟩ hπ
    · exact absurd (π.injective h') (ne_of_lt hi)
    · exact h'
  have := card_le_card_of_injOn π (s := insert l (Iio j)) (t := Ioi (π j))
    (fun m hm => by
      simp only [coe_insert, coe_Iio, Set.mem_insert_iff, Set.mem_Iio, coe_Ioi,
        Set.mem_Ioi] at hm ⊢
      rcases hm with rfl | hm
      · exact h
      · exact hbig m hm)
    (π.injective.injOn)
  rw [card_insert_of_notMem (by simp [not_lt.mpr hjl.le]), Fin.card_Iio, Fin.card_Ioi] at this
  omega

lemma chains_encode {π : Equiv.Perm (Fin n)} (hπ : ¬Contains123 π) : Chains π (encode π) := by
  refine ⟨fun j => by simp [encode], fun j l hjl hcol => ?_⟩
  simp only [encode, decide_eq_decide] at hcol
  rcases lt_trichotomy (π l) (π j) with h | h | h
  · exact h
  · exact absurd (π.injective h) (ne_of_gt hjl)
  · by_cases hA : (π l : ℕ) + l + 1 < n
    · -- `l` starts an ascent, which completes `π j < π l` into a 123
      have : ¬∀ m, l < m → π m < π l := fun hm => by have := le_of_rlMax π hm; omega
      simp only [not_forall, not_lt] at this
      obtain ⟨m, hlm, hm⟩ := this
      exact absurd ⟨j, l, m, hjl, hlm, h, lt_of_le_of_ne hm (fun e => absurd (π.injective e)
        (ne_of_lt hlm))⟩ hπ
    · exact absurd (hcol.mp (lt_of_ascent hπ hjl h)) hA

/-- The encoding of any permutation satisfies the Dyck condition. -/
lemma dyck_encode (π : Equiv.Perm (Fin n)) : Dyck (encode π) := by
  intro i hi
  unfold DyckAt
  rw [cnt_eq_card, cnt_eq_card]
  refine card_le_card_of_injOn π.symm (fun v hv => ?_) (π.symm.injective.injOn)
  simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, encode, decide_eq_true_eq,
    Equiv.apply_symm_apply] at hv ⊢
  omega

/-! ### The excedance polynomial on words -/

/-- The excedance polynomial of the 123-avoiding derangements, read on the words. -/
theorem map_G_eq (n : ℕ) :
    (G n).map (Int.castRingHom ℚ) = ∑ x ∈ goodWords n, (X : ℚ[X]) ^ excW x := by
  classical
  let decode : Word n → Equiv.Perm (Fin n) := fun x =>
    if hb : Balanced x then Classical.choose (exists_chains hb) else 1
  have hdecode : ∀ x, Balanced x → Chains (decode x) x := fun x hb => by
    simp only [decode, dif_pos hb]; exact Classical.choose_spec (exists_chains hb)
  have hexc : ∀ (π : Equiv.Perm (Fin n)) (x : Word n), Chains π x → exc π = excW x := by
    intro π x hc
    rw [exc, card_filter, excW, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    have h01 : ePos x j ≤ 1 := by unfold ePos; split_ifs <;> simp
    by_cases h : j < π j
    · rw [if_pos h, (hc.lt_iff j).mp h]
    · rw [if_neg h]; have := (hc.lt_iff j).not.mp h; omega
  have hder : ∀ (π : Equiv.Perm (Fin n)) (x : Word n), Chains π x → ((∀ i, π i ≠ i) ↔ NoFix x) := by
    intro π x hc
    constructor
    · intro h j hj
      have := (hc.eq_iff ⟨j, hj⟩).not.mp (h ⟨j, hj⟩)
      exact not_or.mp this
    · intro h i hi
      rcases (hc.eq_iff i).mp hi with h' | h'
      · exact (h i i.isLt).1 h'
      · exact (h i i.isLt).2 h'
  simp only [G, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X]
  refine sum_nbij' encode decode (fun π hπ => ?_) (fun x hx => ?_) (fun π hπ => ?_)
    (fun x hx => ?_) (fun π hπ => ?_)
  · simp only [mem_coe, mem_filter, mem_univ, true_and, goodWords] at hπ ⊢
    have hc := chains_encode hπ.2
    exact ⟨hc.balanced, dyck_encode π, (hder π _ hc).mp hπ.1⟩
  · simp only [mem_coe, mem_filter, mem_univ, true_and, goodWords] at hx ⊢
    have hc := hdecode x hx.1
    exact ⟨(hder _ x hc).mpr hx.2.2, hc.not_contains123⟩
  · simp only [mem_coe, mem_filter, mem_univ, true_and] at hπ
    have hc := chains_encode hπ.2
    exact (hdecode _ hc.balanced).unique hc
  · simp only [mem_coe, mem_filter, mem_univ, true_and, goodWords] at hx
    exact (hdecode x hx.1).encode_eq hx.2.1
  · simp only [mem_filter, mem_univ, true_and] at hπ
    rw [hexc π _ (chains_encode hπ.2)]

end FtzGamma
end

-- ===== from ftz123/FtzGamma/Ballot.lean =====
section
/-!
# Ballot paths

A *ballot path* of length `r` is a word `h : Fin r → Bool × Bool`. Its `l`-th letter
`(down, up)` is read as "first go down by `down`, then go up by `up`". The path is
`Nonneg` when the height never becomes negative, including after the down half-steps.
After the substitution `height ↦ 2·height + parity` these are the usual ±1 ballot paths of
length `2r`, hence they are counted by the ballot numbers

`bal r h = (2h+1) (2r)! / ((r-h)! (r+h+1)!)`.

We prove this count by the obvious recursion on the last letter (`card_ballotSet`) and the
closed formula by induction (`bal_eq_balQ`).
-/

namespace FtzGamma

open Finset

/-- A letter of a ballot path: `(down, up)`. -/
abbrev Step := Bool × Bool

/-- Letter `l` of a path, with the neutral letter `(false, false)` outside the path. -/
def stepAt {r : ℕ} (h : Fin r → Step) (l : ℕ) : Step :=
  if hl : l < r then h ⟨l, hl⟩ else (false, false)

/-- Height of a path after its first `i` letters. -/
def height {r : ℕ} (h : Fin r → Step) (i : ℕ) : ℤ :=
  ∑ l ∈ range i, (((stepAt h l).2.toNat : ℤ) - (stepAt h l).1.toNat)

/-- The path never goes below `0`: at each letter the down half-step is allowed. -/
def Nonneg {r : ℕ} (h : Fin r → Step) : Prop :=
  ∀ i < r, ((stepAt h i).1.toNat : ℤ) ≤ height h i

open Classical in
/-- Nonnegative paths of length `r` ending at height `H`. -/
noncomputable def ballotSet (r H : ℕ) : Finset (Fin r → Step) :=
  univ.filter fun h => Nonneg h ∧ height h r = H

lemma height_succ {r : ℕ} (h : Fin r → Step) (i : ℕ) :
    height h (i + 1) = height h i + (stepAt h i).2.toNat - (stepAt h i).1.toNat := by
  rw [height, sum_range_succ, ← height]; ring

lemma Nonneg.height_nonneg {r : ℕ} {h : Fin r → Step} (hh : Nonneg h) : 0 ≤ height h r := by
  cases r with
  | zero => simp [height]
  | succ r =>
    rw [height_succ]
    have := hh r (Nat.lt_succ_self r)
    have : (0 : ℤ) ≤ (stepAt h r).2.toNat := by positivity
    linarith

section snoc

variable {r : ℕ} (h : Fin r → Step) (x : Step)

lemma stepAt_snoc_of_lt {l : ℕ} (hl : l < r) :
    stepAt (Fin.snoc h x : Fin (r + 1) → Step) l = stepAt h l := by
  have : (⟨l, by omega⟩ : Fin (r + 1)) = Fin.castSucc ⟨l, hl⟩ := rfl
  simp only [stepAt, hl, Nat.lt_succ_of_lt hl, dite_true, this, Fin.snoc_castSucc]

lemma stepAt_snoc_self : stepAt (Fin.snoc h x : Fin (r + 1) → Step) r = x := by
  have : (⟨r, by omega⟩ : Fin (r + 1)) = Fin.last r := rfl
  simp only [stepAt, Nat.lt_succ_self, dite_true, this, Fin.snoc_last]

lemma height_snoc_of_le {i : ℕ} (hi : i ≤ r) :
    height (Fin.snoc h x : Fin (r + 1) → Step) i = height h i :=
  sum_congr rfl fun l hl => by rw [stepAt_snoc_of_lt h x (by simp at hl; omega)]

lemma height_snoc_succ :
    height (Fin.snoc h x : Fin (r + 1) → Step) (r + 1) = height h r + x.2.toNat - x.1.toNat := by
  rw [height_succ, height_snoc_of_le h x le_rfl, stepAt_snoc_self]

lemma nonneg_snoc :
    Nonneg (Fin.snoc h x : Fin (r + 1) → Step) ↔ Nonneg h ∧ (x.1.toNat : ℤ) ≤ height h r := by
  constructor
  · intro hh
    refine ⟨fun i hi => ?_, ?_⟩
    · have := hh i (by omega)
      rwa [stepAt_snoc_of_lt h x hi, height_snoc_of_le h x hi.le] at this
    · have := hh r (by omega)
      rwa [stepAt_snoc_self, height_snoc_of_le h x le_rfl] at this
  · rintro ⟨hh, hx⟩ i hi
    rcases Nat.lt_or_ge i r with hir | hir
    · rw [stepAt_snoc_of_lt h x hir, height_snoc_of_le h x hir.le]; exact hh i hir
    · obtain rfl : i = r := by omega
      rw [stepAt_snoc_self, height_snoc_of_le h x le_rfl]; exact hx

end snoc

/-- The ballot numbers, by their recursion on the last letter. -/
def bal : ℕ → ℕ → ℕ
  | 0, h => if h = 0 then 1 else 0
  | r + 1, 0 => bal r 0 + bal r 1
  | r + 1, h + 1 => bal r h + 2 * bal r (h + 1) + bal r (h + 2)

open Classical in
lemma card_filter_step (r H d u : ℕ) :
    (univ.filter fun h : Fin r → Step =>
        Nonneg h ∧ (d : ℤ) ≤ height h r ∧ height h r + u - d = H).card
      = if u ≤ H then (ballotSet r (H + d - u)).card else 0 := by
  split_ifs with hu
  · congr 1
    refine filter_congr fun h _ => ?_
    have : ((H + d - u : ℕ) : ℤ) = H + d - u := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h3⟩
      refine ⟨h1, ?_, by linarith⟩
      have : (u : ℤ) ≤ H := by exact_mod_cast hu
      linarith
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro h - ⟨-, h2, h3⟩
    have : (H : ℤ) < u := by exact_mod_cast (Nat.lt_of_not_le hu)
    linarith

open Classical in
lemma card_ballotSet_succ (r H : ℕ) :
    (ballotSet (r + 1) H).card
      = (ballotSet r H).card + (if 1 ≤ H then (ballotSet r (H - 1)).card else 0)
        + (ballotSet r (H + 1)).card + (if 1 ≤ H then (ballotSet r H).card else 0) := by
  have key : (ballotSet (r + 1) H).card = ∑ x : Step,
      (univ.filter fun h : Fin r → Step =>
        Nonneg h ∧ ((x.1.toNat : ℕ) : ℤ) ≤ height h r
          ∧ height h r + (x.2.toNat : ℕ) - (x.1.toNat : ℕ) = H).card := by
    rw [ballotSet, card_filter]
    rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ => Step) _ _ (fun _ => rfl),
      Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [card_filter]
    refine sum_congr rfl fun h _ => ?_
    change (if Nonneg (Fin.snoc h x : Fin (r + 1) → Step)
      ∧ height (Fin.snoc h x : Fin (r + 1) → Step) (r + 1) = H then 1 else 0) = _
    rw [nonneg_snoc, height_snoc_succ]
    simp only [and_assoc]
  rw [key]
  simp only [card_filter_step]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero, Nat.sub_zero,
    Nat.zero_le, ite_true]
  rw [show H + 1 - 1 = H by omega]
  ring

/-- The number of nonnegative paths of length `r` ending at height `H` is `bal r H`. -/
theorem card_ballotSet (r H : ℕ) : (ballotSet r H).card = bal r H := by
  induction r generalizing H with
  | zero =>
    classical
    have hmem : ∀ h : Fin 0 → Step, h ∈ ballotSet 0 H ↔ H = 0 := by
      intro h
      rw [ballotSet, mem_filter]
      simp only [mem_univ, true_and, height, range_zero, sum_empty]
      constructor
      · rintro ⟨-, h0⟩; exact_mod_cast h0.symm
      · intro h0; exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), by simp [h0]⟩
    by_cases hH : H = 0
    · rw [show ballotSet 0 H = univ from eq_univ_of_forall fun h => (hmem h).mpr hH]
      simp [bal, hH]
    · rw [show ballotSet 0 H = ∅ from eq_empty_of_forall_notMem fun h hh => hH ((hmem h).mp hh)]
      simp [bal, hH]
  | succ r ih =>
    rw [card_ballotSet_succ]
    simp only [ih]
    cases H with
    | zero => simp [bal]
    | succ H => simp [bal]; ring

lemma bal_eq_zero {r h : ℕ} (hrh : r < h) : bal r h = 0 := by
  induction r generalizing h with
  | zero => simp only [bal]; split_ifs <;> omega
  | succ r ih =>
    obtain ⟨h, rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    simp only [bal, ih (by omega : r < h), ih (by omega : r < h + 1), ih (by omega : r < h + 2)]

open Nat

/-- The closed form of the ballot numbers. -/
noncomputable def balQ (r h : ℕ) : ℚ :=
  (2 * (h : ℚ) + 1) * ((2 * r)! : ℚ) / (((r - h)! : ℚ) * ((r + h + 1)! : ℚ))

lemma balQ_eq {r h x y z : ℕ} (hx : r - h = x) (hy : r + h + 1 = y) (hz : 2 * r = z) :
    balQ r h = (2 * (h : ℚ) + 1) * (z ! : ℚ) / ((x ! : ℚ) * (y ! : ℚ)) := by
  rw [balQ, hx, hy, hz]

/-- `bal r h = (2h+1)(2r)!/((r-h)!(r+h+1)!)` for `h ≤ r`. -/
theorem bal_eq_balQ {r h : ℕ} (hhr : h ≤ r) : (bal r h : ℚ) = balQ r h := by
  induction r generalizing h with
  | zero =>
    obtain rfl : h = 0 := by omega
    simp [bal, balQ]
  | succ r ih =>
    cases h with
    | zero =>
      simp only [bal, Nat.cast_add]
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · rw [ih le_rfl]; simp [bal, balQ, Nat.factorial]
      · obtain ⟨a, rfl⟩ : ∃ a, r = a + 1 := ⟨r - 1, by omega⟩
        rw [ih (by omega), ih (by omega),
          balQ_eq (x := a + 1) (y := a + 2) (z := 2 * a + 2) (by omega) (by omega) (by omega),
          balQ_eq (x := a) (y := a + 3) (z := 2 * a + 2) (by omega) (by omega) (by omega),
          balQ_eq (x := a + 2) (y := a + 3) (z := 2 * a + 4) (by omega) (by omega) (by omega)]
        simp only [Nat.factorial_succ]
        push_cast
        field_simp
        ring
    | succ h =>
      simp only [bal, Nat.cast_add, Nat.cast_mul]
      rcases Nat.lt_or_ge (h + 1) r with h1 | h1
      · obtain ⟨a, rfl⟩ : ∃ a, r = h + 2 + a := ⟨r - h - 2, by omega⟩
        rw [ih (by omega), ih (by omega), ih (by omega),
          balQ_eq (x := a + 2) (y := 2 * h + a + 3) (z := 2 * h + 2 * a + 4)
            (by omega) (by omega) (by omega),
          balQ_eq (x := a + 1) (y := 2 * h + a + 4) (z := 2 * h + 2 * a + 4)
            (by omega) (by omega) (by omega),
          balQ_eq (x := a) (y := 2 * h + a + 5) (z := 2 * h + 2 * a + 4)
            (by omega) (by omega) (by omega),
          balQ_eq (x := a + 2) (y := 2 * h + a + 5) (z := 2 * h + 2 * a + 6)
            (by omega) (by omega) (by omega)]
        simp only [Nat.factorial_succ]
        push_cast
        field_simp
        ring
      · rcases Nat.eq_or_lt_of_le h1 with h2 | h2
        · -- `r = h + 1`
          subst h2
          rw [ih (by omega), ih (by omega), bal_eq_zero (by omega),
            balQ_eq (x := 1) (y := 2 * h + 2) (z := 2 * h + 2) (by omega) (by omega) (by omega),
            balQ_eq (x := 0) (y := 2 * h + 3) (z := 2 * h + 2) (by omega) (by omega) (by omega),
            balQ_eq (x := 1) (y := 2 * h + 4) (z := 2 * h + 4) (by omega) (by omega) (by omega)]
          simp only [Nat.factorial_succ, Nat.factorial_zero]
          push_cast
          field_simp
          ring
        · -- `r = h`
          obtain rfl : r = h := by omega
          rw [ih le_rfl, bal_eq_zero (by omega), bal_eq_zero (by omega),
            balQ_eq (x := 0) (y := 2 * r + 1) (z := 2 * r) (by omega) (by omega) (by omega),
            balQ_eq (x := 0) (y := 2 * r + 3) (z := 2 * r + 2) (by omega) (by omega) (by omega)]
          simp only [Nat.factorial_succ, Nat.factorial_zero]
          push_cast
          field_simp
          ring

end FtzGamma
end

-- ===== from ftz123/FtzGamma/Groups.lean =====
section
/-!
# Groups of encodings and their invariants

For a good pair of words `x` (the encoding of a 123-avoiding derangement) we define

* the cut-off `rr x`, the largest `i ≤ n/2` with `Φ(i) ≤ 0` and `Ψ(n-i) ≤ 0`;
* the central word `central x r`, the letter counts `sv x j` for `r ≤ j < n - r`;
* the key `key x = (r, central word, H_r + J_r)`.

We prove the invariants of a group (all `x` with the same key): `K = H_r + J_r` is at least
the number `M` of mixed central letters (`K_cases`, `card_mixed_le`), `Φ` and `Ψ` are determined by
the key on `[r, n - r]` (`Phi_agree`), the active indices lie in the central window
(`mem_act_iff`) and all of them use the same colour (`act_uniform`). We also relate the left and
right parts of the words to ballot paths (`height_lam`, `nonneg_lam_iff`, …).
-/

namespace FtzGamma

open Finset

variable {n : ℕ}

/-! ### General identities -/

section general

variable (x : Word n)

lemma Phi_eq_add_sum {i i' : ℕ} (h : i ≤ i') :
    Phi x i' = Phi x i + ∑ j ∈ Ico i i', (sv x j : ℤ) := by
  induction i', h using Nat.le_induction with
  | base => simp
  | succ i' hi ih => rw [Phi_succ, ih, sum_Ico_succ_top hi]; ring

lemma Psi_eq_sub_sum {i i' : ℕ} (h : i ≤ i') :
    Psi x i' = Psi x i - ∑ j ∈ Ico i i', (2 - (sv x j : ℤ)) := by
  induction i', h using Nat.le_induction with
  | base => simp
  | succ i' hi ih => rw [Psi_succ, ih, sum_Ico_succ_top hi]; ring

lemma bit_eq_zero_or_one (p : Fin n → Bool) (j : ℕ) : bit p j = 0 ∨ bit p j = 1 := by
  have := bit_le_one p j; omega

lemma sv_eq_two_iff (j : ℕ) : sv x j = 2 ↔ bit x.1 j = 1 ∧ bit x.2 j = 1 := by
  have := bit_le_one x.1 j; have := bit_le_one x.2 j; unfold sv; omega

lemma sv_eq_zero_iff (j : ℕ) : sv x j = 0 ↔ bit x.1 j = 0 ∧ bit x.2 j = 0 := by
  unfold sv; omega

lemma cnt_last {a b : ℕ} (h : a < b) : cnt x.2 a b = bit x.2 a + cnt x.2 (a + 1) b :=
  sum_eq_sum_Ico_succ_bot h _

lemma Hh_zero : Hh x 0 = 0 := by simp [Hh]

lemma Jh_zero : Jh x 0 = 0 := by simp [Jh]

lemma Hh_succ {i : ℕ} (hi : i < n) : Hh x (i + 1) = Hh x i + bit x.1 i - bit x.2 (n - 1 - i) := by
  have h1 := cnt_succ x.1 (Nat.zero_le i)
  have h2 := cnt_last x (show n - (i + 1) < n by omega)
  rw [show n - (i + 1) + 1 = n - i by omega, show n - (i + 1) = n - 1 - i by omega] at h2
  unfold Hh
  rw [h1, show n - (i + 1) = n - 1 - i by omega, h2]
  push_cast; ring

lemma Jh_succ {i : ℕ} (hi : i < n) : Jh x (i + 1) = Jh x i + bit x.2 i - bit x.1 (n - 1 - i) := by
  have h1 := cnt_succ x.2 (Nat.zero_le i)
  have h2 := cnt_last (x.2, x.1) (show n - (i + 1) < n by omega)
  rw [show n - (i + 1) + 1 = n - i by omega, show n - (i + 1) = n - 1 - i by omega] at h2
  simp only at h2
  unfold Jh
  rw [h1, show n - (i + 1) = n - 1 - i by omega, h2]
  push_cast; ring

lemma dyckAt_iff_Hh {i : ℕ} (hi : i < n) : DyckAt x i ↔ (bit x.2 (n - 1 - i) : ℤ) ≤ Hh x i := by
  have h2 := cnt_last x (show n - (i + 1) < n by omega)
  rw [show n - (i + 1) + 1 = n - i by omega, show n - (i + 1) = n - 1 - i by omega] at h2
  unfold DyckAt Hh
  rw [show n - (i + 1) = n - 1 - i by omega, h2]
  omega

lemma dyckAt'_iff_Jh {i : ℕ} (hi : i < n) : DyckAt' x i ↔ (bit x.1 (n - 1 - i) : ℤ) ≤ Jh x i := by
  have h2 := cnt_last (x.2, x.1) (show n - (i + 1) < n by omega)
  rw [show n - (i + 1) + 1 = n - i by omega, show n - (i + 1) = n - 1 - i by omega] at h2
  simp only at h2
  unfold DyckAt' Jh
  rw [show n - (i + 1) = n - 1 - i by omega, h2]
  omega

lemma dyckAt'_of_dyck (hb : Balanced x) (hd : Dyck x) {i : ℕ} (hi : i < n) : DyckAt' x i := by
  have := (dyckAt_iff_dyckAt' x hb (show n - 1 - i < n by omega)).mp (hd _ (by omega))
  rwa [show n - 1 - (n - 1 - i) = i by omega] at this

lemma Hh_nonneg (hd : Dyck x) {i : ℕ} (hi : i < n) : 0 ≤ Hh x i := by
  have := (dyckAt_iff_Hh x hi).mp (hd i hi)
  have : (0 : ℤ) ≤ bit x.2 (n - 1 - i) := by positivity
  linarith

lemma Jh_nonneg (hb : Balanced x) (hd : Dyck x) {i : ℕ} (hi : i < n) : 0 ≤ Jh x i := by
  have := (dyckAt'_iff_Jh x hi).mp (dyckAt'_of_dyck x hb hd hi)
  have : (0 : ℤ) ≤ bit x.1 (n - 1 - i) := by positivity
  linarith

/-- Splitting the letter counts at `r` and `n - r`. -/
lemma cnt_diff_eq {r : ℕ} (hr : 2 * r ≤ n) :
    (cnt x.1 0 n : ℤ) - cnt x.2 0 n
      = Hh x r - Jh x r + ∑ j ∈ Ico r (n - r), ((bit x.1 j : ℤ) - bit x.2 j) := by
  rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum]
  change _ = _ + ((cnt x.1 r (n - r) : ℤ) - cnt x.2 r (n - r))
  have a1 := cnt_add x.1 (Nat.zero_le r) (show r ≤ n - r by omega)
  have a2 := cnt_add x.1 (Nat.zero_le (n - r)) (Nat.sub_le n r)
  have b1 := cnt_add x.2 (Nat.zero_le r) (show r ≤ n - r by omega)
  have b2 := cnt_add x.2 (Nat.zero_le (n - r)) (Nat.sub_le n r)
  unfold Hh Jh
  omega

lemma sum_bit_sub_eq (I : Finset ℕ) :
    ∑ j ∈ I, ((bit x.1 j : ℤ) - bit x.2 j)
      = 2 * ((I.filter fun j => sv x j = 1 ∧ bit x.1 j = 1).card : ℤ)
        - (I.filter fun j => sv x j = 1).card := by
  rw [card_filter, card_filter]
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have := bit_le_one x.1 j
  have := bit_le_one x.2 j
  unfold sv
  split_ifs <;> omega

lemma card_mixed_le (I : Finset ℕ) :
    ((I.filter fun j => sv x j = 1).card : ℤ) ≤ ∑ j ∈ I, (sv x j : ℤ) ∧
    ((I.filter fun j => sv x j = 1).card : ℤ) ≤ ∑ j ∈ I, (2 - (sv x j : ℤ)) := by
  rw [card_filter]
  push_cast
  constructor <;> refine sum_le_sum fun j _ => ?_ <;> have := sv_le_two x j <;> split_ifs <;> omega

end general

/-! ### The cut-off -/

/-- The cut-off: the largest `i ≤ n/2` with `Φ(i) ≤ 0` and `Ψ(n-i) ≤ 0`. -/
def rr (x : Word n) : ℕ := Nat.findGreatest (fun i => Phi x i ≤ 0 ∧ Psi x (n - i) ≤ 0) (n / 2)

lemma rr_le (x : Word n) : rr x ≤ n / 2 := Nat.findGreatest_le _

lemma two_rr_le (x : Word n) : 2 * rr x ≤ n := by have := rr_le x; omega

lemma cut_rr {x : Word n} (hb : Balanced x) : Phi x (rr x) ≤ 0 ∧ Psi x (n - rr x) ≤ 0 :=
  Nat.findGreatest_spec (P := fun i => Phi x i ≤ 0 ∧ Psi x (n - i) ≤ 0) (Nat.zero_le _) (by
    refine ⟨by rw [Phi_zero]; omega, ?_⟩
    rw [Nat.sub_zero, Psi_n x hb]; have := kA_le x; omega)

lemma not_cut {x : Word n} {i : ℕ} (h1 : rr x < i) (h2 : i ≤ n / 2) :
    ¬(Phi x i ≤ 0 ∧ Psi x (n - i) ≤ 0) :=
  Nat.findGreatest_is_greatest h1 h2

lemma rr_eq_iff {x : Word n} {r : ℕ} (hr : r ≤ n / 2) (hc : Phi x r ≤ 0 ∧ Psi x (n - r) ≤ 0)
    (hg : ∀ i, r < i → i ≤ n / 2 → ¬(Phi x i ≤ 0 ∧ Psi x (n - i) ≤ 0)) : rr x = r :=
  Nat.findGreatest_eq_iff.mpr ⟨hr, fun _ => hc, fun i h1 h2 => hg i h1 h2⟩

/-! ### `K = H_r + J_r` -/

section K

variable (x : Word n)

lemma Kr_eq_Phi (hb : Balanced x) {r : ℕ} (hr : 2 * r ≤ n) :
    Hh x r + Jh x r = 2 * Phi x r + ∑ j ∈ Ico r (n - r), (sv x j : ℤ) := by
  rw [← Phi_add_Phi x hb r, Phi_eq_add_sum x (show r ≤ n - r by omega)]; ring

lemma Kr_eq_Psi (hb : Balanced x) {r : ℕ} (hr : 2 * r ≤ n) :
    Hh x r + Jh x r = 2 * Psi x (n - r) + ∑ j ∈ Ico r (n - r), (2 - (sv x j : ℤ)) := by
  rw [← Psi_add_Psi x hb (show r ≤ n by omega), Psi_eq_sub_sum x (show r ≤ n - r by omega)]; ring

lemma Kr_nonneg (hb : Balanced x) (hd : Dyck x) {r : ℕ} (hr : 2 * r ≤ n) :
    0 ≤ Hh x r + Jh x r := by
  by_cases h : r < n
  · have := Hh_nonneg x hd h; have := Jh_nonneg x hb hd h; linarith
  · obtain rfl : r = 0 := by omega
    simp [Hh_zero, Jh_zero]

lemma mem_goodWords {x : Word n} : x ∈ goodWords n ↔ Balanced x ∧ Dyck x ∧ NoFix x := by
  classical
  simp [goodWords]

/-- The four inequalities at the boundary of the central window. -/
lemma bounds {x : Word n} (hx : x ∈ goodWords n) :
    Phi x (rr x) ≤ 0 ∧ 0 ≤ Psi x (rr x) ∧ 0 ≤ Phi x (n - rr x) ∧ Psi x (n - rr x) ≤ 0 := by
  obtain ⟨hb, hd, -⟩ := mem_goodWords.mp hx
  have hr := two_rr_le x
  obtain ⟨c1, c2⟩ := cut_rr hb
  have h0 := Kr_nonneg x hb hd hr
  have e1 := Phi_add_Phi x hb (rr x)
  have e2 := Psi_add_Psi x hb (show rr x ≤ n by omega)
  refine ⟨c1, by linarith, by linarith, c2⟩

/-- `K` equals the number of letters A or the number of letters B in the central window. -/
theorem K_cases {x : Word n} (hx : x ∈ goodWords n) :
    Hh x (rr x) + Jh x (rr x) = ∑ j ∈ Ico (rr x) (n - rr x), (sv x j : ℤ) ∨
    Hh x (rr x) + Jh x (rr x) = ∑ j ∈ Ico (rr x) (n - rr x), (2 - (sv x j : ℤ)) := by
  obtain ⟨hb, hd, hf⟩ := mem_goodWords.mp hx
  have hr := two_rr_le x
  have hle := rr_le x
  have e1 := Kr_eq_Phi x hb hr
  have e2 := Kr_eq_Psi x hb hr
  have h0 := Kr_nonneg x hb hd hr
  obtain ⟨c1, c2⟩ := cut_rr hb
  have hnc : ∀ i, rr x < i → i ≤ n / 2 → ¬(Phi x i ≤ 0 ∧ Psi x (n - i) ≤ 0) :=
    fun i h1 h2 => not_cut h1 h2
  generalize rr x = r at *
  rcases Nat.lt_or_ge r (n / 2) with hlt | hge
  · rcases not_and_or.mp (hnc (r + 1) (by omega) (by omega)) with h | h
    · left
      have s1 := Phi_succ x r
      have s2 := sv_le_two x r
      have nf := (hf r (by omega)).1
      have nf' : ¬(sv x r = 2 ∧ Phi x r = -1) := fun ⟨a, b⟩ =>
        nf ⟨((sv_eq_two_iff x r).mp a).1, ((sv_eq_two_iff x r).mp a).2, b⟩
      have : Phi x r = 0 := by omega
      linarith
    · right
      have s1 : Psi x (n - r) = Psi x (n - (r + 1)) + sv x (n - (r + 1)) - 2 := by
        rw [show n - r = n - (r + 1) + 1 by omega]; exact Psi_succ x _
      have s2 := sv_le_two x (n - (r + 1))
      have nf := (hf (n - (r + 1)) (by omega)).2
      have nf' : ¬(sv x (n - (r + 1)) = 0 ∧ Psi x (n - (r + 1)) = 1) := fun ⟨a, b⟩ =>
        nf ⟨((sv_eq_zero_iff x _).mp a).1, ((sv_eq_zero_iff x _).mp a).2, b⟩
      have : Psi x (n - r) = 0 := by omega
      linarith
  · rcases Nat.lt_or_ge (n - r) (r + 1) with h1 | h1
    · left
      rw [show n - r = r by omega, Ico_self, sum_empty] at e1 ⊢
      omega
    · have hnr : n - r = r + 1 := by omega
      rw [hnr] at e1 e2 c2 ⊢
      simp only [Nat.Ico_succ_singleton, sum_singleton] at e1 e2 ⊢
      have := sv_le_two x r
      omega

end K

/-! ### Keys -/

/-- The central word of `x` at the cut-off `r`. -/
def central (x : Word n) (r : ℕ) : ℕ → ℕ := fun l => if l < n - 2 * r then sv x (r + l) else 0

/-- The key of `x`: cut-off, central word and `K = H_r + J_r`. -/
def key (x : Word n) : ℕ × (ℕ → ℕ) × ℤ := (rr x, central x (rr x), Hh x (rr x) + Jh x (rr x))

/-- The mixed central indices of a key. -/
def mixedSet (n r : ℕ) (D : ℕ → ℕ) : Finset ℕ := (Ico r (n - r)).filter fun j => D (j - r) = 1

lemma central_sub {x : Word n} {r j : ℕ} (h1 : r ≤ j) (h2 : j < n - r) :
    central x r (j - r) = sv x j := by
  unfold central; rw [if_pos (by omega), show r + (j - r) = j by omega]

lemma central_le_two (x : Word n) (r l : ℕ) : central x r l ≤ 2 := by
  unfold central; split_ifs
  · exact sv_le_two x _
  · omega

lemma filter_mixed {x : Word n} {r : ℕ} {D : ℕ → ℕ} (hD : central x r = D) :
    (Ico r (n - r)).filter (fun j => sv x j = 1) = mixedSet n r D := by
  unfold mixedSet
  refine filter_congr fun j hj => ?_
  rw [mem_Ico] at hj
  rw [← hD, central_sub hj.1 hj.2]

lemma filter_mixed' {x : Word n} {r : ℕ} {D : ℕ → ℕ} (hD : central x r = D) :
    (Ico r (n - r)).filter (fun j => sv x j = 1 ∧ bit x.1 j = 1)
      = (mixedSet n r D).filter fun j => bit x.1 j = 1 := by
  rw [← filter_mixed hD, filter_filter]

/-! ### Agreement inside a group -/

lemma Phi_agree {x y : Word n} (hx : Balanced x) (hy : Balanced y) {r : ℕ} (hr : 2 * r ≤ n)
    (hK : Hh x r + Jh x r = Hh y r + Jh y r) (hs : ∀ j, r ≤ j → j < n - r → sv x j = sv y j)
    {i : ℕ} (hi1 : r ≤ i) (hi2 : i ≤ n - r) : Phi x i = Phi y i := by
  have hσ : ∑ j ∈ Ico r (n - r), (sv x j : ℤ) = ∑ j ∈ Ico r (n - r), (sv y j : ℤ) :=
    sum_congr rfl fun j hj => by rw [mem_Ico] at hj; rw [hs j hj.1 hj.2]
  have e1 := Kr_eq_Phi x hx hr
  have e2 := Kr_eq_Phi y hy hr
  have hr' : Phi x r = Phi y r := by linarith
  rw [Phi_eq_add_sum x hi1, Phi_eq_add_sum y hi1, hr']
  congr 1
  exact sum_congr rfl fun j hj => by rw [mem_Ico] at hj; rw [hs j hj.1 (by omega)]

lemma Psi_agree {x y : Word n} (hx : Balanced x) (hy : Balanced y) {r : ℕ} (hr : 2 * r ≤ n)
    (hK : Hh x r + Jh x r = Hh y r + Jh y r) (hs : ∀ j, r ≤ j → j < n - r → sv x j = sv y j)
    {i : ℕ} (hi1 : r ≤ i) (hi2 : i ≤ n - r) : Psi x i = Psi y i := by
  unfold Psi; rw [Phi_agree hx hy hr hK hs hi1 hi2]

/-! ### Active indices -/

lemma mem_act_iff {x : Word n} {r : ℕ} (hr : 2 * r ≤ n) (h1 : Phi x r ≤ 0) (h2 : 0 ≤ Psi x r)
    (h3 : 0 ≤ Phi x (n - r)) (h4 : Psi x (n - r) ≤ 0) (j : ℕ) :
    j ∈ act x ↔ (r ≤ j ∧ j < n - r) ∧ sv x j = 1 ∧ ¬(Phi x (j + 1) ≤ 0 ↔ 0 ≤ Psi x (j + 1)) := by
  classical
  simp only [act, mem_filter, mem_range]
  constructor
  · rintro ⟨hjn, hs, hne⟩
    refine ⟨⟨?_, ?_⟩, hs, hne⟩
    · by_contra hc
      apply hne
      have := Phi_mono x (show j + 1 ≤ r by omega)
      have := Psi_anti x (show j + 1 ≤ r by omega)
      constructor <;> intro <;> linarith
    · by_contra hc
      apply hne
      have := Phi_mono x (show n - r ≤ j by omega)
      have := Psi_anti x (show n - r ≤ j by omega)
      have e1 := Phi_succ x j
      have e2 := Psi_succ x j
      rw [hs] at e1 e2
      push_cast at e1 e2
      constructor <;> intro <;> linarith
  · rintro ⟨⟨_, hj⟩, hs, hne⟩
    exact ⟨by omega, hs, hne⟩

lemma act_uniform {x : Word n} {j j' : ℕ} (hj : j ∈ act x) (hj' : j' ∈ act x) :
    (Phi x (j + 1) ≤ 0 ↔ Phi x (j' + 1) ≤ 0) := by
  classical
  simp only [act, mem_filter] at hj hj'
  obtain ⟨-, -, h⟩ := hj
  obtain ⟨-, -, h'⟩ := hj'
  rcases le_total j j' with hle | hle
  · have a := Phi_mono x (show j + 1 ≤ j' + 1 by omega)
    have b := Psi_anti x (show j + 1 ≤ j' + 1 by omega)
    have hP : Phi x (j' + 1) ≤ 0 → Phi x (j + 1) ≤ 0 := fun h => a.trans h
    have hQ : 0 ≤ Psi x (j' + 1) → 0 ≤ Psi x (j + 1) := fun h => h.trans b
    tauto
  · have a := Phi_mono x (show j' + 1 ≤ j + 1 by omega)
    have b := Psi_anti x (show j' + 1 ≤ j + 1 by omega)
    have hP : Phi x (j + 1) ≤ 0 → Phi x (j' + 1) ≤ 0 := fun h => a.trans h
    have hQ : 0 ≤ Psi x (j + 1) → 0 ≤ Psi x (j' + 1) := fun h => h.trans b
    tauto

/-! ### Ballot paths read on the words -/

/-- Letter `j` of a binary word as a boolean, `false` outside the word. -/
def bget (p : Fin n → Bool) (j : ℕ) : Bool := decide (bit p j = 1)

lemma toNat_bget (p : Fin n → Bool) (j : ℕ) : (bget p j).toNat = bit p j := by
  unfold bget; rcases bit_eq_zero_or_one p j with h | h <;> simp [h]

/-- The left path: letter `l` is `(w_{n-1-l}, p_l)`. -/
def lam (x : Word n) (r : ℕ) : Fin r → Step := fun l => (bget x.2 (n - 1 - l), bget x.1 l)

/-- The right path: letter `l` is `(p_{n-1-l}, w_l)`. -/
def rho (x : Word n) (r : ℕ) : Fin r → Step := fun l => (bget x.1 (n - 1 - l), bget x.2 l)

lemma stepAt_lam (x : Word n) {r l : ℕ} (hl : l < r) :
    stepAt (lam x r) l = (bget x.2 (n - 1 - l), bget x.1 l) := by
  simp [stepAt, hl, lam]

lemma stepAt_rho (x : Word n) {r l : ℕ} (hl : l < r) :
    stepAt (rho x r) l = (bget x.1 (n - 1 - l), bget x.2 l) := by
  simp [stepAt, hl, rho]

lemma height_lam (x : Word n) {r i : ℕ} (hr : r ≤ n) (hi : i ≤ r) :
    height (lam x r) i = Hh x i := by
  induction i with
  | zero => simp [height, Hh_zero]
  | succ i ih =>
    rw [height_succ, ih (by omega), stepAt_lam x (by omega), Hh_succ x (by omega)]
    simp only [toNat_bget]

lemma height_rho (x : Word n) {r i : ℕ} (hr : r ≤ n) (hi : i ≤ r) :
    height (rho x r) i = Jh x i := by
  induction i with
  | zero => simp [height, Jh_zero]
  | succ i ih =>
    rw [height_succ, ih (by omega), stepAt_rho x (by omega), Jh_succ x (by omega)]
    simp only [toNat_bget]

lemma nonneg_lam_iff (x : Word n) {r : ℕ} (hr : r ≤ n) :
    Nonneg (lam x r) ↔ ∀ i < r, DyckAt x i := by
  unfold Nonneg
  refine forall₂_congr fun i hi => ?_
  rw [stepAt_lam x hi, height_lam x hr hi.le, dyckAt_iff_Hh x (by omega)]
  simp only [toNat_bget]

lemma nonneg_rho_iff (x : Word n) {r : ℕ} (hr : r ≤ n) :
    Nonneg (rho x r) ↔ ∀ i < r, DyckAt' x i := by
  unfold Nonneg
  refine forall₂_congr fun i hi => ?_
  rw [stepAt_rho x hi, height_rho x hr hi.le, dyckAt'_iff_Jh x (by omega)]
  simp only [toNat_bget]

end FtzGamma
end

-- ===== from ftz123/FtzGamma/Cone.lean =====
section
/-!
# A Newton cone of symmetric weight functions

Fix a degree `d`. For a weight function `f : ℕ → ℚ` (only its values on `0, …, d` matter) we
consider the polynomial `binPoly d f = ∑ᵤ (d choose u) f(u) Xᵘ`. The functions
`newton d j u = u^{(j)} (d-u)^{(j)}` (falling factorials) are sent to the γ-blocks
`d^{(2j)} Xʲ (1+X)^{d-2j}`, so every nonnegative combination of them gives a γ-positive
polynomial with centre `d/2`.

The cone `Cone d lo` generated by the `newton d j` with `lo ≤ j ≤ d/2` is closed under
* multiplication by `u(d-u) + κ` with `κ ≥ 0` (`Cone.mul_xq_add`),
* pointwise products (`Cone.mul`),
* forgetting variables, `f ↦ (u ↦ f u + f (u+1))` from degree `d+1` to `d` (`Cone.forget`).

These closure properties replace the limit argument of the paper by finite identities.
-/

namespace FtzGamma

open Finset Polynomial

/-! ### Falling factorials over `ℚ` -/

/-- The falling factorial `x (x-1) ⋯ (x-j+1)` over `ℚ`. -/
def ff (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | j + 1 => ff x j * (x - j)

@[simp] lemma ff_zero (x : ℚ) : ff x 0 = 1 := rfl

lemma ff_succ (x : ℚ) (j : ℕ) : ff x (j + 1) = ff x j * (x - j) := rfl

lemma ff_add_one_succ (x : ℚ) (j : ℕ) : ff (x + 1) (j + 1) = (x + 1) * ff x j := by
  induction j with
  | zero => simp [ff]
  | succ j ih => rw [ff_succ, ih, ff_succ]; push_cast; ring

lemma ff_natCast (u j : ℕ) : ff (u : ℚ) j = (u.descFactorial j : ℚ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ff_succ, ih, Nat.descFactorial_succ]
    rcases le_or_gt j u with h | h
    · rw [Nat.cast_mul, Nat.cast_sub h]; ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp

lemma ff_natCast_eq_zero {u j : ℕ} (h : u < j) : ff (u : ℚ) j = 0 := by
  rw [ff_natCast, Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp

/-! ### The Newton basis -/

/-- The Newton basis function `u^{(j)} (d-u)^{(j)}`. -/
def newton (d j u : ℕ) : ℚ := ff u j * ff ((d : ℚ) - u) j

/-- The symmetric variable `u (d - u)`. -/
def xq (d u : ℕ) : ℚ := u * ((d : ℚ) - u)

lemma newton_zero (d u : ℕ) : newton d 0 u = 1 := by simp [newton]

lemma newton_natCast {d j u : ℕ} (hu : u ≤ d) :
    newton d j u = ((u.descFactorial j * (d - u).descFactorial j : ℕ) : ℚ) := by
  rw [newton, show (d : ℚ) - u = ((d - u : ℕ) : ℚ) by rw [Nat.cast_sub hu], ff_natCast,
    ff_natCast]
  push_cast; ring

lemma newton_eq_zero {d j u : ℕ} (hj : d < 2 * j) (hu : u ≤ d) : newton d j u = 0 := by
  rw [newton_natCast hu]
  rcases lt_or_ge u j with h | h
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (show d - u < j by omega)]

lemma newton_nonneg {d j u : ℕ} (hu : u ≤ d) : 0 ≤ newton d j u := by
  rw [newton_natCast hu]; positivity

lemma newton_succ (d j u : ℕ) : newton d (j + 1) u = (xq d u - xq d j) * newton d j u := by
  simp only [newton, ff_succ, xq]; ring

lemma newton_forget (d i u : ℕ) :
    newton (d + 1) (i + 1) u + newton (d + 1) (i + 1) (u + 1)
      = 2 * newton d (i + 1) u + ((i + 1 : ℚ) * ((d : ℚ) - 2 * i)) * newton d i u := by
  have h1 : (((d + 1 : ℕ) : ℚ) - u) = ((d : ℚ) - u) + 1 := by push_cast; ring
  have h2 : (((d + 1 : ℕ) : ℚ) - ((u + 1 : ℕ) : ℚ)) = (d : ℚ) - u := by push_cast; ring
  have h3 : ((u + 1 : ℕ) : ℚ) = (u : ℚ) + 1 := by push_cast; ring
  simp only [newton]
  rw [h1, h2, ff_add_one_succ, h3, ff_add_one_succ]
  simp only [ff_succ]; ring

/-! ### The cone -/

/-- The cone generated by the Newton functions `newton d j`, `lo ≤ j`, `2 j ≤ d`, where two
functions are identified when they agree on `0, …, d`. -/
inductive Cone (d lo : ℕ) : (ℕ → ℚ) → Prop
  | basis (j : ℕ) (hlo : lo ≤ j) (hj : 2 * j ≤ d) : Cone d lo (newton d j)
  | zero : Cone d lo 0
  | add {f g : ℕ → ℚ} : Cone d lo f → Cone d lo g → Cone d lo (f + g)
  | smul {f : ℕ → ℚ} (c : ℚ) (hc : 0 ≤ c) : Cone d lo f → Cone d lo (c • f)
  | congr {f g : ℕ → ℚ} : Cone d lo f → (∀ u ≤ d, f u = g u) → Cone d lo g

namespace Cone

variable {d lo : ℕ} {f g : ℕ → ℚ}

lemma newton' (j : ℕ) (hlo : lo ≤ j) : Cone d lo (newton d j) := by
  by_cases hj : 2 * j ≤ d
  · exact basis j hlo hj
  · exact zero.congr fun u hu => by simp [newton_eq_zero (by omega : d < 2 * j) hu]

lemma mono {lo' : ℕ} (h : Cone d lo f) (hle : lo' ≤ lo) : Cone d lo' f := by
  induction h with
  | basis j hlo hj => exact basis j (hle.trans hlo) hj
  | zero => exact zero
  | add _ _ ih1 ih2 => exact add ih1 ih2
  | smul c hc _ ih => exact smul c hc ih
  | congr _ hfg ih => exact congr ih hfg

lemma sum {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℚ) (h : ∀ i ∈ s, Cone d lo (F i)) :
    Cone d lo (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : Cone d lo 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

lemma mul_sub_xq {l : ℕ} (hl : l ≤ lo) (h : Cone d lo f) :
    Cone d lo (fun u => (xq d u - xq d l) * f u) := by
  induction h with
  | basis j hlo hj =>
    have hc : 0 ≤ xq d j - xq d l := by
      have e : xq d j - xq d l = ((j : ℚ) - l) * ((d : ℚ) - j - l) := by unfold xq; ring
      have h1 : (l : ℚ) ≤ j := by exact_mod_cast hl.trans hlo
      have h2 : ((j : ℚ) + l) ≤ d := by exact_mod_cast (by omega : j + l ≤ d)
      rw [e]; apply mul_nonneg <;> linarith
    refine congr (add (newton' (j + 1) (by omega)) (smul _ hc (basis j hlo hj))) ?_
    intro u _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, newton_succ]; ring
  | zero => exact congr zero (fun u _ => by simp)
  | add _ _ ih1 ih2 => exact congr (add ih1 ih2) (fun u _ => by simp only [Pi.add_apply]; ring)
  | smul c hc _ ih =>
    exact congr (smul c hc ih) (fun u _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  | congr _ hfg ih => exact congr ih (fun u hu => by rw [hfg u hu])

/-- Multiplication by `u (d - u) + κ`, `κ ≥ 0`, preserves the cone. -/
lemma mul_xq_add (κ : ℚ) (hκ : 0 ≤ κ) (h : Cone d lo f) :
    Cone d lo (fun u => (xq d u + κ) * f u) :=
  congr (add (mul_sub_xq (Nat.zero_le lo) h) (smul κ hκ h))
    (fun u _ => by simp [xq]; ring)

lemma newton_mul {i j : ℕ} (hji : j ≤ i) (hi : 2 * i ≤ d) :
    Cone d i (fun u => newton d i u * newton d j u) := by
  induction j with
  | zero => exact congr (basis i le_rfl hi) (fun u _ => by simp [newton_zero])
  | succ j ih =>
    exact congr (mul_sub_xq (l := j) (by omega) (ih (by omega)))
      (fun u _ => by simp only [newton_succ]; ring)

lemma mul_newton {i : ℕ} (hi : 2 * i ≤ d) (hg : Cone d 0 g) :
    Cone d 0 (fun u => newton d i u * g u) := by
  induction hg with
  | basis j _ hj =>
    rcases le_total j i with h | h
    · exact (newton_mul h hi).mono (Nat.zero_le _)
    · exact ((newton_mul h hj).mono (Nat.zero_le _)).congr (fun u _ => mul_comm _ _)
  | zero => exact congr zero (fun u _ => by simp)
  | add _ _ ih1 ih2 => exact congr (add ih1 ih2) (fun u _ => by simp only [Pi.add_apply]; ring)
  | smul c hc _ ih =>
    exact congr (smul c hc ih) (fun u _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  | congr _ hfg ih => exact congr ih (fun u hu => by rw [hfg u hu])

/-- The cone is closed under pointwise products. -/
lemma mul (hf : Cone d 0 f) (hg : Cone d 0 g) : Cone d 0 (f * g) := by
  induction hf with
  | basis i _ hi => exact (mul_newton hi hg).congr (fun u _ => rfl)
  | zero => exact congr zero (fun u _ => by simp)
  | add _ _ ih1 ih2 =>
    exact congr (add ih1 ih2) (fun u _ => by simp only [Pi.add_apply, Pi.mul_apply]; ring)
  | smul c hc _ ih =>
    exact congr (smul c hc ih)
      (fun u _ => by simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring)
  | congr _ hfg ih => exact congr ih (fun u hu => by simp only [Pi.mul_apply]; rw [hfg u hu])

/-- Forgetting one variable: setting it to `1` in the symmetric multiaffine polynomial. -/
lemma forget (h : Cone (d + 1) 0 f) : Cone d 0 (fun u => f u + f (u + 1)) := by
  induction h with
  | basis j _ hj =>
    cases j with
    | zero =>
      exact congr (smul 2 (by norm_num) (basis 0 le_rfl (by omega)))
        (fun u _ => by simp [newton_zero]; norm_num)
    | succ i =>
      have hc : 0 ≤ (i + 1 : ℚ) * ((d : ℚ) - 2 * i) := by
        have : (2 * i : ℚ) + 1 ≤ d := by exact_mod_cast (by omega : 2 * i + 1 ≤ d)
        apply mul_nonneg <;> linarith
      refine congr (add (smul 2 (by norm_num) (newton' (i + 1) (Nat.zero_le _)))
        (smul _ hc (newton' i (Nat.zero_le _)))) ?_
      intro u _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, newton_forget]
  | zero => exact congr zero (fun u _ => by simp)
  | add _ _ ih1 ih2 => exact congr (add ih1 ih2) (fun u _ => by simp only [Pi.add_apply]; ring)
  | smul c hc _ ih =>
    exact congr (smul c hc ih) (fun u _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  | congr _ hfg ih =>
    exact congr ih (fun u hu => by rw [hfg u (by omega), hfg (u + 1) (by omega)])

end Cone

/-! ### Forgetting several variables -/

/-- Setting `q` of the variables of a symmetric multiaffine polynomial equal to `1`:
on weight functions, `f ↦ (s ↦ ∑ₜ (q choose t) f (s + t))`. -/
def forgetN (q : ℕ) (f : ℕ → ℚ) (s : ℕ) : ℚ :=
  ∑ t ∈ range (q + 1), (q.choose t : ℚ) * f (s + t)

lemma forgetN_zero (f : ℕ → ℚ) (s : ℕ) : forgetN 0 f s = f s := by simp [forgetN]

lemma forgetN_succ (q : ℕ) (f : ℕ → ℚ) (s : ℕ) :
    forgetN (q + 1) f s = forgetN q f s + forgetN q f (s + 1) := by
  simp only [forgetN]
  rw [sum_range_succ' _ (q + 1)]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib]
  rw [sum_range_succ (fun t => (q.choose (t + 1) : ℚ) * f (s + (t + 1))) q,
    sum_range_succ' (fun t => (q.choose t : ℚ) * f (s + t)) q]
  simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right,
    Nat.cast_one]
  have : ∀ t, s + 1 + t = s + (t + 1) := fun t => by omega
  simp only [this]
  ring

lemma Cone.forgetN {L q : ℕ} {f : ℕ → ℚ} (h : Cone (L + q) 0 f) : Cone L 0 (forgetN q f) := by
  induction q generalizing L with
  | zero => exact h.congr (fun u _ => (forgetN_zero f u).symm)
  | succ q ih =>
    have h' : Cone ((L + 1) + q) 0 f := by rwa [show L + 1 + q = L + (q + 1) by omega]
    exact (Cone.forget (ih h')).congr (fun u _ => (forgetN_succ q f u).symm)

/-! ### From the cone to γ-positivity -/

/-- The polynomial `∑ᵤ (d choose u) f(u) Xᵘ` attached to a weight function. -/
noncomputable def binPoly (d : ℕ) (f : ℕ → ℚ) : ℚ[X] :=
  ∑ u ∈ range (d + 1), C ((d.choose u : ℚ) * f u) * X ^ u

/-- The polynomial `∑ⱼ γⱼ Xʲ (1+X)^{d-2j}` with centre `d/2`. -/
noncomputable def gammaPoly (d : ℕ) (γ : ℕ → ℚ) : ℚ[X] :=
  ∑ j ∈ range (d / 2 + 1), C (γ j) * X ^ j * (1 + X) ^ (d - 2 * j)

/-- `P` has a nonnegative γ-expansion with centre `d/2`. -/
def GammaNonneg (d : ℕ) (P : ℚ[X]) : Prop :=
  ∃ γ : ℕ → ℚ, (∀ j, 0 ≤ γ j) ∧ P = gammaPoly d γ

open Nat in
lemma choose_mul_descFactorial {d j m : ℕ} (h1 : j ≤ m) (h2 : m + j ≤ d) :
    d.choose m * (m.descFactorial j * (d - m).descFactorial j)
      = d.descFactorial (2 * j) * (d - 2 * j).choose (m - j) := by
  have e1 : (m - j)! * m.descFactorial j = m ! := Nat.factorial_mul_descFactorial h1
  have e2 : (d - m - j)! * (d - m).descFactorial j = (d - m)! :=
    Nat.factorial_mul_descFactorial (by omega)
  have e3 : (d - 2 * j)! * d.descFactorial (2 * j) = d ! :=
    Nat.factorial_mul_descFactorial (by omega)
  have e4 : d.choose m * m ! * (d - m)! = d ! := Nat.choose_mul_factorial_mul_factorial (by omega)
  have e5 : (d - 2 * j).choose (m - j) * (m - j)! * (d - 2 * j - (m - j))! = (d - 2 * j)! :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have e6 : d - 2 * j - (m - j) = d - m - j := by omega
  rw [e6] at e5
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (m - j)! * (d - m - j)! by positivity)
  calc d.choose m * (m.descFactorial j * (d - m).descFactorial j) * ((m - j)! * (d - m - j)!)
      = d.choose m * ((m - j)! * m.descFactorial j) * ((d - m - j)! * (d - m).descFactorial j) := by
        ring
    _ = d ! := by rw [e1, e2, e4]
    _ = d.descFactorial (2 * j) * ((d - 2 * j).choose (m - j) * (m - j)! * (d - m - j)!) := by
        rw [e5, ← e3]; ring
    _ = _ := by ring

lemma binPoly_newton {d j : ℕ} (hj : 2 * j ≤ d) :
    binPoly d (newton d j) = C (ff d (2 * j)) * X ^ j * (1 + X) ^ (d - 2 * j) := by
  ext m
  simp only [binPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp only [mem_range]
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_one_add_X_pow, ff_natCast]
  by_cases hm : m ≤ d
  · rw [if_pos (by omega), newton_natCast hm]
    by_cases hjm : j ≤ m
    · rw [if_pos hjm]
      by_cases hmj : m + j ≤ d
      · rw [← Nat.cast_mul, ← Nat.cast_mul, choose_mul_descFactorial hjm hmj]
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (show d - m < j by omega),
          Nat.choose_eq_zero_of_lt (show d - 2 * j < m - j by omega)]
        simp
    · rw [if_neg hjm, Nat.descFactorial_eq_zero_iff_lt.mpr (show m < j by omega)]
      simp
  · rw [if_neg (by omega)]
    split_ifs with h
    · rw [Nat.choose_eq_zero_of_lt (show d - 2 * j < m - j by omega)]; simp
    · simp

lemma binPoly_congr {d : ℕ} {f g : ℕ → ℚ} (h : ∀ u ≤ d, f u = g u) :
    binPoly d f = binPoly d g :=
  sum_congr rfl fun u hu => by rw [h u (by simpa [Nat.lt_succ_iff] using hu)]

lemma binPoly_add (d : ℕ) (f g : ℕ → ℚ) : binPoly d (f + g) = binPoly d f + binPoly d g := by
  simp only [binPoly, ← sum_add_distrib, Pi.add_apply, mul_add, C_add, add_mul]

lemma gammaPoly_add (d : ℕ) (γ δ : ℕ → ℚ) :
    gammaPoly d (γ + δ) = gammaPoly d γ + gammaPoly d δ := by
  simp only [gammaPoly, ← sum_add_distrib, Pi.add_apply, C_add]
  exact sum_congr rfl fun _ _ => by ring

lemma gammaPoly_smul (d : ℕ) (c : ℚ) (γ : ℕ → ℚ) :
    gammaPoly d (c • γ) = C c * gammaPoly d γ := by
  simp only [gammaPoly, mul_sum, Pi.smul_apply, smul_eq_mul, C_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma GammaNonneg.add {d : ℕ} {P Q : ℚ[X]} (hP : GammaNonneg d P) (hQ : GammaNonneg d Q) :
    GammaNonneg d (P + Q) := by
  obtain ⟨γ, hγ, rfl⟩ := hP
  obtain ⟨δ, hδ, rfl⟩ := hQ
  exact ⟨γ + δ, fun j => add_nonneg (hγ j) (hδ j), (gammaPoly_add d γ δ).symm⟩

lemma GammaNonneg.zero (d : ℕ) : GammaNonneg d 0 :=
  ⟨0, fun _ => le_rfl, by simp [gammaPoly]⟩

lemma GammaNonneg.sum {ι : Type*} {d : ℕ} (s : Finset ι) (P : ι → ℚ[X])
    (h : ∀ i ∈ s, GammaNonneg d (P i)) : GammaNonneg d (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using GammaNonneg.zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma GammaNonneg.smul {d : ℕ} {P : ℚ[X]} (c : ℚ) (hc : 0 ≤ c) (hP : GammaNonneg d P) :
    GammaNonneg d (C c * P) := by
  obtain ⟨γ, hγ, rfl⟩ := hP
  exact ⟨c • γ, fun j => mul_nonneg hc (hγ j), (gammaPoly_smul d c γ).symm⟩

/-- Multiplying by `Xᵉ` raises the centre by `e`. -/
lemma GammaNonneg.X_pow_mul {d : ℕ} {P : ℚ[X]} (e : ℕ) (hP : GammaNonneg d P) :
    GammaNonneg (d + 2 * e) (X ^ e * P) := by
  obtain ⟨γ, hγ, rfl⟩ := hP
  refine ⟨fun j => if e ≤ j then γ (j - e) else 0, fun j => by dsimp only; split_ifs <;> simp [hγ], ?_⟩
  rw [gammaPoly, gammaPoly, mul_sum]
  conv_rhs => rw [show (d + 2 * e) / 2 + 1 = e + (d / 2 + 1) by omega, sum_range_add]
  rw [Finset.sum_eq_zero (s := range e) (fun j hj => by
    rw [if_neg (by simpa using hj)]; simp), zero_add]
  refine sum_congr rfl fun j hj => ?_
  rw [if_pos (by omega), show e + j - e = j by omega,
    show d + 2 * e - 2 * (e + j) = d - 2 * j by omega]
  ring

/-- The main bridge: weight functions in the cone give γ-positive polynomials. -/
theorem Cone.gammaNonneg {d lo : ℕ} {f : ℕ → ℚ} (h : Cone d lo f) :
    GammaNonneg d (binPoly d f) := by
  induction h with
  | basis j _ hj =>
    refine ⟨fun i => if i = j then ff d (2 * j) else 0, fun i => ?_, ?_⟩
    · dsimp only
      split_ifs
      · rw [ff_natCast]; positivity
      · exact le_rfl
    · rw [binPoly_newton hj, gammaPoly]
      simp only [apply_ite C, C_0, ite_mul, zero_mul]
      rw [sum_ite_eq' (range (d / 2 + 1)) j, if_pos (by rw [mem_range]; omega)]
  | zero => simpa [binPoly] using GammaNonneg.zero d
  | add _ _ ih1 ih2 => rw [binPoly_add]; exact ih1.add ih2
  | smul c hc _ ih =>
    have := ih.smul c hc
    convert this using 1
    simp only [binPoly, mul_sum, Pi.smul_apply, smul_eq_mul, C_mul]
    exact sum_congr rfl fun _ _ => by ring
  | congr _ hfg ih => rwa [← binPoly_congr hfg]

/-! ### Specialising a symmetric multiaffine polynomial -/

/-- Let `T ⊆ S` with `#T = L`, `#S = M`. Summing `X^{#(T ∩ U)} f(#U)` over `U ⊆ S` gives
`binPoly L (forgetN (M - L) f)`: the variables of `S \ T` are set to `1`. -/
lemma sum_powerset_eq_binPoly {α : Type*} [DecidableEq α] (S T : Finset α) (hTS : T ⊆ S)
    (f : ℕ → ℚ) :
    ∑ U ∈ S.powerset, X ^ (T ∩ U).card * C (f U.card)
      = binPoly T.card (forgetN (S.card - T.card) f) := by
  have hsplit : ∑ U ∈ S.powerset, X ^ (T ∩ U).card * C (f U.card)
      = ∑ V ∈ T.powerset ×ˢ (S \ T).powerset, X ^ V.1.card * C (f (V.1.card + V.2.card)) := by
    refine sum_nbij' (fun U => (T ∩ U, U \ T)) (fun V => V.1 ∪ V.2) ?_ ?_ ?_ ?_ ?_
    · intro U hU
      simp only [mem_powerset, mem_product] at hU ⊢
      exact ⟨inter_subset_left, sdiff_subset_sdiff hU le_rfl⟩
    · intro V hV
      simp only [mem_powerset, mem_product] at hV ⊢
      exact union_subset (hV.1.trans hTS) (hV.2.trans sdiff_subset)
    · intro U hU
      ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    · intro V hV
      simp only [mem_powerset, mem_product] at hV
      have h1 : T ∩ (V.1 ∪ V.2) = V.1 := by
        ext x; simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hx, hx' | hx'⟩
          · exact hx'
          · exact absurd hx (mem_sdiff.mp (hV.2 hx')).2
        · intro hx; exact ⟨hV.1 hx, Or.inl hx⟩
      have h2 : (V.1 ∪ V.2) \ T = V.2 := by
        ext x; simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hx | hx, hxT⟩
          · exact absurd (hV.1 hx) hxT
          · exact hx
        · intro hx; exact ⟨Or.inr hx, (mem_sdiff.mp (hV.2 hx)).2⟩
      rw [h1, h2]
    · intro U hU
      simp only [mem_powerset] at hU
      have : U.card = (T ∩ U).card + (U \ T).card := by
        rw [← card_union_of_disjoint]
        · congr 1; ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
        · exact disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp hx').2 (mem_inter.mp hx).1
      rw [this]
  rw [hsplit, sum_product]
  simp_rw [← mul_sum]
  have inner : ∀ a : ℕ, ∑ V ∈ (S \ T).powerset, C (f (a + V.card))
      = C (forgetN (S.card - T.card) f a) := by
    intro a
    rw [sum_powerset_apply_card (fun t => C (f (a + t))), card_sdiff_of_subset hTS, forgetN,
      map_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [nsmul_eq_mul, C_mul, C_eq_natCast]
  simp_rw [inner]
  rw [sum_powerset_apply_card (fun s => X ^ s * C (forgetN (S.card - T.card) f s)), binPoly]
  refine sum_congr rfl fun s _ => ?_
  rw [nsmul_eq_mul, C_mul, C_eq_natCast]; ring

end FtzGamma
end

-- ===== from ftz123/FtzGamma/Weights.lean =====
section
/-!
# Products of ballot numbers lie in the Newton cone

For integers `r, a, M` the weight `u ↦ bal r (a+M-u) · bal r (a+u)` (`u = 0, …, M`) is the
distribution of the orientations of the `M` mixed central letters in a group. We show that it
lies in `Cone M 0` (`Cone.ballotWeight`), which is the analytic heart of the γ-positivity.

The proof uses the closed form of the ballot numbers, which writes the weight as
`((2r)!)² · (4u(M-u) + κ) · φ_b(u) · φ_c(u)` with `φ_b(u) = 1/((b-u)! (b+u-M)!)`, and the exact
expansion (`phi_expansion`, a Vandermonde convolution)

`1/((b-u)! (b+u-d)!) = ∑ⱼ u^{(j)} (d-u)^{(j)} / (j! b! (b+j-d)!)`.
-/

namespace FtzGamma

open Finset Nat

/-- `φ_b(u) = 1/((b-u)! (b+u-d)!)`, and `0` outside its support. -/
noncomputable def phi (d b u : ℕ) : ℚ :=
  if u ≤ b ∧ d ≤ b + u then (((b - u)! : ℚ) * ((b + u - d)! : ℚ))⁻¹ else 0

/-- The (nonnegative) Newton coefficients of `φ_b`. -/
noncomputable def phiCoeff (d b j : ℕ) : ℚ :=
  if d ≤ b + j then ((j ! : ℚ) * (b ! : ℚ) * ((b + j - d)! : ℚ))⁻¹ else 0

lemma phiCoeff_nonneg (d b j : ℕ) : 0 ≤ phiCoeff d b j := by
  unfold phiCoeff; split_ifs <;> positivity

/-- One term of the expansion of `φ_b(u)`, for `u ≤ b`. -/
lemma phiCoeff_mul_newton {d b u j : ℕ} (hu : u ≤ d) (hub : u ≤ b) :
    phiCoeff d b j * newton d j u
      = if j ≤ d - u then
          (u.choose j : ℚ) * ((b - u).choose (d - u - j) : ℚ) * ((d - u)! : ℚ)
            / (((b - u)! : ℚ) * (b ! : ℚ))
        else 0 := by
  rw [newton_natCast hu]
  set e := d - u with he
  set β := b - u with hβ
  split_ifs with hje
  · unfold phiCoeff
    split_ifs with hdb
    · have hc := Nat.choose_mul_factorial_mul_factorial (show e - j ≤ β by omega)
      have hd := Nat.factorial_mul_descFactorial hje
      have hU := Nat.descFactorial_eq_factorial_mul_choose u j
      rw [show b + j - d = β - (e - j) by omega, ← hc, ← hd, hU]
      have : ((β.choose (e - j)) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (show e - j ≤ β by omega)).ne'
      push_cast
      field_simp
    · rw [Nat.choose_eq_zero_of_lt (show β < e - j by omega)]; simp
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (show e < j by omega)]; simp

/-- The exact Newton expansion of `φ_b`. -/
lemma phi_expansion {d b u : ℕ} (hu : u ≤ d) :
    ∑ j ∈ range (d + 1), phiCoeff d b j * newton d j u = phi d b u := by
  rcases Nat.lt_or_ge b u with hbu | hub
  · rw [phi, if_neg (by omega)]
    refine sum_eq_zero fun j _ => ?_
    unfold phiCoeff
    split_ifs with h
    · rw [newton_natCast hu, Nat.descFactorial_eq_zero_iff_lt.mpr
        (show d - u < j by omega)]; simp
    · simp
  · simp_rw [phiCoeff_mul_newton hu hub]
    rw [← sum_subset (range_subset_range.mpr (show d - u + 1 ≤ d + 1 by omega))
      (fun j _ hj => by rw [if_neg (by simpa using hj)])]
    rw [sum_congr rfl (fun j hj => if_pos (by simpa [Nat.lt_succ_iff] using hj)), ← sum_div,
      ← sum_mul]
    have hV : ∑ j ∈ range (d - u + 1), (u.choose j : ℚ) * ((b - u).choose (d - u - j) : ℚ)
        = (b.choose (d - u) : ℚ) := by
      rw [show b = u + (b - u) by omega, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      push_cast
      rw [show u + (b - u) - u = b - u by omega]
    rw [hV, phi]
    split_ifs with h
    · have hc := Nat.choose_mul_factorial_mul_factorial (show d - u ≤ b by omega)
      rw [← hc, show b - (d - u) = b + u - d by omega]
      push_cast
      have : ((b.choose (d - u)) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (show d - u ≤ b by omega)).ne'
      field_simp
    · rw [Nat.choose_eq_zero_of_lt (show b < d - u by omega)]; simp

lemma Cone.phi (d b : ℕ) : Cone d 0 (phi d b) :=
  (Cone.sum (range (d + 1)) (fun j => phiCoeff d b j • newton d j)
      (fun j _ => Cone.smul _ (phiCoeff_nonneg d b j) (Cone.newton' j (Nat.zero_le _)))).congr
    (fun u hu => by
      rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul]; exact phi_expansion hu)

/-- The orientation weight of a group: `bal r (a+M-u) · bal r (a+u)`. -/
def ballotWeight (r a M u : ℕ) : ℚ := (bal r (a + M - u) : ℚ) * (bal r (a + u) : ℚ)

lemma ballotWeight_symm {r a M u : ℕ} (hu : u ≤ M) :
    ballotWeight r a M (M - u) = ballotWeight r a M u := by
  unfold ballotWeight; rw [show a + M - (M - u) = a + u by omega,
    show a + (M - u) = a + M - u by omega, mul_comm]

/-- The orientation weight of a group lies in the Newton cone. -/
theorem Cone.ballotWeight (r a M : ℕ) : Cone M 0 (ballotWeight r a M) := by
  by_cases har : r < a
  · exact Cone.zero.congr fun u _ => by
      simp [FtzGamma.ballotWeight, bal_eq_zero (show r < a + u by omega)]
  rw [not_lt] at har
  set b := r - a
  set c := r + a + M + 1
  set κ : ℚ := (2 * a + 1) * (2 * a + 2 * M + 1)
  have hcone : Cone M 0 (fun u => (4 * ((2 * r)! : ℚ) ^ 2) •
      ((xq M u + κ / 4) * (FtzGamma.phi M b u * FtzGamma.phi M c u))) :=
    Cone.smul _ (by positivity) (Cone.mul_xq_add _ (by positivity)
      (Cone.mul (Cone.phi M b) (Cone.phi M c)))
  refine hcone.congr fun u hu => ?_
  simp only [smul_eq_mul, FtzGamma.ballotWeight, FtzGamma.phi]
  rw [if_pos (show u ≤ c ∧ M ≤ c + u by omega)]
  by_cases hs : u ≤ b ∧ M ≤ b + u
  · rw [if_pos hs, bal_eq_balQ (show a + M - u ≤ r by omega), bal_eq_balQ (show a + u ≤ r by omega),
      balQ_eq (x := b + u - M) (y := c - u) (z := 2 * r) (by omega) (by omega) rfl,
      balQ_eq (x := b - u) (y := c + u - M) (z := 2 * r) (by omega) (by omega) rfl]
    simp only [xq, κ]
    rw [Nat.cast_sub (show u ≤ a + M by omega)]
    push_cast
    field_simp
    ring
  · rw [if_neg hs]
    rcases not_and_or.mp hs with h | h
    · rw [bal_eq_zero (show r < a + u by omega)]; simp
    · rw [bal_eq_zero (show r < a + M - u by omega)]; simp

end FtzGamma
end

-- ===== from ftz123/FtzGamma/GroupSum.lean =====
section
/-!
# The excedance polynomial of a group

Fix a key `(r, D, K)` realised by a good pair `x₀`. The words with this key are in bijection
(`encT`, `dec`) with the triples `(S, λ, ρ)` where `S` is a set of mixed central indices (the
indices where the position word has the letter A), and `λ`, `ρ` are ballot paths of length `r`
ending at heights `a + M - #S` and `a + #S` (`Tset`). On a group the excedance number is
`(n - L)/2` plus the number of active indices of a fixed colour (`excW_eq`). Hence the group
polynomial is `X^{(n-L)/2} · binPoly L (forgetN (M - L) w)` with `w = ballotWeight r a M`
(`group_sum_eq`), which is γ-positive with centre `n/2` (`group_gammaNonneg`).
-/

namespace FtzGamma

open Finset Polynomial

variable {n : ℕ}

/-- The words of a group, with all the data of the key. -/
structure GroupCtx (x : Word n) (r : ℕ) (D : ℕ → ℕ) (K : ℤ) : Prop where
  good : x ∈ goodWords n
  hr : rr x = r
  hD : central x r = D
  hK : Hh x r + Jh x r = K

/-- The orientation of `x`: the mixed central indices where the position word has letter A. -/
noncomputable def orient (n r : ℕ) (D : ℕ → ℕ) (x : Word n) : Finset ℕ := by
  classical exact (mixedSet n r D).filter fun j => bit x.1 j = 1

lemma mem_orient {r : ℕ} {D : ℕ → ℕ} {x : Word n} {j : ℕ} :
    j ∈ orient n r D x ↔ j ∈ mixedSet n r D ∧ bit x.1 j = 1 := by
  classical
  simp [orient]

lemma orient_subset {r : ℕ} {D : ℕ → ℕ} (x : Word n) : orient n r D x ⊆ mixedSet n r D :=
  fun _ hj => (mem_orient.mp hj).1

lemma sum_bit_eq_card (p : Fin n → Bool) (A : Finset ℕ) :
    ∑ j ∈ A, bit p j = (A.filter fun j => bit p j = 1).card := by
  rw [card_filter]
  refine sum_congr rfl fun j _ => ?_
  rcases bit_eq_zero_or_one p j with h | h <;> simp [h]

lemma sum_one_sub_bit_eq_card (p : Fin n → Bool) (A : Finset ℕ) :
    ∑ j ∈ A, (1 - bit p j) = (A.filter fun j => ¬bit p j = 1).card := by
  rw [card_filter]
  refine sum_congr rfl fun j _ => ?_
  rcases bit_eq_zero_or_one p j with h | h <;> simp [h]

lemma mixedSet_le {r : ℕ} {D : ℕ → ℕ} {j : ℕ} (h : j ∈ mixedSet n r D) :
    (r ≤ j ∧ j < n - r) ∧ D (j - r) = 1 := by
  simpa [mixedSet] using h

namespace GroupCtx

variable {x y : Word n} {r : ℕ} {D : ℕ → ℕ} {K : ℤ}

lemma of_key (hx : x ∈ goodWords n) (h : key x = (r, D, K)) : GroupCtx x r D K := by
  simp only [key, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  subst h1
  exact ⟨hx, rfl, h2, h3⟩

lemma key_eq (c : GroupCtx x r D K) : key x = (r, D, K) := by
  obtain ⟨_, h1, h2, h3⟩ := c
  subst h1
  simp [key, h2, h3]

lemma two_r (c : GroupCtx x r D K) : 2 * r ≤ n := by
  have := two_rr_le x; rwa [c.hr] at this

lemma r_le (c : GroupCtx x r D K) : r ≤ n / 2 := by
  have := rr_le x; rwa [c.hr] at this

lemma bal (c : GroupCtx x r D K) : Balanced x := (mem_goodWords.mp c.good).1

lemma dyck (c : GroupCtx x r D K) : Dyck x := (mem_goodWords.mp c.good).2.1

lemma nofix (c : GroupCtx x r D K) : NoFix x := (mem_goodWords.mp c.good).2.2

lemma D_le (c : GroupCtx x r D K) (l : ℕ) : D l ≤ 2 := by
  rw [← c.hD]; exact central_le_two x r l

lemma D_zero (c : GroupCtx x r D K) {l : ℕ} (h : n - 2 * r ≤ l) : D l = 0 := by
  rw [← c.hD]; unfold central; rw [if_neg (by omega)]

lemma D_eq (c : GroupCtx x r D K) {j : ℕ} (h1 : r ≤ j) (h2 : j < n - r) : D (j - r) = sv x j := by
  rw [← c.hD, central_sub h1 h2]

lemma bounds' (c : GroupCtx x r D K) :
    Phi x r ≤ 0 ∧ 0 ≤ Psi x r ∧ 0 ≤ Phi x (n - r) ∧ Psi x (n - r) ≤ 0 := by
  have := bounds c.good; rwa [c.hr] at this

lemma not_cut' (c : GroupCtx x r D K) {i : ℕ} (h1 : r < i) (h2 : i ≤ n / 2) :
    ¬(Phi x i ≤ 0 ∧ Psi x (n - i) ≤ 0) :=
  not_cut (by rw [c.hr]; exact h1) h2

lemma M_le_K (c : GroupCtx x r D K) : ((mixedSet n r D).card : ℤ) ≤ K := by
  have hk := K_cases c.good
  rw [c.hr, c.hK] at hk
  have hm := card_mixed_le x (Ico r (n - r))
  rw [filter_mixed c.hD] at hm
  rcases hk with h | h
  · rw [h]; exact hm.1
  · rw [h]; exact hm.2

lemma balance (c : GroupCtx x r D K) :
    2 * Hh x r = K + (mixedSet n r D).card - 2 * (orient n r D x).card := by
  classical
  have h1 := cnt_diff_eq x c.two_r
  have hb := c.bal
  unfold Balanced at hb
  rw [hb, sub_self, sum_bit_sub_eq, filter_mixed c.hD, filter_mixed' c.hD] at h1
  have := c.hK
  have ho : orient n r D x = (mixedSet n r D).filter fun j => bit x.1 j = 1 := by
    ext j; rw [mem_orient, mem_filter]
  rw [ho]
  linarith

lemma exists_a (c : GroupCtx x r D K) : ∃ a : ℕ, (2 * a : ℤ) = K - (mixedSet n r D).card := by
  have h1 := c.balance
  have h2 := c.M_le_K
  have h3 : (orient n r D x).card ≤ (mixedSet n r D).card := card_le_card (orient_subset x)
  refine ⟨(Hh x r + (orient n r D x).card - (mixedSet n r D).card).toNat, ?_⟩
  have : 0 ≤ Hh x r + (orient n r D x).card - (mixedSet n r D).card := by linarith
  rw [Int.toNat_of_nonneg this]
  linarith

lemma agree (c : GroupCtx x r D K) (c' : GroupCtx y r D K) {i : ℕ} (h1 : r ≤ i)
    (h2 : i ≤ n - r) : Phi y i = Phi x i ∧ Psi y i = Psi x i := by
  have hs : ∀ j, r ≤ j → j < n - r → sv y j = sv x j :=
    fun j a b => (c'.D_eq a b).symm.trans (c.D_eq a b)
  have hK : Hh y r + Jh y r = Hh x r + Jh x r := by rw [c.hK, c'.hK]
  exact ⟨Phi_agree c'.bal c.bal c.two_r hK hs h1 h2, Psi_agree c'.bal c.bal c.two_r hK hs h1 h2⟩

lemma act_eq (c : GroupCtx x r D K) (c' : GroupCtx y r D K) : act y = act x := by
  ext j
  obtain ⟨a1, a2, a3, a4⟩ := c.bounds'
  obtain ⟨b1, b2, b3, b4⟩ := c'.bounds'
  rw [mem_act_iff c'.two_r b1 b2 b3 b4, mem_act_iff c.two_r a1 a2 a3 a4]
  constructor
  · rintro ⟨hj, hs, hne⟩
    obtain ⟨e1, e2⟩ := c.agree c' (i := j + 1) (by omega) (by omega)
    refine ⟨hj, ?_, ?_⟩
    · rw [← c.D_eq hj.1 hj.2, c'.D_eq hj.1 hj.2]; exact hs
    · rwa [e1, e2] at hne
  · rintro ⟨hj, hs, hne⟩
    obtain ⟨e1, e2⟩ := c.agree c' (i := j + 1) (by omega) (by omega)
    refine ⟨hj, ?_, ?_⟩
    · rw [← c'.D_eq hj.1 hj.2, c.D_eq hj.1 hj.2]; exact hs
    · rwa [e1, e2]

lemma act_sub (c : GroupCtx x r D K) : act x ⊆ mixedSet n r D := by
  intro j hj
  obtain ⟨a1, a2, a3, a4⟩ := c.bounds'
  rw [mem_act_iff c.two_r a1 a2 a3 a4] at hj
  obtain ⟨⟨h1, h2⟩, hs, -⟩ := hj
  simp only [mixedSet, mem_filter, mem_Ico]
  exact ⟨⟨h1, h2⟩, by rw [c.D_eq h1 h2, hs]⟩

end GroupCtx

lemma card_act_le (x : Word n) : (act x).card ≤ n := by
  classical
  calc (act x).card ≤ (range n).card := card_le_card (by unfold act; exact filter_subset _ _)
    _ = n := card_range n

/-! ### The excedance number on a group -/

/-- All active indices use colour A (`Φ(j+1) ≤ 0`). -/
def alphaP (x : Word n) : Prop := ∀ j ∈ act x, Phi x (j + 1) ≤ 0

/-- The number of excedances among the active indices, as a function of the orientation. -/
noncomputable def eS (x₀ : Word n) (S : Finset ℕ) : ℕ := by
  classical exact if alphaP x₀ then (act x₀ ∩ S).card else (act x₀ \ S).card

section exc

variable {x x₀ : Word n} {r : ℕ} {D : ℕ → ℕ} {K : ℤ}

open Classical in
lemma ePos_act (c : GroupCtx x r D K) (c₀ : GroupCtx x₀ r D K) {j : ℕ} (hj : j ∈ act x₀) :
    ePos x j = if alphaP x₀ then bit x.1 j else 1 - bit x.1 j := by
  have hj' := hj
  obtain ⟨a1, a2, a3, a4⟩ := c₀.bounds'
  rw [mem_act_iff c₀.two_r a1 a2 a3 a4] at hj'
  obtain ⟨hjr, -, hne⟩ := hj'
  obtain ⟨e1, e2⟩ := c₀.agree c (i := j + 1) (by omega) (by omega)
  unfold ePos
  rw [e1, e2]
  by_cases hα : alphaP x₀
  · have hP := hα j hj
    have hQ : ¬0 ≤ Psi x₀ (j + 1) := fun h => hne ⟨fun _ => h, fun _ => hP⟩
    rw [if_pos hα]
    rcases bit_eq_zero_or_one x.1 j with h | h <;> simp [h, hP, hQ]
  · have hP : ¬Phi x₀ (j + 1) ≤ 0 := by
      intro hP
      apply hα
      intro j' hj'
      exact (act_uniform hj hj').mp hP
    have hQ : 0 ≤ Psi x₀ (j + 1) := by
      by_contra hQ; exact hne ⟨fun h => absurd h hP, fun h => absurd h hQ⟩
    rw [if_neg hα]
    rcases bit_eq_zero_or_one x.1 j with h | h <;> simp [h, hP, hQ]

lemma sum_ePos_act (c : GroupCtx x r D K) (c₀ : GroupCtx x₀ r D K) :
    ∑ j ∈ act x₀, ePos x j = eS x₀ (orient n r D x) := by
  classical
  rw [sum_congr rfl fun j hj => ePos_act c c₀ hj]
  have hsub := c₀.act_sub
  unfold eS
  by_cases hα : alphaP x₀
  · simp only [if_pos hα]
    rw [sum_bit_eq_card]
    congr 1
    ext j
    simp only [mem_filter, mem_inter, mem_orient]
    exact ⟨fun h => ⟨h.1, hsub h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  · simp only [if_neg hα]
    rw [sum_one_sub_bit_eq_card]
    congr 1
    ext j
    simp only [mem_filter, mem_sdiff, mem_orient]
    exact ⟨fun h => ⟨h.1, fun h' => h.2 h'.2⟩, fun h => ⟨h.1, fun h' => h.2 ⟨hsub h.1, h'⟩⟩⟩

lemma excW_eq (c : GroupCtx x r D K) (c₀ : GroupCtx x₀ r D K) :
    2 * excW x + (act x₀).card = n + 2 * eS x₀ (orient n r D x) := by
  have h := two_mul_excW_add_card_act c.bal c.nofix
  rw [c₀.act_eq c, sum_ePos_act c c₀] at h
  exact h

lemma excW_eq' (c : GroupCtx x r D K) (c₀ : GroupCtx x₀ r D K) :
    excW x = (n - (act x₀).card) / 2 + eS x₀ (orient n r D x) := by
  have := excW_eq c c₀; have := card_act_le x₀; omega

end exc

/-! ### Decoding a triple -/

/-- A triple: orientation set, left path, right path. -/
abbrev Triple (r : ℕ) := Finset ℕ × (Fin r → Step) × (Fin r → Step)

/-- The position word decoded from a triple. -/
noncomputable def decP (n r : ℕ) (D : ℕ → ℕ) (t : Triple r) (j : ℕ) : Bool := by
  classical exact
    if j < r then (stepAt t.2.1 j).2
    else if n - r ≤ j then (stepAt t.2.2 (n - 1 - j)).1
    else decide (D (j - r) = 2 ∨ (D (j - r) = 1 ∧ j ∈ t.1))

/-- The value word decoded from a triple. -/
noncomputable def decW (n r : ℕ) (D : ℕ → ℕ) (t : Triple r) (j : ℕ) : Bool := by
  classical exact
    if j < r then (stepAt t.2.2 j).2
    else if n - r ≤ j then (stepAt t.2.1 (n - 1 - j)).1
    else decide (D (j - r) = 2 ∨ (D (j - r) = 1 ∧ j ∉ t.1))

/-- The pair of words decoded from a triple. -/
noncomputable def dec (n r : ℕ) (D : ℕ → ℕ) (t : Triple r) : Word n :=
  (fun j => decP n r D t j, fun j => decW n r D t j)

/-- The triple of a pair of words. -/
noncomputable def encT (x : Word n) (r : ℕ) (D : ℕ → ℕ) : Triple r :=
  (orient n r D x, lam x r, rho x r)

lemma bget_fin (p : Fin n → Bool) (j : Fin n) : bget p j = p j := by
  unfold bget bit; simp only [j.isLt, dite_true]; cases p j <;> rfl

section dec

variable {r : ℕ} {D : ℕ → ℕ} {t : Triple r}

lemma bit_dec1 {j : ℕ} (hj : j < n) : bit (dec n r D t).1 j = (decP n r D t j).toNat := by
  simp [bit, hj, dec]

lemma bit_dec2 {j : ℕ} (hj : j < n) : bit (dec n r D t).2 j = (decW n r D t j).toNat := by
  simp [bit, hj, dec]

lemma bget_dec1 {j : ℕ} (hj : j < n) : bget (dec n r D t).1 j = decP n r D t j := by
  unfold bget; rw [bit_dec1 hj]; cases decP n r D t j <;> simp

lemma bget_dec2 {j : ℕ} (hj : j < n) : bget (dec n r D t).2 j = decW n r D t j := by
  unfold bget; rw [bit_dec2 hj]; cases decW n r D t j <;> simp

lemma lam_dec (hr : 2 * r ≤ n) : lam (dec n r D t) r = t.2.1 := by
  funext l
  have hl := l.isLt
  simp only [lam]
  rw [bget_dec2 (by omega), bget_dec1 (by omega)]
  unfold decW decP
  rw [if_neg (by omega), if_pos (by omega), if_pos hl, show n - 1 - (n - 1 - l) = l by omega]
  simp [stepAt, hl]

lemma rho_dec (hr : 2 * r ≤ n) : rho (dec n r D t) r = t.2.2 := by
  funext l
  have hl := l.isLt
  simp only [rho]
  rw [bget_dec1 (by omega), bget_dec2 (by omega)]
  unfold decW decP
  rw [if_neg (by omega), if_pos (by omega), if_pos hl, show n - 1 - (n - 1 - l) = l by omega]
  simp [stepAt, hl]

lemma bit_dec1_central {j : ℕ} (h1 : r ≤ j) (h2 : j < n - r) :
    bit (dec n r D t).1 j = if D (j - r) = 2 ∨ (D (j - r) = 1 ∧ j ∈ t.1) then 1 else 0 := by
  classical
  rw [bit_dec1 (by omega)]
  unfold decP
  rw [if_neg (by omega), if_neg (by omega)]
  split_ifs with h <;> simp [h]

lemma sv_dec {j : ℕ} (h1 : r ≤ j) (h2 : j < n - r) (hD : D (j - r) ≤ 2) :
    sv (dec n r D t) j = D (j - r) := by
  classical
  unfold sv
  rw [bit_dec1 (by omega), bit_dec2 (by omega)]
  unfold decP decW
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  generalize D (j - r) = d at hD ⊢
  interval_cases d <;> by_cases h : j ∈ t.1 <;> simp [h]

lemma orient_dec (hsub : t.1 ⊆ mixedSet n r D) : orient n r D (dec n r D t) = t.1 := by
  ext j
  rw [mem_orient]
  constructor
  · rintro ⟨hm, hb⟩
    obtain ⟨⟨h1, h2⟩, hD⟩ := mixedSet_le hm
    rw [bit_dec1_central h1 h2, hD] at hb
    by_contra hj
    simp [hj] at hb
  · intro hj
    obtain ⟨⟨h1, h2⟩, hD⟩ := mixedSet_le (hsub hj)
    refine ⟨hsub hj, ?_⟩
    rw [bit_dec1_central h1 h2, hD]
    simp [hj]

lemma central_dec (hD2 : ∀ l, D l ≤ 2) (hD0 : ∀ l, n - 2 * r ≤ l → D l = 0) :
    central (dec n r D t) r = D := by
  funext l
  unfold central
  split_ifs with h
  · rw [sv_dec (by omega) (by omega) (hD2 _), show r + l - r = l by omega]
  · exact (hD0 l (by omega)).symm

end dec

/-! ### The set of triples -/

open Classical in
/-- The triples of a group: `S ⊆ mixed`, two ballot paths ending at `a + M - #S` and `a + #S`. -/
noncomputable def Tset (n r : ℕ) (D : ℕ → ℕ) (a M : ℕ) : Finset (Triple r) :=
  ((mixedSet n r D).powerset ×ˢ (univ ×ˢ univ)).filter fun t =>
    Nonneg t.2.1 ∧ height t.2.1 r = ((a + M - t.1.card : ℕ) : ℤ) ∧
      Nonneg t.2.2 ∧ height t.2.2 r = ((a + t.1.card : ℕ) : ℤ)

lemma mem_Tset {r : ℕ} {D : ℕ → ℕ} {a M : ℕ} {t : Triple r} :
    t ∈ Tset n r D a M ↔ t.1 ⊆ mixedSet n r D ∧ Nonneg t.2.1 ∧
      height t.2.1 r = ((a + M - t.1.card : ℕ) : ℤ) ∧ Nonneg t.2.2 ∧
      height t.2.2 r = ((a + t.1.card : ℕ) : ℤ) := by
  classical
  simp [Tset]

section bij

variable {x x₀ : Word n} {r : ℕ} {D : ℕ → ℕ} {K : ℤ} {a : ℕ}

lemma encT_mem (c : GroupCtx x r D K) (ha : (2 * a : ℤ) = K - (mixedSet n r D).card) :
    encT x r D ∈ Tset n r D a (mixedSet n r D).card := by
  have hr := c.two_r
  have h1 := c.balance
  have h2 := c.hK
  have h3 : (orient n r D x).card ≤ (mixedSet n r D).card := card_le_card (orient_subset x)
  rw [mem_Tset]
  refine ⟨orient_subset x, (nonneg_lam_iff x (by omega)).mpr fun i hi => c.dyck i (by omega),
    ?_, (nonneg_rho_iff x (by omega)).mpr fun i hi => dyckAt'_of_dyck x c.bal c.dyck (by omega),
    ?_⟩
  · simp only [encT]
    rw [height_lam x (by omega) le_rfl]
    push_cast [show (orient n r D x).card ≤ a + (mixedSet n r D).card by omega]
    linarith
  · simp only [encT]
    rw [height_rho x (by omega) le_rfl]
    push_cast
    linarith

lemma dec_encT (c : GroupCtx x r D K) : dec n r D (encT x r D) = x := by
  have hr := c.two_r
  have hP : ∀ j : Fin n, decP n r D (encT x r D) j = x.1 j := by
    intro j
    have hj := j.isLt
    rw [← bget_fin x.1 j]
    unfold decP
    split_ifs with h1 h2
    · simp only [encT]; rw [stepAt_lam x h1]
    · simp only [encT]; rw [stepAt_rho x (by omega), show n - 1 - (n - 1 - j) = j by omega]
    · have hs := c.D_eq (j := j) (by omega) (by omega)
      have b1 := bit_le_one x.1 j
      have b2 := bit_le_one x.2 j
      simp only [encT, mem_orient, mixedSet, mem_filter, mem_Ico, bget]
      rw [hs]
      unfold sv at hs ⊢
      rcases bit_eq_zero_or_one x.1 j with h | h <;> rcases bit_eq_zero_or_one x.2 j with h' | h' <;>
        simp [h, h'] <;> omega
  have hW : ∀ j : Fin n, decW n r D (encT x r D) j = x.2 j := by
    intro j
    have hj := j.isLt
    rw [← bget_fin x.2 j]
    unfold decW
    split_ifs with h1 h2
    · simp only [encT]; rw [stepAt_rho x h1]
    · simp only [encT]; rw [stepAt_lam x (by omega), show n - 1 - (n - 1 - j) = j by omega]
    · have hs := c.D_eq (j := j) (by omega) (by omega)
      simp only [encT, mem_orient, mixedSet, mem_filter, mem_Ico, bget]
      rw [hs]
      unfold sv at hs ⊢
      rcases bit_eq_zero_or_one x.1 j with h | h <;> rcases bit_eq_zero_or_one x.2 j with h' | h' <;>
        simp [h, h'] <;> omega
  exact Prod.ext (funext hP) (funext hW)

lemma encT_dec {M : ℕ} {t : Triple r} (hr : 2 * r ≤ n) (ht : t ∈ Tset n r D a M) :
    encT (dec n r D t) r D = t := by
  have hsub := (mem_Tset.mp ht).1
  simp only [encT]
  rw [orient_dec hsub, lam_dec hr, rho_dec hr]

/-- The decoded word of a triple of a group belongs to the group. -/
lemma dec_ctx (c₀ : GroupCtx x₀ r D K) (ha : (2 * a : ℤ) = K - (mixedSet n r D).card)
    {t : Triple r} (ht : t ∈ Tset n r D a (mixedSet n r D).card) :
    GroupCtx (dec n r D t) r D K := by
  set y := dec n r D t with hy
  set M := (mixedSet n r D).card with hM
  have hr := c₀.two_r
  obtain ⟨hsub, hnl, hhl, hnr, hhr⟩ := mem_Tset.mp ht
  have hS : t.1.card ≤ M := card_le_card hsub
  have hl : lam y r = t.2.1 := lam_dec hr
  have hρ : rho y r = t.2.2 := rho_dec hr
  have hH : Hh y r = ((a + M - t.1.card : ℕ) : ℤ) := by
    rw [← height_lam y (by omega) le_rfl, hl, hhl]
  have hJ : Jh y r = ((a + t.1.card : ℕ) : ℤ) := by
    rw [← height_rho y (by omega) le_rfl, hρ, hhr]
  have hD : central y r = D := central_dec c₀.D_le fun l h => c₀.D_zero h
  have hK : Hh y r + Jh y r = K := by
    rw [hH, hJ]; push_cast [show t.1.card ≤ a + M by omega]; linarith
  have hb : Balanced y := by
    classical
    have h1 := cnt_diff_eq y hr
    rw [sum_bit_sub_eq, filter_mixed hD, filter_mixed' hD, hH, hJ] at h1
    have ho : ((mixedSet n r D).filter fun j => bit y.1 j = 1) = t.1 := by
      rw [← orient_dec (D := D) hsub]; ext j; rw [mem_filter, mem_orient]
    rw [ho] at h1
    push_cast [show t.1.card ≤ a + M by omega] at h1
    unfold Balanced
    omega
  have hs : ∀ j, r ≤ j → j < n - r → sv y j = sv x₀ j := fun j h1 h2 => by
    rw [← c₀.D_eq h1 h2]
    have := sv_dec (t := t) h1 h2 (c₀.D_le (j - r))
    rw [← hy] at this
    exact this
  have hK' : Hh y r + Jh y r = Hh x₀ r + Jh x₀ r := by rw [hK, c₀.hK]
  have hPhi : ∀ i, r ≤ i → i ≤ n - r → Phi y i = Phi x₀ i := fun i h1 h2 =>
    Phi_agree hb c₀.bal hr hK' hs h1 h2
  have hPsi : ∀ i, r ≤ i → i ≤ n - r → Psi y i = Psi x₀ i := fun i h1 h2 =>
    Psi_agree hb c₀.bal hr hK' hs h1 h2
  obtain ⟨a1, a2, a3, a4⟩ := c₀.bounds'
  -- central Dyck conditions
  have hcen : ∀ i, r ≤ i → 2 * i + 2 ≤ n → DyckAt y i ∧ DyckAt' y i := by
    intro i h1 h2
    have hnc := c₀.not_cut' (i := i + 1) (by omega) (by omega)
    rw [← hPhi (i + 1) (by omega) (by omega), ← hPsi (n - (i + 1)) (by omega) (by omega)] at hnc
    have s1 := slack_ge_Phi y hb h2
    have s2 := slack_ge_Psi y hb h2
    unfold DyckAt DyckAt'
    rcases not_and_or.mp hnc with h | h <;> constructor <;> omega
  have hdy : Dyck y := by
    intro i hi
    by_cases h1 : i < r
    · exact (nonneg_lam_iff y (by omega)).mp (hl ▸ hnl) i h1
    by_cases h2 : n - r ≤ i
    · rw [dyckAt_iff_dyckAt' y hb hi]
      exact (nonneg_rho_iff y (by omega)).mp (hρ ▸ hnr) (n - 1 - i) (by omega)
    by_cases h3 : 2 * i + 2 ≤ n
    · exact (hcen i (by omega) h3).1
    by_cases h4 : n = 2 * i + 1
    · rw [dyckAt_middle y hb h4, hPhi i (by omega) (by omega)]
      exact (dyckAt_middle x₀ c₀.bal h4).mp (c₀.dyck i hi)
    · rw [dyckAt_iff_dyckAt' y hb hi]
      exact (hcen (n - 1 - i) (by omega) (by omega)).2
  have hnf : NoFix y := by
    intro j hj
    by_cases h1 : j < r
    · have p1 := Phi_mono y (show j + 1 ≤ r by omega)
      have p2 := Psi_anti y (show j + 1 ≤ r by omega)
      have q1 := Phi_succ y j
      have q2 := Psi_succ y j
      rw [hPhi r le_rfl (by omega)] at p1
      rw [hPsi r le_rfl (by omega)] at p2
      have := sv_le_two y j
      constructor
      · rintro ⟨b1, b2, b3⟩
        have : sv y j = 2 := (sv_eq_two_iff y j).mpr ⟨b1, b2⟩
        rw [this] at q1; push_cast at q1; linarith
      · rintro ⟨b1, b2, b3⟩
        have : sv y j = 0 := (sv_eq_zero_iff y j).mpr ⟨b1, b2⟩
        rw [this] at q2; push_cast at q2; linarith
    by_cases h2 : n - r ≤ j
    · have p1 := Phi_mono y h2
      have p2 := Psi_anti y h2
      rw [hPhi (n - r) (by omega) le_rfl] at p1
      rw [hPsi (n - r) (by omega) le_rfl] at p2
      constructor
      · rintro ⟨-, -, b3⟩; linarith
      · rintro ⟨-, -, b3⟩; linarith
    · have hf := c₀.nofix j hj
      have e := hs j (by omega) (by omega)
      rw [hPhi j (by omega) (by omega), hPsi j (by omega) (by omega)]
      constructor
      · rintro ⟨b1, b2, b3⟩
        have : sv x₀ j = 2 := e ▸ (sv_eq_two_iff y j).mpr ⟨b1, b2⟩
        exact hf.1 ⟨((sv_eq_two_iff x₀ j).mp this).1, ((sv_eq_two_iff x₀ j).mp this).2, b3⟩
      · rintro ⟨b1, b2, b3⟩
        have : sv x₀ j = 0 := e ▸ (sv_eq_zero_iff y j).mpr ⟨b1, b2⟩
        exact hf.2 ⟨((sv_eq_zero_iff x₀ j).mp this).1, ((sv_eq_zero_iff x₀ j).mp this).2, b3⟩
  have hrr : rr y = r := by
    refine rr_eq_iff c₀.r_le ?_ fun i h1 h2 => ?_
    · rw [hPhi r le_rfl (by omega), hPsi (n - r) (by omega) le_rfl]; exact ⟨a1, a4⟩
    · rw [hPhi i (by omega) (by omega), hPsi (n - i) (by omega) (by omega)]
      exact c₀.not_cut' h1 h2
  exact ⟨mem_goodWords.mpr ⟨hb, hdy, hnf⟩, hrr, hD, hK⟩

end bij

/-! ### The group polynomial -/

lemma sum_Tset {r : ℕ} {D : ℕ → ℕ} {a M : ℕ} (g : Finset ℕ → ℚ[X]) :
    ∑ t ∈ Tset n r D a M, g t.1
      = ∑ S ∈ (mixedSet n r D).powerset,
          ((bal r (a + M - S.card) * bal r (a + S.card) : ℕ) : ℚ[X]) * g S := by
  classical
  rw [Tset, sum_filter, sum_product]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_filter]
  dsimp only
  rw [sum_const, nsmul_eq_mul]
  congr 2
  rw [← card_ballotSet, ← card_ballotSet, ← card_product]
  congr 1
  ext p
  simp [ballotSet, and_assoc]

open Classical in
theorem group_sum_eq {x₀ : Word n} {r : ℕ} {D : ℕ → ℕ} {K : ℤ} (c₀ : GroupCtx x₀ r D K) {a : ℕ}
    (ha : (2 * a : ℤ) = K - (mixedSet n r D).card) :
    ∑ x ∈ (goodWords n).filter (fun x => key x = (r, D, K)), (X : ℚ[X]) ^ excW x
      = X ^ ((n - (act x₀).card) / 2) * binPoly (act x₀).card
          (forgetN ((mixedSet n r D).card - (act x₀).card)
            (ballotWeight r a (mixedSet n r D).card)) := by
  classical
  set M := (mixedSet n r D).card with hM
  set L := (act x₀).card with hL
  have hr := c₀.two_r
  have hsub := c₀.act_sub
  rw [sum_nbij' (fun x => encT x r D) (dec n r D)
    (t := Tset n r D a M) (g := fun t => X ^ ((n - L) / 2) * X ^ eS x₀ t.1)
    (fun x hx => encT_mem (GroupCtx.of_key (mem_filter.mp hx).1 (mem_filter.mp hx).2) ha)
    (fun t ht => mem_filter.mpr ⟨(dec_ctx c₀ ha ht).good, (dec_ctx c₀ ha ht).key_eq⟩)
    (fun x hx => dec_encT (GroupCtx.of_key (mem_filter.mp hx).1 (mem_filter.mp hx).2))
    (fun t ht => encT_dec hr ht)
    (fun x hx => by
      rw [excW_eq' (GroupCtx.of_key (mem_filter.mp hx).1 (mem_filter.mp hx).2) c₀, pow_add]
      rfl)]
  rw [sum_Tset (fun S => X ^ ((n - L) / 2) * X ^ eS x₀ S)]
  have hw : ∀ S ∈ (mixedSet n r D).powerset,
      ((bal r (a + M - S.card) * bal r (a + S.card) : ℕ) : ℚ[X])
        = C (ballotWeight r a M S.card) := by
    intro S _
    rw [ballotWeight, ← Nat.cast_mul, C_eq_natCast]
  rw [sum_congr rfl fun S hS => by rw [hw S hS]]
  have hcomm : ∀ S : Finset ℕ, C (ballotWeight r a M S.card) * (X ^ ((n - L) / 2) * X ^ eS x₀ S)
      = X ^ ((n - L) / 2) * (X ^ eS x₀ S * C (ballotWeight r a M S.card)) := fun S => by ring
  simp only [hcomm]
  rw [← mul_sum]
  congr 1
  rw [← sum_powerset_eq_binPoly (mixedSet n r D) (act x₀) hsub]
  unfold eS
  by_cases hα : alphaP x₀
  · simp only [if_pos hα]
  · simp only [if_neg hα]
    refine sum_nbij' (fun U => mixedSet n r D \ U) (fun U => mixedSet n r D \ U)
      (fun U _ => mem_powerset.mpr sdiff_subset) (fun U _ => mem_powerset.mpr sdiff_subset)
      (fun U hU => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hU))
      (fun U hU => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hU)) fun U hU => ?_
    have hU := mem_powerset.mp hU
    have e1 : act x₀ \ U = act x₀ ∩ (mixedSet n r D \ U) := by
      ext j; simp only [mem_sdiff, mem_inter]
      exact ⟨fun h => ⟨h.1, hsub h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    have e2 : (mixedSet n r D \ U).card = M - U.card := card_sdiff_of_subset hU
    have hUM : U.card ≤ M := card_le_card hU
    rw [e1, e2, ballotWeight_symm hUM]

open Classical in
theorem group_gammaNonneg {x₀ : Word n} (hx₀ : x₀ ∈ goodWords n) :
    GammaNonneg n (∑ x ∈ (goodWords n).filter (fun x => key x = key x₀), (X : ℚ[X]) ^ excW x) := by
  set r := rr x₀
  set D := central x₀ r
  set K := Hh x₀ r + Jh x₀ r
  have c₀ : GroupCtx x₀ r D K := ⟨hx₀, rfl, rfl, rfl⟩
  obtain ⟨a, ha⟩ := c₀.exists_a
  have hkey : key x₀ = (r, D, K) := c₀.key_eq
  rw [hkey, group_sum_eq c₀ ha]
  set M := (mixedSet n r D).card
  set L := (act x₀).card
  have hLM : L ≤ M := card_le_card c₀.act_sub
  have hpar := excW_eq c₀ c₀
  have hLn := card_act_le x₀
  have hcone : Cone (L + (M - L)) 0 (ballotWeight r a M) := by
    rw [show L + (M - L) = M by omega]; exact Cone.ballotWeight r a M
  have := (Cone.forgetN hcone).gammaNonneg.X_pow_mul ((n - L) / 2)
  rwa [show L + 2 * ((n - L) / 2) = n by omega] at this

end FtzGamma
end

-- ===== from ftz123/FtzGamma/Main.lean =====
section
/-!
# Proof of Conjecture 5.11 of Fu–Tang–Han–Zeng

The encodings of the 123-avoiding derangements split into groups (fibres of `key`); every
group polynomial is γ-positive with centre `n/2` (`group_gammaNonneg`), hence so is `G n`.
For even `n ≥ 2`, the group of the decreasing permutation (the pair of constant words `B…B`)
contributes `C_{n/2}² X^{n/2}`, so the central γ-coefficient is positive. Finally the γ-coefficients
of a polynomial with integer coefficients are integers (`gamma_int`).
-/

namespace FtzGamma

open Finset Polynomial

/-! ### The constant pair of words -/

/-- The pair of constant words `B…B`: the encoding of the decreasing permutation. -/
def constB (n : ℕ) : Word n := (fun _ => false, fun _ => false)

lemma bit_false (n j : ℕ) : bit (fun _ : Fin n => false) j = 0 := by
  unfold bit; split_ifs <;> rfl

lemma cnt_false (n a b : ℕ) : cnt (fun _ : Fin n => false) a b = 0 :=
  sum_eq_zero fun j _ => bit_false n j

lemma Phi_constB (n i : ℕ) : Phi (constB n) i = 0 := by
  simp [Phi, kA, constB, cnt_false]

lemma constB_mem {n : ℕ} (hn : Even n) : constB n ∈ goodWords n := by
  refine mem_goodWords.mpr ⟨?_, ?_, ?_⟩
  · simp [Balanced, constB, cnt_false]
  · intro i _
    simp [DyckAt, constB, cnt_false]
  · intro j _
    refine ⟨fun h => by simp [constB, bit_false] at h, fun h => ?_⟩
    obtain ⟨-, -, h⟩ := h
    rw [Psi, Phi_constB] at h
    obtain ⟨k, rfl⟩ := hn
    omega

lemma rr_constB {n : ℕ} : rr (constB n) = n / 2 := by
  refine rr_eq_iff le_rfl ⟨by rw [Phi_constB], ?_⟩ fun i h1 h2 => absurd h2 (by omega)
  rw [Psi, Phi_constB]
  omega

lemma Hh_constB (n i : ℕ) : Hh (constB n) i = 0 := by simp [Hh, constB, cnt_false]

lemma Jh_constB (n i : ℕ) : Jh (constB n) i = 0 := by simp [Jh, constB, cnt_false]

open Classical in
/-- The group of the constant words contributes `C_{n/2}² X^{n/2}`. -/
lemma group_constB {n : ℕ} (hn : Even n) :
    ∑ x ∈ (goodWords n).filter (fun x => key x = key (constB n)), (X : ℚ[X]) ^ excW x
      = X ^ (n / 2) * C ((bal (n / 2) 0 : ℚ) * bal (n / 2) 0) := by
  set D := central (constB n) (n / 2)
  have c₀ : GroupCtx (constB n) (n / 2) D 0 :=
    ⟨constB_mem hn, rr_constB, rfl, by simp [Hh_constB, Jh_constB]⟩
  have hM : (mixedSet n (n / 2) D).card = 0 := by
    have : n - n / 2 = n / 2 := by obtain ⟨k, rfl⟩ := hn; omega
    rw [card_eq_zero]; ext j; simp only [mixedSet, mem_filter, mem_Ico, notMem_empty, iff_false]
    omega
  have hL : (act (constB n)).card = 0 := by
    have := card_le_card c₀.act_sub; omega
  have ha : (2 * (0 : ℕ) : ℤ) = 0 - (mixedSet n (n / 2) D).card := by rw [hM]; simp
  rw [c₀.key_eq, group_sum_eq c₀ ha, hM, hL]
  simp [binPoly, forgetN_zero, ballotWeight]

lemma bal_zero_pos (r : ℕ) : 0 < bal r 0 := by
  induction r with
  | zero => simp [bal]
  | succ r ih => simp only [bal]; omega

/-! ### γ-positivity of `G n` -/

theorem exists_gamma_rat (n : ℕ) :
    ∃ γ : ℕ → ℚ, (∀ j, 0 ≤ γ j) ∧ (G n).map (Int.castRingHom ℚ) = gammaPoly n γ ∧
      (Even n → 0 < γ (n / 2)) := by
  classical
  have hsplit : (G n).map (Int.castRingHom ℚ) = ∑ k ∈ (goodWords n).image key,
      ∑ x ∈ (goodWords n).filter (fun x => key x = k), (X : ℚ[X]) ^ excW x := by
    rw [map_G_eq, sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem key hx)]
  have hgrp : ∀ k ∈ (goodWords n).image key,
      GammaNonneg n (∑ x ∈ (goodWords n).filter (fun x => key x = k), (X : ℚ[X]) ^ excW x) := by
    intro k hk
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.mp hk
    exact group_gammaNonneg hx₀
  by_cases hn : Even n
  · have hmem : key (constB n) ∈ (goodWords n).image key := mem_image_of_mem key (constB_mem hn)
    rw [← add_sum_erase _ _ hmem, group_constB hn] at hsplit
    obtain ⟨γ, hγ, hR⟩ := GammaNonneg.sum _ _ fun k hk => hgrp k (mem_of_mem_erase hk)
    set c : ℚ := (bal (n / 2) 0 : ℚ) * bal (n / 2) 0
    have hc : 0 < c := by have := bal_zero_pos (n / 2); positivity
    refine ⟨γ + fun j => if j = n / 2 then c else 0, fun j => ?_, ?_, ?_⟩
    · have := hγ j
      show 0 ≤ γ j + (if j = n / 2 then c else 0)
      split_ifs <;> linarith
    · rw [hsplit, hR, gammaPoly_add, add_comm (gammaPoly n γ)]
      congr 1
      rw [gammaPoly]
      simp only [apply_ite C, C_0, ite_mul, zero_mul]
      rw [sum_ite_eq' (range (n / 2 + 1)) (n / 2), if_pos (by simp)]
      obtain ⟨k, rfl⟩ := hn
      rw [show k + k - 2 * ((k + k) / 2) = 0 by omega, pow_zero, mul_one, mul_comm]
    · intro _
      show 0 < γ (n / 2) + (if n / 2 = n / 2 then c else 0)
      rw [if_pos rfl]
      linarith [hγ (n / 2)]
  · rw [hsplit]
    obtain ⟨γ, hγ, hR⟩ := GammaNonneg.sum _ _ hgrp
    exact ⟨γ, hγ, hR, fun h => absurd h hn⟩

/-! ### Integrality of the γ-coefficients -/

lemma coeff_gammaPoly (n : ℕ) (γ : ℕ → ℚ) {j : ℕ} (hj : j ≤ n / 2) :
    (gammaPoly n γ).coeff j = ∑ i ∈ range (j + 1), γ i * ((n - 2 * i).choose (j - i) : ℚ) := by
  rw [gammaPoly, finsetSum_coeff]
  have : ∀ i, (C (γ i) * X ^ i * (1 + X) ^ (n - 2 * i)).coeff j
      = if i ≤ j then γ i * ((n - 2 * i).choose (j - i) : ℚ) else 0 := by
    intro i
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_one_add_X_pow]
    split_ifs <;> simp
  simp only [this]
  rw [← sum_filter]
  congr 1
  ext i; simp only [mem_filter, mem_range]; omega

lemma gamma_int (n : ℕ) (P : ℤ[X]) (γ : ℕ → ℚ) (h : P.map (Int.castRingHom ℚ) = gammaPoly n γ) :
    ∀ j ≤ n / 2, ∃ z : ℤ, γ j = z := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    choose! z hz using fun i (hi : i < j) => ih i hi (by omega)
    have hc := congrArg (fun Q => Q.coeff j) h
    simp only [coeff_map, eq_intCast] at hc
    rw [coeff_gammaPoly n γ hj, sum_range_succ, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, mul_one] at hc
    refine ⟨P.coeff j - ∑ i ∈ range j, z i * ((n - 2 * i).choose (j - i) : ℤ), ?_⟩
    push_cast
    rw [hc, sum_congr rfl fun i hi => by rw [hz i (mem_range.mp hi)]]
    ring

/-! ### The conjecture -/

theorem main : Conjecture := by
  intro n
  obtain ⟨γ, hγ, hG, hpos⟩ := exists_gamma_rat n
  have hint := gamma_int n (G n) γ hG
  let γN : ℕ → ℕ := fun j => ⌊γ j⌋.toNat
  have hγN : ∀ j ≤ n / 2, (γN j : ℚ) = γ j := by
    intro j hj
    obtain ⟨z, hz⟩ := hint j hj
    have hz0 : 0 ≤ z := by have := hγ j; rw [hz] at this; exact_mod_cast this
    simp only [γN, hz, Int.floor_intCast]
    have := Int.toNat_of_nonneg hz0
    exact_mod_cast this
  refine ⟨γN, ?_, fun he _ => ?_⟩
  · apply map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
    rw [hG, gammaPoly, Polynomial.map_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n / 2 := by simpa [Nat.lt_succ_iff] using hj
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
      map_X, Polynomial.map_intCast, Polynomial.map_natCast]
    rw [← hγN j hj', ← C_eq_natCast]
  · have h1 := hpos he
    rw [← hγN (n / 2) le_rfl] at h1
    exact_mod_cast h1

end FtzGamma
end




/-! ## Bridge to the Prove2Me statement (new in this port) -/

theorem ftz_G_eq (n : ℕ) : Prove2MeFtzGamma.G n = FtzGamma.G n := rfl

theorem solution : Prove2MeFtzGamma.Conjecture := by
  intro n
  obtain ⟨γ, h1, h2⟩ := FtzGamma.main n
  exact ⟨γ, by rw [ftz_G_eq]; exact h1, h2⟩
