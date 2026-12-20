import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# The dyadic intervals of Section 3

On the left half we use `[1,1]` and, for `i ≥ 1` with `h = 2^{i-1}`, the two halves
`[2h, 3h-1]`, `[3h, 4h-1]` of the dyadic block `[2^i, 2^{i+1}-1]`; on the right half their
reflections `x ↦ N+1-x`.  We keep the intervals `K = [p,q]` whose enlargement
`K* = [2p-q, 2q-p]` lies in `[1,N]`.  They cover `[1,N]` (`family_cover`), there are
`O(log N)` of them (`card_family`), and every integer lies in at most `24` enlargements
(`family_overlap`).
-/

namespace Erdos866PairwiseSums

open Finset

/-- Left intervals. -/
def leftIv (i : ℕ) (b : Bool) : ℤ × ℤ :=
  if i = 0 then (1, 1) else
    if b then (3 * 2 ^ (i - 1), 4 * 2 ^ (i - 1) - 1) else (2 * 2 ^ (i - 1), 3 * 2 ^ (i - 1) - 1)

/-- Reflected (right) intervals. -/
def rightIv (N : ℕ) (i : ℕ) (b : Bool) : ℤ × ℤ :=
  ((N : ℤ) + 1 - (leftIv i b).2, (N : ℤ) + 1 - (leftIv i b).1)

def ivOf (N : ℕ) (t : ℕ × Bool × Bool) : ℤ × ℤ :=
  if t.2.2 then rightIv N t.1 t.2.1 else leftIv t.1 t.2.1

/-- `y ∈ K* = [2p-q, 2q-p]`. -/
def InStar (K : ℤ × ℤ) (y : ℤ) : Prop := 2 * K.1 - K.2 ≤ y ∧ y ≤ 2 * K.2 - K.1

instance (K : ℤ × ℤ) (y : ℤ) : Decidable (InStar K y) := by unfold InStar; infer_instance

/-- The family of intervals with enlargement inside `[1,N]`. -/
def family (N : ℕ) : Finset (ℤ × ℤ) :=
  ((range (Nat.log 2 N + 2) ×ˢ (univ : Finset Bool) ×ˢ (univ : Finset Bool)).image (ivOf N)).filter
    (fun K => 1 ≤ 2 * K.1 - K.2 ∧ 2 * K.2 - K.1 ≤ N ∧ K.1 ≤ K.2)

lemma mem_family_good {N : ℕ} {K : ℤ × ℤ} (hK : K ∈ family N) :
    1 ≤ 2 * K.1 - K.2 ∧ 2 * K.2 - K.1 ≤ N ∧ K.1 ≤ K.2 := (mem_filter.1 hK).2

lemma card_family (N : ℕ) : (family N).card ≤ 4 * (Nat.log 2 N + 2) := by
  unfold family
  refine (card_filter_le _ _).trans ((card_image_le).trans ?_)
  simp [card_product]
  omega

lemma pow_pred_cast (i : ℕ) (hi : i ≠ 0) : ((2 : ℤ) ^ i) = 2 * 2 ^ (i - 1) := by
  rw [← pow_succ']; congr 1; omega

lemma family_cover (N : ℕ) {e : ℤ} (h1 : 1 ≤ e) (h2 : e ≤ N) :
    ∃ K ∈ family N, K.1 ≤ e ∧ e ≤ K.2 := by
  -- reduce to the left half
  have main : ∀ e' : ℤ, 1 ≤ e' → 2 * e' ≤ N + 1 →
      ∃ i b, i < Nat.log 2 N + 2 ∧ (leftIv i b).1 ≤ e' ∧ e' ≤ (leftIv i b).2 ∧
        1 ≤ 2 * (leftIv i b).1 - (leftIv i b).2 ∧ 2 * (leftIv i b).2 - (leftIv i b).1 ≤ N ∧
        (leftIv i b).1 ≤ (leftIv i b).2 := by
    intro e' h1' h2'
    by_cases he1 : e' = 1
    · refine ⟨0, true, by omega, ?_⟩
      simp [leftIv, he1]
      omega
    · set n := e'.toNat with hn
      have hn0 : n ≠ 0 := by omega
      set i := Nat.log 2 n with hi
      have hlo := Nat.pow_log_le_self 2 hn0
      have hhi := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      rw [← hi] at hlo hhi
      have hi0 : i ≠ 0 := by
        intro h0
        rw [h0] at hhi
        omega
      have hiN : i ≤ Nat.log 2 N := Nat.log_mono_right (by omega)
      have hlo' : ((2 ^ i : ℕ) : ℤ) ≤ e' := by
        have : ((2 ^ i : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hlo
        omega
      have hhi' : e' < ((2 ^ i.succ : ℕ) : ℤ) := by
        have : (n : ℤ) < ((2 ^ i.succ : ℕ) : ℤ) := by exact_mod_cast hhi
        omega
      push_cast at hlo' hhi'
      rw [pow_succ, pow_pred_cast i hi0] at hhi'
      rw [pow_pred_cast i hi0] at hlo'
      set h : ℤ := 2 ^ (i - 1) with hh
      have hpos : 0 < h := by positivity
      by_cases hc : e' < 3 * h
      · refine ⟨i, false, by omega, ?_⟩
        simp only [leftIv, hi0, ite_false, Bool.false_eq_true]
        omega
      · refine ⟨i, true, by omega, ?_⟩
        simp only [leftIv, hi0, ite_false, ite_true]
        omega
  by_cases hl : 2 * e ≤ N + 1
  · obtain ⟨i, b, hi, hK⟩ := main e h1 hl
    refine ⟨leftIv i b, ?_, hK.1, hK.2.1⟩
    unfold family
    rw [mem_filter, mem_image]
    exact ⟨⟨(i, b, false), by simp [hi], by simp [ivOf]⟩, hK.2.2⟩
  · obtain ⟨i, b, hi, hK⟩ := main (N + 1 - e) (by omega) (by omega)
    refine ⟨rightIv N i b, ?_, ?_, ?_⟩
    · unfold family
      rw [mem_filter, mem_image]
      refine ⟨⟨(i, b, true), by simp [hi], by simp [ivOf]⟩, ?_⟩
      simp only [rightIv]
      omega
    · simp only [rightIv]; omega
    · simp only [rightIv]; omega

lemma left_level {i : ℕ} {b : Bool} {y : ℤ} (hy : InStar (leftIv i b) y) :
    i ≤ Nat.log 2 y.toNat + 1 ∧ Nat.log 2 y.toNat ≤ i + 1 := by
  unfold InStar at hy
  by_cases hi0 : i = 0
  · simp [leftIv, hi0] at hy
    have : y = 1 := by omega
    subst this
    simp [hi0]
  · have hh : ((2 ^ (i - 1) : ℕ) : ℤ) < y ∧ y < ((2 ^ (i - 1) : ℕ) : ℤ) * 8 := by
      push_cast
      have hpos : (0 : ℤ) < 2 ^ (i - 1) := by positivity
      cases b <;> simp only [leftIv, hi0, ite_false, ite_true, Bool.false_eq_true] at hy <;> omega
    set n := y.toNat
    have hn1 : 2 ^ (i - 1) < n := by
      have : ((2 ^ (i - 1) : ℕ) : ℤ) < (n : ℤ) := by omega
      exact_mod_cast this
    have hn2 : n < 2 ^ (i + 2) := by
      have : (n : ℤ) < ((2 ^ (i + 2) : ℕ) : ℤ) := by
        have h8 : ((2 ^ (i + 2) : ℕ) : ℤ) = ((2 ^ (i - 1) : ℕ) : ℤ) * 8 := by
          push_cast
          rw [show i + 2 = (i - 1) + 3 by omega, pow_add]; norm_num
        omega
      exact_mod_cast this
    have l1 := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hn1.le
    have l2 := Nat.log_lt_of_lt_pow (by omega) hn2
    omega

lemma family_overlap (N : ℕ) (y : ℤ) : ((family N).filter (fun K => InStar K y)).card ≤ 24 := by
  set l1 := Nat.log 2 y.toNat
  set l2 := Nat.log 2 ((N : ℤ) + 1 - y).toNat
  set W : Finset ℕ := Icc (l1 - 1) (l1 + 1) ∪ Icc (l2 - 1) (l2 + 1)
  have hW : W.card ≤ 6 := by
    refine (card_union_le _ _).trans ?_
    simp only [Nat.card_Icc]
    omega
  have hsub : (family N).filter (fun K => InStar K y) ⊆
      (W ×ˢ (univ : Finset Bool) ×ˢ (univ : Finset Bool)).image (ivOf N) := by
    intro K hK
    rw [mem_filter] at hK
    obtain ⟨hKf, hst⟩ := hK
    unfold family at hKf
    rw [mem_filter, mem_image] at hKf
    obtain ⟨⟨⟨i, b, side⟩, -, rfl⟩, -⟩ := hKf
    rw [mem_image]
    refine ⟨(i, b, side), ?_, rfl⟩
    simp only [mem_product, mem_univ, and_true, W, mem_union, mem_Icc]
    cases side
    · have := left_level (i := i) (b := b) (y := y) (by simpa [ivOf] using hst)
      left; omega
    · have hst' : InStar (leftIv i b) ((N : ℤ) + 1 - y) := by
        simp only [ivOf, ite_true, rightIv, InStar] at hst
        unfold InStar
        omega
      have := left_level hst'
      right; omega
  refine (card_le_card hsub).trans ((card_image_le).trans ?_)
  simp [card_product]
  omega

end Erdos866PairwiseSums
