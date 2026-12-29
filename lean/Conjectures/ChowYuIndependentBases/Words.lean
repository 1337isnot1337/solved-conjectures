import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Chow–Yu in independent bases: counting sparse words (`DIGITS.md` §5)

`DIGITS.md` §5 bounds the number of base-`q` words with few marked internal pairs:
"The number of words of length `t` with at most `ε t` marked internal pairs is at most
`q ∑_{j ≤ ε t} binom(t-1, j) q^j`.  Indeed after the first digit only a marked pair can require
another free digit."

Here a word of length `t + 1` is `w : Fin (t + 1) → Fin q`, and the internal pair at `i < t` is
marked if `(w_i, w_{i+1})` is neither `(0, 0)` nor `(q-1, q-1)`.

* `card_sparse_words_le`: the number of words of length `t + 1` with at most `J` marked internal
  pairs is at most `q ∑_{j ≤ J} binom(t, j) q^j`.
-/

namespace ChowYuIndependentBases

open Finset

/-- The set of marked internal pairs of a word. -/
def markedPairs {q t : ℕ} (w : Fin (t + 1) → Fin q) : Finset (Fin t) :=
  univ.filter fun i => ¬ ((w i.castSucc).val = 0 ∧ (w i.succ).val = 0) ∧
    ¬ ((w i.castSucc).val = q - 1 ∧ (w i.succ).val = q - 1)

/-- At an unmarked pair the next letter repeats the previous one. -/
lemma succ_eq_of_not_marked {q t : ℕ} (w : Fin (t + 1) → Fin q) (i : Fin t)
    (hi : i ∉ markedPairs w) : w i.succ = w i.castSucc := by
  simp only [markedPairs, mem_filter, mem_univ, true_and] at hi
  apply Fin.ext
  by_contra hne
  apply hi
  constructor <;> rintro ⟨h1, h2⟩ <;> omega

/-- For a fixed set `S` of marked pairs, a word is determined by its first letter and its
letters just after the marked pairs. -/
lemma card_fiber_le {q t : ℕ} (S : Finset (Fin t)) :
    (univ.filter fun w : Fin (t + 1) → Fin q => markedPairs w = S).card ≤ q * q ^ S.card := by
  classical
  let φ : (Fin (t + 1) → Fin q) → Fin q × (S → Fin q) := fun w => (w 0, fun i => w i.1.succ)
  have hinj : Set.InjOn φ (univ.filter fun w : Fin (t + 1) → Fin q => markedPairs w = S) := by
    intro w hw w' hw' h
    simp only [coe_filter, mem_univ, true_and] at hw hw'
    have h0 : w 0 = w' 0 := congrArg Prod.fst h
    have h1 : ∀ i : S, w i.1.succ = w' i.1.succ := fun i => congrFun (congrArg Prod.snd h) i
    funext k
    induction k using Fin.induction with
    | zero => exact h0
    | succ i ih =>
      by_cases hiS : i ∈ S
      · exact h1 ⟨i, hiS⟩
      · rw [succ_eq_of_not_marked w i (hw ▸ hiS), succ_eq_of_not_marked w' i (hw' ▸ hiS), ih]
  calc (univ.filter fun w : Fin (t + 1) → Fin q => markedPairs w = S).card
      ≤ (univ : Finset (Fin q × (S → Fin q))).card :=
        card_le_card_of_injOn φ (fun _ _ => mem_univ _) hinj
    _ = q * q ^ S.card := by simp

/-- `DIGITS.md` §5: the number of words of length `t + 1` over `q` letters with at most `J`
marked internal pairs is at most `q ∑_{j ≤ J} binom(t, j) q^j`. -/
theorem card_sparse_words_le (q t J : ℕ) :
    (univ.filter fun w : Fin (t + 1) → Fin q => (markedPairs w).card ≤ J).card ≤
      q * ∑ j ∈ range (J + 1), t.choose j * q ^ j := by
  classical
  set T : Finset (Finset (Fin t)) := univ.filter fun S => S.card ≤ J with hT
  have hmaps : ∀ w ∈ (univ.filter fun w : Fin (t + 1) → Fin q => (markedPairs w).card ≤ J),
      markedPairs w ∈ T := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    simp [hT, hw]
  rw [card_eq_sum_card_fiberwise hmaps]
  calc ∑ S ∈ T, ((univ.filter fun w : Fin (t + 1) → Fin q => (markedPairs w).card ≤ J).filter
        fun w => markedPairs w = S).card
      ≤ ∑ S ∈ T, q * q ^ S.card := by
        refine sum_le_sum fun S _ => le_trans (card_le_card ?_) (card_fiber_le (q := q) S)
        intro w; simp only [mem_filter, mem_univ, true_and]; exact fun h => h.2
    _ = q * ∑ S ∈ (univ : Finset (Fin t)).powerset, (if S.card ≤ J then q ^ S.card else 0) := by
        rw [powerset_univ, mul_sum, hT, sum_filter]
        exact sum_congr rfl fun S _ => by split_ifs <;> simp
    _ = q * ∑ m ∈ range (t + 1), t.choose m * (if m ≤ J then q ^ m else 0) := by
        rw [sum_powerset_apply_card (fun m => if m ≤ J then q ^ m else 0)]
        simp [card_univ, Fintype.card_fin]
    _ ≤ q * ∑ j ∈ range (J + 1), t.choose j * q ^ j := by
        gcongr
        rw [← sum_filter_add_sum_filter_not (range (t + 1)) (fun m => m ≤ J)]
        have h2 : ∑ m ∈ (range (t + 1)).filter (fun m => ¬ m ≤ J),
            t.choose m * (if m ≤ J then q ^ m else 0) = 0 :=
          sum_eq_zero fun m hm => by simp at hm; simp [hm.2]
        rw [h2, add_zero]
        calc ∑ m ∈ (range (t + 1)).filter (fun m => m ≤ J),
              t.choose m * (if m ≤ J then q ^ m else 0)
            = ∑ m ∈ (range (t + 1)).filter (fun m => m ≤ J), t.choose m * q ^ m :=
              sum_congr rfl fun m hm => by simp at hm; simp [hm.2]
          _ ≤ ∑ j ∈ range (J + 1), t.choose j * q ^ j :=
              sum_le_sum_of_subset_of_nonneg (fun m hm => by simp at hm ⊢; omega)
                fun _ _ _ => Nat.zero_le _

end ChowYuIndependentBases
