import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith

/-! Counting distinct values along single exchanges of equal-size supports. -/

namespace NemethSeberryShu

open Finset

variable {α : Type*} [DecidableEq α] {k : ℕ} {f : Finset α → ℝ} {L : ℝ}

/-- A function with bounded changes under exchanges reaches the interval of
width `L` above each threshold between its endpoint values. -/
theorem exchange_intermediate_value
    (hL : 0 ≤ L)
    (hstep : ∀ {S T : Finset α} {a b : α}, S.card = k → T.card = k →
      a ∈ S → b ∈ T → S.erase a = T.erase b → |f S - f T| ≤ L)
    {S T : Finset α} (hS : S.card = k) (hT : T.card = k)
    {t : ℝ} (hst : f S ≤ t) (htt : t ≤ f T) :
    ∃ U : Finset α, U.card = k ∧ t ≤ f U ∧ f U ≤ t + L := by
  have reach (n : ℕ) : ∀ (S : Finset α), S.card = k → f S ≤ t → (S \ T).card = n →
      ∃ U : Finset α, U.card = k ∧ t ≤ f U ∧ f U ≤ t + L := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hS hst hn
      by_cases hsub : S ⊆ T
      · have hST := eq_of_subset_of_card_le hsub (hT.trans hS.symm).le
        exact ⟨T, hT, htt, by linarith [hST ▸ hst]⟩
      have hleft : (S \ T).Nonempty :=
        nonempty_iff_ne_empty.mpr fun h => hsub (sdiff_eq_empty_iff_subset.mp h)
      have hright : (T \ S).Nonempty := by
        rw [← card_pos, ← card_sdiff_eq_card_sdiff_iff.mpr (hS.trans hT.symm)]
        exact card_pos.mpr hleft
      obtain ⟨a, ha⟩ := hleft
      obtain ⟨b, hb⟩ := hright
      obtain ⟨haS, haT⟩ := mem_sdiff.mp ha
      obtain ⟨hbT, hbS⟩ := mem_sdiff.mp hb
      let U := insert b (S.erase a)
      have hb' : b ∉ S.erase a := fun h => hbS (mem_of_mem_erase h)
      have hU : U.card = k := by
        rw [show U = insert b (S.erase a) from rfl, card_insert_of_notMem hb',
          card_erase_of_mem haS, hS]
        have hpos := card_pos.mpr ⟨a, haS⟩
        omega
      have hdiff : U \ T = (S \ T).erase a := by
        rw [show U = insert b (S.erase a) from rfl, insert_sdiff_of_mem _ hbT]
        ext x
        simp only [mem_sdiff, mem_erase]
        tauto
      have hdecrease : (U \ T).card < n := by
        rw [← hn, hdiff]
        exact card_erase_lt_of_mem ha
      by_cases hut : t ≤ f U
      · have hchange := hstep hS hU haS (mem_insert_self b _) (erase_insert hb').symm
        exact ⟨U, hU, hut, by linarith [(abs_le.mp hchange).1]⟩
      · exact ih _ hdecrease U hU (le_of_lt (lt_of_not_ge hut)) rfl
  exact reach _ S hS hst rfl

/-- An exchange bound and endpoint gap give one distinct value per interval
in a grid whose spacing strictly exceeds the exchange bound. -/
theorem exchange_distinct_values
    (hL : 0 ≤ L)
    (hstep : ∀ {S T : Finset α} {a b : α}, S.card = k → T.card = k →
      a ∈ S → b ∈ T → S.erase a = T.erase b → |f S - f T| ≤ L)
    {S T : Finset α} (hS : S.card = k) (hT : T.card = k)
    {m : ℕ} {d : ℝ} (hspacing : L < d) (hgap : m * d ≤ f T - f S) :
    ∃ U : Fin m → Finset α, (∀ j, (U j).card = k) ∧ Function.Injective (f ∘ U) := by
  have hd := hL.trans_lt hspacing
  let t (j : Fin m) : ℝ := f S + (j.val : ℝ) * d
  have hreach (j : Fin m) : ∃ U : Finset α,
      U.card = k ∧ t j ≤ f U ∧ f U ≤ t j + L := by
    have hj : (j.val : ℝ) ≤ m := by exact_mod_cast j.isLt.le
    apply exchange_intermediate_value hL hstep hS hT
    · change f S ≤ f S + (j.val : ℝ) * d
      linarith [mul_nonneg (Nat.cast_nonneg j.val : (0 : ℝ) ≤ j.val) hd.le]
    · have hmul := mul_le_mul_of_nonneg_right hj hd.le
      dsimp only [t]
      linarith
  choose U hU using hreach
  refine ⟨U, fun j => (hU j).1, ?_⟩
  apply StrictMono.injective
  intro i j hij
  have hij' : (i.val : ℝ) + 1 ≤ j.val := by
    exact_mod_cast (Nat.succ_le_of_lt hij : i.val + 1 ≤ j.val)
  have hmul := mul_le_mul_of_nonneg_right hij' hd.le
  have ht : t i + L < t j := by
    dsimp only [t]
    rw [add_mul, one_mul] at hmul
    linarith
  exact (hU i).2.2.trans_lt (ht.trans_le (hU j).2.1)

/-- A bound `C / p` per exchange and a gap at least `2 * C / W` give
`p / W` distinct values on supports of the same size. -/
theorem exchange_distinct_values_nat_div
    {p W : ℕ} (hp : 0 < p) (hW : 0 < W) {C : ℝ} (hC : 0 < C)
    (hstep : ∀ {S T : Finset α} {a b : α}, S.card = k → T.card = k →
      a ∈ S → b ∈ T → S.erase a = T.erase b → |f S - f T| ≤ C / p)
    {S T : Finset α} (hS : S.card = k) (hT : T.card = k)
    (hgap : 2 * C / W ≤ f T - f S) :
    ∃ U : Fin (p / W) → Finset α, (∀ j, (U j).card = k) ∧ Function.Injective (f ∘ U) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hspacing : C / (p : ℝ) < 2 * C / p :=
    div_lt_div_of_pos_right (by linarith) hp'
  apply exchange_distinct_values (div_nonneg hC.le hp'.le) hstep hS hT hspacing
  refine le_trans ?_ hgap
  have hquot : ((p / W : ℕ) : ℝ) * W ≤ p := by exact_mod_cast Nat.div_mul_le_self p W
  rw [← mul_div_assoc, div_le_div_iff₀ hp' hW']
  calc
    _ = (((p / W : ℕ) : ℝ) * W) * (2 * C) := mul_right_comm _ _ _
    _ ≤ (p : ℝ) * (2 * C) := mul_le_mul_of_nonneg_right hquot (mul_nonneg (by norm_num) hC.le)
    _ = _ := mul_comm _ _

end NemethSeberryShu
