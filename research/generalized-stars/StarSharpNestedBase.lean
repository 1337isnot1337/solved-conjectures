import StarSharpNestedRules

/-!
# Nested selection at shift one

A first selection leaving fewer than q columns extends by ordinary
selection on those columns. This controls incidences in short rows.
For a long row, removing a column gives the required degree bound by
induction. The reciprocal-degree estimate in StarExtraRows then gives
the bound of two rows per column when there are more than h+q rows.
-/

namespace Stars.Extras.Sharp
open Finset

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    {I : Finset V} {X : Finset ι} {C : ι → Finset V} {q : ℕ}

/-- Fix one row at a time until the ordinary shift-one bound applies. -/
private theorem ordinary (I : Finset V) (X : Finset ι) (C : ι → Finset V)
    {d : ℕ} (hd : 1 ≤ d) (many : I.card+d ≤ X.card) : ExtraRows I X C 0 d := by
  induction d, hd using Nat.le_induction generalizing I X with
  | base =>
    by_contra fail
    have := shift_one fail
    omega
  | succ d hd ih =>
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < X.card by omega)
    have := card_le_card (show I \ C i ⊆ I from sdiff_subset)
    by_contra fail
    exact restrict_row fail hi (ih _ _ (by rw [card_erase_of_mem hi]; omega))

/-- If a selection at shift one leaves t < q columns, choose further
rows at shift q-t on these columns. The union has shift 1+q. -/
private theorem remaining (many : I.card+q < X.card)
    (fail : ¬ NestedRows I X C q 1) {P : Finset ι} (sub : P ⊆ X) (ne : P.Nonempty)
    (count : (I \ P.biUnion C).card+1 = P.card) : q ≤ (I \ P.biUnion C).card := by
  by_contra! short
  have size := card_le_card (show I \ P.biUnion C ⊆ I from sdiff_subset)
  obtain ⟨Q, out, _, eq, _⟩ := ordinary (I \ P.biUnion C) (X \ P) C
    (d := q - (I \ P.biUnion C).card) (by omega)
    (by rw [card_sdiff_of_subset sub]; omega)
  have apart : Disjoint P Q := (subset_sdiff.mp out).2.symm
  have left : I \ (P ∪ Q).biUnion C = (I \ P.biUnion C) \ Q.biUnion C := by
    rw [union_biUnion]
    ext x
    simp [not_or, and_assoc]
  apply fail
  refine ⟨P, sub, ne, count, P ∪ Q, union_subset sub (out.trans sdiff_subset),
    subset_union_left, ?_⟩
  rw [left, card_union_of_disjoint apart]
  omega

/-- At shift one, failure of nested selection forces at most
max(h+q, 2h) rows on h columns. -/
theorem nested_base (fail : ¬ NestedRows I X C q 1) :
    X.card ≤ max (I.card+q) (2*I.card) := by
  induction I using Finset.strongInductionOn generalizing X with
  | _ I ih =>
    by_cases small : X.card ≤ I.card + q
    · exact small.trans (le_max_left _ _)
    have rules := nested_rules C q
    obtain ⟨i, hi, x, hx, weight⟩ := heavy (d := 1) le_rfl (by omega)
      (rules.fail (j := 0) fail)
    have col : i ∈ X.filter fun t => x ∉ C t := mem_filter.mpr ⟨hi, (mem_sdiff.mp hx).2⟩
    have dc := card_erase_add_one col
    have dk := card_erase_add_one hx
    have cap : (X.filter fun t => x ∉ C t).card ≤ 2*(I \ C i).card := by
      by_cases long : q ≤ (I \ C i).card
      · have proper : (I \ C i).erase x ⊂ I :=
          Finset.ssubset_of_ssubset_of_subset (erase_ssubset hx) sdiff_subset
        have := ih _ proper (rules.column (j := 0) fail hi hx)
        omega
      by_contra! big
      obtain ⟨P, sub, _, count, _⟩ := ordinary ((I \ C i).erase x)
        ((X.filter fun t => x ∉ C t).erase i) C (d := 1) le_rfl (by omega)
      obtain ⟨inside, eq⟩ := column_restore hi hx sub count
      have lower := remaining (lt_of_not_ge small) fail inside (insert_nonempty i P) eq
      have inc : I \ (insert i P).biUnion C ⊆ I \ C i :=
        sdiff_subset_sdiff (Subset.refl _) (subset_biUnion_of_mem C (mem_insert_self ..))
      exact long (lower.trans (card_le_card inc))
    refine le_trans ?_ (le_max_right _ _)
    apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr (show (I \ C i).Nonempty from ⟨x,hx⟩))
    exact weight.trans ((Nat.mul_le_mul_left _ cap).trans_eq (by ac_rfl))

end Stars.Extras.Sharp
