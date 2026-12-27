import WildSevenOne

/-!
# Weights with up to three exceptions

Adapt the deletion count in WildSevenRows to a bound depending on the
number of exceptions. The one-exception seven-set and two new centres
can together use three exceptions.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] (F : Factorization V C)
  {O : Finset V}

private theorem next_row {n : ℕ} (f : ℕ → ℕ)
    (row : ∀ S : Finset V, S.card = n → (S \ O).card ≤ 3 →
      f (S \ O).card ≤ (F.collisions S).card)
    {T : Finset V} (size : T.card = n + 1) (few : (T \ O).card ≤ 3) :
    (n + 1 - (T \ O).card) * f (T \ O).card +
      (T \ O).card * f ((T \ O).card - 1) ≤
      (n + 1 - 4) * (F.collisions T).card := by
  have step (x : V) (hx : x ∈ T) :
      (if x ∈ O then f (T \ O).card
       else f ((T \ O).card - 1)) ≤ (F.collisions (T.erase x)).card := by
    have sz : (T.erase x).card = n := by rw [card_erase_of_mem hx, size, Nat.add_sub_cancel]
    have bound := row (T.erase x) sz
    rw [erase_sdiff_comm] at bound
    split
    · rename_i h
      rw [erase_eq_of_notMem (fun hm => (mem_sdiff.mp hm).2 h)] at bound
      exact bound few
    · rename_i h
      rw [card_erase_of_mem (mem_sdiff.mpr ⟨hx, h⟩)] at bound
      exact bound (by omega)
  have total := sum_le_sum step
  have count : (T ∩ O).card = n + 1 - (T \ O).card := by
    have := card_sdiff_add_card_inter T O
    omega
  rw [sum_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, Nat.cast_id, Nat.cast_id, count, F.erase_weight_sum, size] at total
  exact total

/-- The eight-set and nine-set bounds needed in the search at weight seven. -/
theorem one_seven_rows (nc : Fintype.card C = 15)
    (ordinary : ∀ S ⊆ O, S.card = 7 → 8 ≤ (F.collisions S).card)
    (low : ∀ S : Finset V, S.card = 7 → (S \ O).card ≤ 2 → 7 ≤ (F.collisions S).card) :
    (∀ S : Finset V, S.card = 8 → (S \ O).card ≤ 3 → 16 - (S \ O).card ≤ (F.collisions S).card) ∧
    ∀ S : Finset V, S.card = 9 →
      ((S \ O).card = 1 → 28 ≤ (F.collisions S).card) ∧
      ((S \ O).card = 2 → 26 ≤ (F.collisions S).card) ∧
      ((S \ O).card = 3 → 24 ≤ (F.collisions S).card) := by
  let f (e : ℕ) := if e = 0 then 8 else if e ≤ 2 then 7 else 6
  have seven (S : Finset V) (sz : S.card = 7) (_ : (S \ O).card ≤ 3) :
      f (S \ O).card ≤ (F.collisions S).card := by
    unfold f
    split
    · rename_i eq
      exact ordinary S (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp eq)) sz
    split
    · exact low S sz (by assumption)
    exact F.seven_minimum nc sz
  have eight (S : Finset V) (sz : S.card = 8) (few : (S \ O).card ≤ 3) :
      16 - (S \ O).card ≤ (F.collisions S).card := by
    have bound := F.next_row f seven sz few
    rcases (show (S \ O).card = 0 ∨ (S \ O).card = 1 ∨ (S \ O).card = 2 ∨
        (S \ O).card = 3 by omega) with h | h | h | h <;>
      simp [f,h] at bound ⊢ <;> omega
  refine ⟨eight, ?_⟩
  intro S sz
  have bound := F.next_row (fun e => 16-e) eight sz
  refine ⟨?_, ?_, ?_⟩ <;> intro eq <;> simp [eq] at bound <;> omega

end WildFour.Factorization
