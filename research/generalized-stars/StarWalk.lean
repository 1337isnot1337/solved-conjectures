import Mathlib.Data.Finset.Card

/-! # Propagation by exchanging one vertex of a subset -/

namespace Stars
open Finset

/-- If every good i-subset with value B passes that value to its neighbours
under single exchanges, one such starting value reaches every i-subset of
B or witnesses a bad i-subset with that value. -/
theorem exchange_walk {X : Type*} [DecidableEq X] {i : ℕ} {B P : Finset X}
    (Good : Finset X → Prop) (D : Finset X → Finset X)
    (sub : P ⊆ B) (size : P.card = i) (start : D P = B)
    (step : ∀ R S : Finset X, R ⊆ B → R.card = i → S ⊆ B → S.card = i →
      Good R → D R = B → (R ∪ S).card ≤ i+1 → D S = B) :
    (∀ Q ⊆ B, Q.card = i → Good Q ∧ D Q = B) ∨
      ∃ Q ⊆ B, Q.card = i ∧ ¬ Good Q ∧ D Q = B := by
  by_cases bad : ∃ Q ⊆ B, Q.card = i ∧ ¬ Good Q ∧ D Q = B
  · exact .inr bad
  have good (R : Finset X) (hr : R ⊆ B) (cr : R.card = i) (val : D R = B) : Good R :=
    by_contradiction fun h => bad ⟨R,hr,cr,h,val⟩
  left
  intro Q hq cq
  induction hcount : (Q \ P).card using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    by_cases equal : Q = P
    · subst Q
      exact ⟨good P sub size start, start⟩
    obtain ⟨a,aq,ap⟩ := not_subset.mp (show ¬ Q ⊆ P from fun h =>
      equal (eq_of_subset_of_card_le h (size.trans cq.symm).le))
    obtain ⟨b,bp,bq⟩ := not_subset.mp (show ¬ P ⊆ Q from fun h =>
      equal (eq_of_subset_of_card_le h (cq.trans size.symm).le).symm)
    let R := insert b (Q.erase a)
    have hr : R ⊆ B := insert_subset (sub bp) ((erase_subset a Q).trans hq)
    have cr : R.card = i := by
      have fresh : b ∉ Q.erase a := fun h => bq (erase_subset a Q h)
      unfold R
      rw [card_insert_of_notMem fresh, card_erase_add_one aq, cq]
    have near : (R ∪ Q).card ≤ i+1 := calc
      _ ≤ (insert b Q).card := card_le_card (union_subset
        (insert_subset_insert b (erase_subset a Q)) (subset_insert b Q))
      _ = _ := by rw [card_insert_of_notMem bq, cq]
    have smaller : R \ P ⊆ (Q \ P).erase a := by
      intro x hx
      obtain ⟨xr,xp⟩ := mem_sdiff.mp hx
      have xe := (mem_insert.mp xr).resolve_left (fun e => xp (e.symm ▸ bp))
      obtain ⟨ne,xq⟩ := mem_erase.mp xe
      exact mem_erase.mpr ⟨ne, mem_sdiff.mpr ⟨xq,xp⟩⟩
    have decrease : (R \ P).card < n := by
      rw [← hcount]
      exact (card_le_card smaller).trans_lt (card_erase_lt_of_mem (mem_sdiff.mpr ⟨aq,ap⟩))
    obtain ⟨gr,er⟩ := ih _ decrease R hr cr rfl
    have val := step R Q hr cr hq cq gr er near
    exact ⟨good Q hq cq val, val⟩

end Stars
