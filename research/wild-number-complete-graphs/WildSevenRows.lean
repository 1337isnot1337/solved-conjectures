import WildSevenAverage

/-!
# Weight bounds with up to two exceptional vertices

Deleting an ordinary vertex preserves the number of exceptions. Deleting
an exception lowers it by one. Summing the two kinds of bounds gives both
tables used in the weight-eight and weight-nine searches.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] (F : Factorization V C)

/-- A collision survives precisely the deletions outside its four endpoints. -/
theorem erase_weight_sum (T : Finset V) :
    ∑ x ∈ T, (F.collisions (T.erase x)).card = (T.card - 4) * (F.collisions T).card := by
  have step (x : V) : F.collisions (T.erase x) =
      (F.collisions T).filter (fun p => x ∉ p.2) := by
    rw [Eleven.restrict F (erase_subset x T)]
    ext p
    rw [mem_filter, mem_filter, subset_erase]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (F.mem_collisions.mp h.1).1.1, h.2⟩⟩
  simp_rw [step, card_filter]
  rw [sum_comm, mul_comm]
  apply sum_const_nat
  intro p hp
  obtain ⟨⟨sub, size⟩, _⟩ := F.mem_collisions.mp hp
  rw [← card_filter, filter_notMem_eq_sdiff, card_sdiff_of_subset sub, size]

/-- The three columns correspond to zero, one and two exceptions. -/
def roleEntry (a b c e : ℕ) : ℕ := if e = 0 then a else if e = 1 then b else c

def WeightRow (O : Finset V) (n a b c : ℕ) : Prop :=
  ∀ T : Finset V, T.card = n → (T \ O).card ≤ 2 →
    roleEntry a b c (T \ O).card ≤ (F.collisions T).card

structure WeightTable (O : Finset V) (a b c : ℕ) : Prop where
  seven : F.WeightRow O 7 a 7 6
  eight : F.WeightRow O 8 b 15 13
  nine : F.WeightRow O 9 c 28 25

variable {O : Finset V} {a b c : ℕ}

private theorem next_weight {n : ℕ} (row : F.WeightRow O n a b c)
    {T : Finset V} (size : T.card = n + 1) (few : (T \ O).card ≤ 2) :
    (n + 1 - (T \ O).card) * roleEntry a b c (T \ O).card +
      (T \ O).card * roleEntry a b c ((T \ O).card - 1) ≤
      (n + 1 - 4) * (F.collisions T).card := by
  have step (x : V) (hx : x ∈ T) :
      (if x ∈ O then roleEntry a b c (T \ O).card
       else roleEntry a b c ((T \ O).card - 1)) ≤ (F.collisions (T.erase x)).card := by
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

private theorem first_weight (nc : Fintype.card C = 15)
    (ord : ∀ B ⊆ O, B.card = 7 → a ≤ (F.collisions B).card)
    (one : ∀ S ⊆ O, S.card = 6 → ∀ x ∉ O, 7 ≤ (F.collisions (insert x S)).card) :
    F.WeightRow O 7 a 7 6 := by
  intro T size few
  unfold roleEntry
  split
  · rename_i h
    exact ord _ (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)) size
  split
  · rename_i h
    obtain ⟨x, hx⟩ := card_eq_one.mp h
    have p := mem_sdiff.mp (show x ∈ T \ O by rw [hx]; exact mem_singleton_self _)
    have sub : T.erase x ⊆ O := by
      apply sdiff_eq_empty_iff_subset.mp
      rw [erase_sdiff_comm, hx, erase_singleton]
    have sz : (T.erase x).card = 6 := by rw [card_erase_of_mem p.1, size]
    simpa only [insert_erase p.1] using one _ sub sz x p.2
  exact F.seven_minimum nc size

/-- Both tables, including the divisibility refinement on nine
ordinary vertices when the seven-set lower bound is eight. -/
theorem weight_table (nc : Fintype.card C = 15)
    (shape : (a = 8 ∧ b = 16 ∧ c = 30) ∨ (a = 9 ∧ b = 18 ∧ c = 33))
    (ord : ∀ B ⊆ O, B.card = 7 → a ≤ (F.collisions B).card)
    (one : ∀ S ⊆ O, S.card = 6 → ∀ x ∉ O, 7 ≤ (F.collisions (insert x S)).card) :
    F.WeightTable O a b c := by
  have seven := F.first_weight nc ord one
  have eight : F.WeightRow O 8 b 15 13 := by
    intro T sz few
    have bound := F.next_weight seven sz few
    rcases (show (T \ O).card = 0 ∨ (T \ O).card = 1 ∨ (T \ O).card = 2 by omega)
      with h | h | h <;> simp [h, roleEntry] at bound ⊢ <;> omega
  refine ⟨seven, eight, ?_⟩
  intro T sz few
  have bound := F.next_weight eight sz few
  have base (B : Finset V) (sub : B ⊆ O) (s : B.card = 7) : 8 ≤ (F.collisions B).card :=
    le_trans (by omega) (ord B sub s)
  rcases (show (T \ O).card = 0 ∨ (T \ O).card = 1 ∨ (T \ O).card = 2 by omega) with h | h | h
  · have := F.nine_lower_bound base (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)) sz
    simp [h, roleEntry] at bound ⊢
    omega
  · simp [h, roleEntry] at bound ⊢
    omega
  · simp [h, roleEntry] at bound ⊢
    omega

end WildFour.Factorization
