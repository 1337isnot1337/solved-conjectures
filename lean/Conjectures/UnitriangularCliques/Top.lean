import Conjectures.UnitriangularCliques.Counts

/-!
# The exact maximum on the two largest indices

In dimension `n = m + 3` the strictly upper triangular matrices of index `n` or `n - 1` are those
with `X^(n-2) ≠ 0`. They are the disjoint union of the matrices with a long row of nonzero
superdiagonal entries and the inner ones, and there is no commutation between the two families.
-/

namespace UnitriangularCliques

open Finset Matrix

variable {F : Type*} [Field F] {m : ℕ}

theorem top_iff {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (hX : StrictUpper X) :
    X ^ (m + 1) ≠ 0 ↔ Long X ∨ Inner X := by
  rw [Long, LeftLong, RightLong, inner_iff]
  constructor
  · intro h
    by_contra! hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    apply h
    ext i j
    rw [← ent_val (X ^ (m + 1))]
    rcases lt_or_ge j.1 (i.1 + (m + 1)) with h' | h'
    · exact ent_pow_eq_zero hX _ h'
    · have hj := j.2
      rcases (show (i.1 = 0 ∧ j.1 = m + 1) ∨ (i.1 = 1 ∧ j.1 = m + 2) ∨ (i.1 = 0 ∧ j.1 = m + 2) by
        omega) with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩
      · rw [e, e', h1 hX]; rfl
      · rw [e, e', h2 hX]; rfl
      · rw [e, e', h3 hX (h1 hX) (h2 hX)]; rfl
  · intro h h0
    have h1 : ∀ i j, ent (X ^ (m + 1)) i j = 0 := by
      intro i j; rw [h0]; unfold ent; split_ifs <;> rfl
    rcases h with (h | h) | h
    · exact h.2 (h1 _ _)
    · exact h.2 (h1 _ _)
    · exact h.2.2.2 (h1 _ _)

theorem not_long_of_inner {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (h : Inner X) :
    ¬ Long X := by
  obtain ⟨-, h1, h2, -⟩ := inner_iff.1 h
  rintro (h | h)
  · exact h.2 h1
  · exact h.2 h2

/-- The regular matrices are those with a nonzero superdiagonal. -/
theorem regular_iff {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (hX : StrictUpper X) :
    X ^ (m + 2) ≠ 0 ↔ LeftLong X ∧ RightLong X := by
  have h1 := ent_pow_diag hX (m + 1) (i := 0) (by omega)
  have h2 := ent_pow_diag hX (m + 1) (i := 1) (by omega)
  have h3 := ent_pow_diag hX (m + 2) (i := 0) (by omega)
  rw [show 1 + (m + 1) = m + 2 by omega] at h2
  simp only [Nat.zero_add] at h1 h3
  have h4 : X ^ (m + 2) ≠ 0 ↔ ent (X ^ (m + 2)) 0 (m + 2) ≠ 0 := by
    constructor
    · intro h h0
      apply h
      ext i j
      rw [← ent_val (X ^ (m + 2))]
      rcases lt_or_ge j.1 (i.1 + (m + 2)) with h' | h'
      · exact ent_pow_eq_zero hX _ h'
      · have hj := j.2
        rw [show i.1 = 0 by omega, show j.1 = m + 2 by omega, h0]; rfl
    · intro h h0
      apply h
      rw [h0]; unfold ent; split_ifs <;> rfl
  rw [h4, h3, LeftLong, RightLong, h1, h2, prod_ne_zero_iff, prod_ne_zero_iff, prod_ne_zero_iff]
  constructor
  · intro h
    refine ⟨⟨hX, fun l hl => h l (mem_range.2 (by have := mem_range.1 hl; omega))⟩, hX,
      fun l hl => ?_⟩
    exact h (1 + l) (mem_range.2 (by have := mem_range.1 hl; omega))
  · rintro ⟨⟨-, h⟩, -, h'⟩ l hl
    rw [mem_range] at hl
    rcases lt_or_ge l (m + 1) with h5 | h5
    · exact h l (mem_range.2 h5)
    · have := h' (l - 1) (mem_range.2 (by omega))
      rwa [show 1 + (l - 1) = l by omega] at this

section Finite

variable [Fintype F]

/-- The regular matrices contribute `(q-1)^(n-2) q^(M-n+2)`. -/
theorem ncMax_regular :
    ncMax {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F | StrictUpper X ∧ X ^ (m + 2) ≠ 0} =
      (Fintype.card F - 1) ^ (m + 1) * Fintype.card F ^ (m + 1).choose 2 := by
  have hset : {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F | StrictUpper X ∧ X ^ (m + 2) ≠ 0} =
      {X | LeftLong X ∧ RightLong X} := by
    ext X
    exact ⟨fun h => (regular_iff h.1).1 h.2, fun h => ⟨h.1.1, (regular_iff h.1.1).2 h⟩⟩
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have h := ncMax_long_blocks (F := F) (m := m) (fun X => LeftLong X ∧ RightLong X)
    (fun X h => Or.inl h.1) (fun X h c u hc => ⟨h.1.coeff hc u, h.2.coeff hc u⟩)
  rw [ncard_regular] at h
  rw [hset]
  refine Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (by omega : 0 < Fintype.card F - 1) (pow_pos (by omega) (m + 1))) (h.trans ?_)
  ring

theorem ncMax_long :
    ncMax {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F | Long X} =
      (Fintype.card F - 1) ^ (m + 1) * Fintype.card F ^ (m + 1).choose 2 +
        2 * (Fintype.card F - 1) ^ m * Fintype.card F ^ (m + 1).choose 2 := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have h := ncMax_long_blocks (F := F) (m := m) Long (fun X h => h)
    (fun X h c u hc => h.imp (fun h => h.coeff hc u) fun h => h.coeff hc u)
  rw [ncard_long] at h
  refine Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (by omega : 0 < Fintype.card F - 1) (pow_pos (by omega) (m + 1))) (h.trans ?_)
  ring

theorem ncMax_inner_eq (hm : 2 ≤ m) :
    ncMax {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F | Inner X} =
      (m * Fintype.card F + 1) * (Fintype.card F - 1) ^ m *
        Fintype.card F ^ ((m + 1).choose 2 - 3) * chartNumber F := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have h := ncMax_inner (F := F) hm
  rw [ncard_inner] at h
  refine Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (by omega : 0 < Fintype.card F - 1) (pow_pos (by omega) (m + 3))) (h.trans ?_)
  have h3 : 3 ≤ (m + 1).choose 2 := by
    calc 3 = (2 + 1).choose 2 := rfl
      _ ≤ _ := Nat.choose_le_choose 2 (by omega)
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' h3
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le' hq.le
  rw [hs, Nat.add_sub_cancel, hp, Nat.add_sub_cancel]
  ring

/-- The exact maximum on the matrices with `X^(n-2) ≠ 0`, in dimension `n = m + 3 ≥ 5`. -/
theorem ncMax_top (hm : 2 ≤ m) :
    ncMax {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F | StrictUpper X ∧ X ^ (m + 1) ≠ 0} =
      (Fintype.card F - 1) ^ (m + 1) * Fintype.card F ^ (m + 1).choose 2 +
        2 * (Fintype.card F - 1) ^ m * Fintype.card F ^ (m + 1).choose 2 +
      (m * Fintype.card F + 1) * (Fintype.card F - 1) ^ m *
        Fintype.card F ^ ((m + 1).choose 2 - 3) * chartNumber F := by
  have hset : {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F | StrictUpper X ∧ X ^ (m + 1) ≠ 0} =
      {X | Long X} ∪ {X | Inner X} := by
    ext X
    constructor
    · exact fun h => (top_iff h.1).1 h.2
    · rintro (h | h)
      · exact ⟨h.strictUpper, (top_iff h.strictUpper).2 (Or.inl h)⟩
      · exact ⟨h.1, (top_iff h.1).2 (Or.inr h)⟩
  rw [hset, ncMax_union_eq, ncMax_long, ncMax_inner_eq hm]
  · rw [Set.disjoint_left]
    exact fun X h h' => not_long_of_inner h' h
  · intro X hX Y hY hc
    exact not_long_of_inner (Inner.of_commute hm hY hX.strictUpper
      ((top_iff hX.strictUpper).2 (Or.inl hX)) hc.symm) hX

end Finite

end UnitriangularCliques
