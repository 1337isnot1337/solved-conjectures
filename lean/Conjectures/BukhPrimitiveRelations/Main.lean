import Conjectures.BukhPrimitiveRelations.Upper

/-!
# The dichotomy

Bukh's Theorem 3 and the quadratic lower bound together: for a nonempty finite set `L` in a field,
either `N(r, L) ≤ |L| (r + 1)` for all `r`, or `N(r, L) ≥ c r²` for all `r` with a constant `c > 0`.
-/

namespace BukhPrimitiveRelations

variable {F : Type*} [Field F]

/-- If `0 ∉ L`, then `N(r, L)` is finite, and at most `(r + 1) ^ |L|`. -/
theorem N_le_pow {L : Finset F} (h0 : (0 : F) ∉ L) (r : ℕ) :
    N r L ≤ ((r + 1) ^ L.card : ℕ) :=
  N_le fun _ _ hM hr => le_pow_card h0 hM hr

/-- The linear half of Bukh's Theorem 3. -/
theorem linear_of_no_relation {L : Finset F} (hne : L.Nonempty) (hL : ¬ HasPrimitiveRelation L)
    (r : ℕ) : N r L ≤ (L.card * (r + 1) : ℕ) :=
  N_le fun _ _ hM hr => (le_of_no_relation hL hM hr).trans (by
    have := hne.card_pos
    rw [mul_add, mul_one]
    omega)

/-- The dichotomy: either linear growth or at least quadratic growth. -/
theorem linear_or_quadratic {L : Finset F} (hne : L.Nonempty) :
    (∀ r : ℕ, N r L ≤ (L.card * (r + 1) : ℕ)) ∨
      ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, ∃ n : ℕ, c * (r : ℝ) ^ 2 ≤ n ∧ (n : ℕ∞) ≤ N r L := by
  by_cases hL : HasPrimitiveRelation L
  · exact .inr (quadratic_growth hL)
  · exact .inl (linear_of_no_relation hne hL)

/-- A primitive linear relation is equivalent to growth that no linear bound controls. -/
theorem hasPrimitiveRelation_iff {L : Finset F} (hne : L.Nonempty) :
    HasPrimitiveRelation L ↔ ∀ C : ℕ, ∃ r : ℕ, (C * (r + 1) : ℕ) < N r L := by
  constructor
  · intro hL C
    obtain ⟨c, hc, h⟩ := quadratic_growth hL
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * C / c)
    obtain ⟨n, hn, hN⟩ := h (m + 1)
    refine ⟨m + 1, lt_of_lt_of_le ?_ hN⟩
    have h1 : 2 * (C : ℝ) < m * c := (div_lt_iff₀ hc).1 hm
    have h2 : ((C * (m + 1 + 1) : ℕ) : ℝ) < n := by
      refine lt_of_lt_of_le ?_ hn
      push_cast
      have hC : (0 : ℝ) ≤ C := C.cast_nonneg
      have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
      nlinarith [mul_nonneg hC hm0, mul_lt_mul_of_pos_right h1 (show (0 : ℝ) < m + 1 by linarith)]
    exact_mod_cast h2
  · intro h
    by_contra hL
    obtain ⟨r, hr⟩ := h L.card
    exact absurd (linear_of_no_relation hne hL r) (not_le.2 hr)

/-- The equivalence of (a) and (b) in Bukh's Theorem 3, with `r + 1` in place of `r`. -/
theorem hasPrimitiveRelation_iff_exists {L : Finset F} (hne : L.Nonempty) :
    HasPrimitiveRelation L ↔ ∃ r : ℕ, (L.card * (r + 1) : ℕ) < N r L := by
  refine ⟨fun h => (hasPrimitiveRelation_iff hne).1 h L.card, fun ⟨r, hr⟩ => ?_⟩
  by_contra hL
  exact absurd (linear_of_no_relation hne hL r) (not_le.2 hr)

/-- If `0 ∉ L`, the supremum defining `N r L` is attained, so `N r L` is a maximum. -/
theorem exists_eq_N {L : Finset F} (h0 : (0 : F) ∉ L) (r : ℕ) :
    ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) F), IsLMatrix L M ∧ M.rank ≤ r ∧ (n : ℕ∞) = N r L := by
  classical
  let P : ℕ → Prop := fun n => ∃ M : Matrix (Fin n) (Fin n) F, IsLMatrix L M ∧ M.rank ≤ r
  have hP0 : P 0 := ⟨0, ⟨fun i => i.elim0, fun i => i.elim0⟩, by simp⟩
  have hb : ∀ n, P n → n ≤ (r + 1) ^ L.card := fun n ⟨_, hM, hr⟩ => le_pow_card h0 hM hr
  obtain ⟨M, hM, hr⟩ : P (Nat.findGreatest P ((r + 1) ^ L.card)) :=
    Nat.findGreatest_spec (Nat.zero_le _) hP0
  exact ⟨_, M, hM, hr, le_antisymm (le_N hM hr)
    (N_le fun n M' hM' hr' => Nat.le_findGreatest (hb n ⟨M', hM', hr'⟩) ⟨M', hM', hr'⟩)⟩

/-- If `0 ∈ L`, the zero matrices show that `N r L` is infinite. -/
theorem N_eq_top {L : Finset F} (h0 : (0 : F) ∈ L) (r : ℕ) : N r L = ⊤ :=
  ENat.eq_top_iff_forall_ge.2 fun n => le_N (M := (0 : Matrix (Fin n) (Fin n) F))
    ⟨fun _ => rfl, fun _ _ _ => h0⟩ (by simp)

end BukhPrimitiveRelations
