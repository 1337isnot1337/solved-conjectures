import Conjectures.GyarfasNearlyBipartite.SplitTables

/-!
# The table of admissible pairs of sites

Every pair of sites that passes the two tests on the medial matching has its bit in `pairTable`.
-/

namespace GyarfasNearlyBipartite

/-- Row `a` of the table contains all admissible pairs with the first site at port `a`. -/
def pairRow (a : ℕ) : Bool :=
  [0, 1, 2, 3].all fun t => (List.range 11).all fun b => [0, 1, 2, 3].all fun u =>
    pairTable.testBit (44 * (4 * a + t) + (4 * b + u)) || ((Nat.beq a b && Nat.beq t u) ||
      !pairOK (a, 2 * t + 3) (b, 2 * u + 3))

theorem pairRow_0 : pairRow 0 = true := by decide +kernel
theorem pairRow_1 : pairRow 1 = true := by decide +kernel
theorem pairRow_2 : pairRow 2 = true := by decide +kernel
theorem pairRow_3 : pairRow 3 = true := by decide +kernel
theorem pairRow_4 : pairRow 4 = true := by decide +kernel
theorem pairRow_5 : pairRow 5 = true := by decide +kernel
theorem pairRow_6 : pairRow 6 = true := by decide +kernel
theorem pairRow_7 : pairRow 7 = true := by decide +kernel
theorem pairRow_8 : pairRow 8 = true := by decide +kernel
theorem pairRow_9 : pairRow 9 = true := by decide +kernel
theorem pairRow_10 : pairRow 10 = true := by decide +kernel

theorem pairRow_true : ∀ a < 11, pairRow a = true := by
  intro a ha
  match a, ha with
  | 0, _ => exact pairRow_0
  | 1, _ => exact pairRow_1
  | 2, _ => exact pairRow_2
  | 3, _ => exact pairRow_3
  | 4, _ => exact pairRow_4
  | 5, _ => exact pairRow_5
  | 6, _ => exact pairRow_6
  | 7, _ => exact pairRow_7
  | 8, _ => exact pairRow_8
  | 9, _ => exact pairRow_9
  | 10, _ => exact pairRow_10
  | n + 11, h => omega

theorem pairTable_sound : ∀ a < 11, ∀ t < 4, ∀ b < 11, ∀ u < 4,
    pairOK (a, 2 * t + 3) (b, 2 * u + 3) = true → (a, t) ≠ (b, u) →
    pairTable.testBit (44 * (4 * a + t) + (4 * b + u)) = true := by
  intro a ha t ht b hb u hu h1 h2
  have h := pairRow_true a ha
  simp only [pairRow, List.all_eq_true] at h
  have := h t (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) b
    (List.mem_range.2 hb) u (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rw [h1, Bool.not_true, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq,
    Nat.beq_eq] at this
  exact this.resolve_right fun h => h2 (Prod.ext h.1 h.2)

end GyarfasNearlyBipartite
