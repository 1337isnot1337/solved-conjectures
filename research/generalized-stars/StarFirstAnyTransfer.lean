import StarFirstAnyUpper
import StarFirstAnyPacking

/-! # The formula for splits at 1 and b, and the transfer to hypergraphs -/

namespace Stars.FirstAny
open Finset

variable {r n b c : ℕ} {d : ℕ → ℕ}

/-- Binomial comparison for the maximum obstructing relation. -/
theorem first_pair_relation (size : r = b+c)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : 1 < b)
    (active : ∀ k, k ∈ [1,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (fit : d 1 * d b ≤ n) :
    let G := formula r n b c (d 1) (d b)
    relationMaximum r n d ≤ G ∧
      2^b * G ≤ 3^b * r.choose c * relationMaximum r n d :=
  ⟨formula_upper size pos ab active fit, uniform_lower size pos ab active fit⟩

/-- Binomial comparison for the generalized star Turán number. -/
theorem first_pair_stars (size : r = b+c)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : 1 < b)
    (active : ∀ k, k ∈ [1,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (fit : d 1 * d b ≤ n) (room : r ≤ n) :
    let G := formula r n b c (d 1) (d b)
    starMaximum r n d ≤ upperFactor r * G ∧
      2^b * G ≤ 3^b * r.choose c * (realizationFactor r * starMaximum r n d) := by
  obtain ⟨lo,hi,split⟩ := (active 1).mp (by simp)
  have bounds := first_pair_relation size pos ab active fit
  have transfer := maxima_reduction r n d room pos ⟨1, mem_Ico.mpr ⟨lo,hi⟩,split⟩
  exact ⟨transfer.1.trans (Nat.mul_le_mul_left _ bounds.1),
    bounds.2.trans (Nat.mul_le_mul_left _ transfer.2)⟩

/-- When c ≥ 2, all terms except possibly the suffix at b are attained.
Equality follows if this term is unnecessary or is realized separately. -/
theorem first_pair_exact (size : r = b+c) (two : 2 ≤ c)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : 1 < b)
    (active : ∀ k, k ∈ [1,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (fit : d 1 * d b ≤ n)
    (alt : n^b * d b^c ≤ max (max (prefixValue r n b (d 1) (d b))
      (markedPair r n b (d 1) (d b))) (paired n b c (d 1) (d b)) ∨
      n^b * d b^c ≤ relationMaximum r n d) :
    relationMaximum r n d = formula r n b c (d 1) (d b) := by
  have left := max_le (prefix_lower size two pos ab active fit) (pair_lower pos ab active fit)
  have right := paired_lower size pos ab active fit
  have suffix := alt.elim (fun h => h.trans (max_le left right)) id
  exact le_antisymm (formula_upper size pos ab active fit) (max_le left (max_le suffix right))

theorem first_pair_field (size : r = b+c) (two : 2 ≤ c)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : 1 < b)
    (active : ∀ k, k ∈ [1,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (fit : d 1 * d b ≤ n) (K : Type*) [Field K] [Fintype K]
    (enough : r ≤ Fintype.card K) (eq : n = Fintype.card K * d b) :
    relationMaximum r n d = formula r n b c (d 1) (d b) := by
  obtain ⟨lo,hi,split⟩ := (active b).mp (by simp)
  have last := (FourTail.two_products pos ab active).2
  apply first_pair_exact size two pos ab active fit
  right
  have vol := Smaller.suffix_field_lower (d := d) (n := n) lo hi split K enough (by rwa [last])
  rwa [last, show r-b = c by omega] at vol

/-- The block construction reaches the first term under divisibility.
The other terms at the endpoint are attained unconditionally. -/
theorem first_pair_endpoint (rank : r = b+1)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : 1 < b)
    (active : ∀ k, k ∈ [1,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (fit : d 1 * d b ≤ n)
    (alt : d 1 * d b ∣ n ∨ n * (d 1*d b)^b ≤
      max (markedPair r n b (d 1) (d b)) (n^b * d b)) :
    relationMaximum r n d = formula r n b 1 (d 1) (d b) := by
  obtain ⟨hi,blocks,rest⟩ := endpoint_terms rank pos ab active fit
  refine le_antisymm (formula_upper rank pos ab active fit) (hi.trans (max_le ?_ le_rfl))
  rcases alt with dvd | cmp
  · rwa [Nat.div_mul_cancel dvd] at blocks
  exact cmp.trans rest

end Stars.FirstAny
