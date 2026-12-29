import StarGreedyReduction
import StarPacking
import StarExtraSharp
import StarNestedSharp

/-! # All gaps above twice the last splitting level -/

namespace Stars.Extras
open Finset

variable {r n a b : ℕ} {d : ℕ → ℕ}

theorem all_gaps_rows (r : ℕ) : GreedyRows r := by
  apply greedy_rows_of_positive
  intro I X F q δ hq shift many
  exact sharp_rows I X F hq shift many

theorem all_gaps_nested (r : ℕ) : GreedyNested r := by
  intro I X F g δ hg shift many
  exact sharp_nested I X F hg shift many

/-- The upper bound for every positive gap. -/
theorem all_gaps_upper (n : ℕ) (rank : 2*b < r)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : a < b)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k) :
    relationMaximum r n d ≤ target r n a b (d a) (d b) :=
  greedy_upper n (all_gaps_rows r) (all_gaps_nested r) rank pos ab active

/-- Binomial comparison for the maximum obstructing relation. -/
theorem all_gaps_relation (rank : 2*b < r)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : a < b)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (fit : d a * d b ≤ n) :
    let G := target r n a b (d a) (d b)
    relationMaximum r n d ≤ G ∧
      G ≤ (a+1).choose (min (a+1) (b-a)) * relationMaximum r n d :=
  ⟨all_gaps_upper n rank pos ab active, packing_lower pos ab active fit⟩

/-- Binomial comparison for the generalized star Turán number. -/
theorem all_gaps_stars (rank : 2*b < r)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : a < b)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (fit : d a * d b ≤ n) (room : r ≤ n) :
    let G := target r n a b (d a) (d b)
    starMaximum r n d ≤ upperFactor r * G ∧
      G ≤ (a+1).choose (min (a+1) (b-a)) * (realizationFactor r * starMaximum r n d) := by
  obtain ⟨lo,hi,split⟩ := (active a).mp (by simp)
  have bounds := all_gaps_relation rank pos ab active fit
  have transfer := maxima_reduction r n d room pos ⟨a, mem_Ico.mpr ⟨lo,hi⟩,split⟩
  exact ⟨transfer.1.trans (Nat.mul_le_mul_left _ bounds.1),
    bounds.2.trans (Nat.mul_le_mul_left _ transfer.2)⟩

/-- When the restricted alphabet attains the larger term it is optimal. -/
theorem all_gaps_exact (rank : 2*b < r)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : a < b)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (fit : d a * d b ≤ n)
    (winner : n^(r-a-1) * (d a*d b)^(a+1-min (a+1) (b-a)) * d a^min (a+1) (b-a) ≤
      n^(r-b-1) * (d a*d b)^(b+1)) :
    relationMaximum r n d = n^(r-b-1) * (d a*d b)^(b+1) :=
  le_antisymm ((all_gaps_upper n rank pos ab active).trans (max_le le_rfl winner))
    (alphabet_lower pos ab active fit)

/-- If the second degree is itself the order of a sufficiently large
field, use it without any rounding loss. -/
theorem exact_field (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : a < b)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (fit : d a * d b ≤ n) (rank : 2*b < r)
    (K : Type*) [Field K] [Fintype K] (enough : a+1 ≤ d b) (eq : Fintype.card K = d b) :
    relationMaximum r n d = target r n a b (d a) (d b) := by
  apply le_antisymm (all_gaps_upper n rank pos ab active)
  have lower := field_lower pos ab active fit (le_refl 1) K (by omega) eq.le (by rw [eq,one_mul])
  simpa only [one_pow, one_mul] using lower

/-- Constant codewords attain the bound when the code dimension is one.
In dimension zero the covering bound is exact. -/
theorem exact_wide (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : a < b)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (fit : d a * d b ≤ n) (rank : 2*b < r) (wide : a ≤ b-a) :
    relationMaximum r n d = target r n a b (d a) (d b) := by
  apply le_antisymm (all_gaps_upper n rank pos ab active)
  rcases wide.eq_or_lt with eq | lt
  swap
  · simpa only [min_eq_left (show a+1 ≤ b-a by omega), Nat.choose_self, one_mul] using
      packing_lower pos ab active fit
  let f (x : Fin (d b)) (_ : Fin (a+1)) := x
  let C := univ.image f
  have dim : a+1-(b-a) = 1 := by omega
  have count : C.card = (Fintype.card (Fin (d b)))^(a+1-(b-a)) := by
    have inj : Function.Injective f := fun _ _ h => congrFun h 0
    rw [dim, pow_one]
    exact (card_image_of_injective _ inj).trans card_univ
  have code : Determines C (a+1-(b-a)) := by
    intro S size x hx y hy same
    obtain ⟨x, _, rfl⟩ := mem_image.mp hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hy
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < S.card by omega)
    exact congrArg f (show x = y from same z hz)
  have lower := code_lower pos ab active fit (le_refl 1)
    (Fintype.card_fin _).le (by simp) C code count
  simpa only [one_pow, one_mul] using lower

end Stars.Extras
