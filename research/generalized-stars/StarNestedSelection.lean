import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nested sizes in union-closed families

We strengthen the Frankl–Katona argument by requiring a further row
containing the intersection. The degree induction follows Bradač, Bucić and
Sudakov, *Turán numbers of sunflowers*, Proposition 6
(https://doi.org/10.1090/proc/16160). The reciprocal weights and use of a
maximal free set adapt the earlier proof in SuffixEntropy.lean.
-/

namespace Stars
open Finset

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

/-- The rows are I \ C i, indexed by i ∈ X, with repetitions allowed.
The rows indexed by Y have intersection of size |Y| - d, where |Y| ≥ d.
The extra row e contains this intersection. -/
def ExtraRow (I : Finset V) (X : Finset ι) (C : ι → Finset V) (d : ℕ) : Prop :=
  ∃ Y ⊆ X, Y.Nonempty ∧ (I \ Y.biUnion C).card + d = Y.card ∧
    ∃ e ∈ X \ Y, Disjoint (I \ Y.biUnion C) (C e)

omit [DecidableEq ι] in
/-- Count an incidence in column x with weight b / degree(x). -/
private theorem weighted_rows (I : Finset V) (X : Finset ι) (C : ι → Finset V)
    (a b : ℕ) (rows : ∀ i ∈ X, (I \ C i).Nonempty)
    (cap : ∀ i ∈ X, ∀ x ∈ I \ C i,
      a * (X.filter fun j => x ∉ C j).card ≤ b * (I \ C i).card) :
    X.card * a ≤ I.card * b := by
  let d (x : V) := (X.filter fun j => x ∉ C j).card
  let w (x : V) : ℚ := b / (d x : ℚ)
  have row (i : ι) (hi : i ∈ X) : (a : ℚ) ≤ ∑ x ∈ I, if x ∉ C i then w x else 0 := by
    rw [← sum_filter, filter_notMem_eq_sdiff]
    let k := (I \ C i).card
    have hk : (0 : ℚ) < k := Nat.cast_pos.mpr (card_pos.mpr (rows i hi))
    calc
      (a : ℚ) = ∑ _x ∈ I \ C i, (a : ℚ) / k := by
        rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ hk.ne']
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        have pos : 0 < d x := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, (mem_sdiff.mp hx).2⟩⟩
        apply (div_le_div_iff₀ hk (Nat.cast_pos.mpr pos)).mpr
        exact_mod_cast cap i hi x hx
  have col (x : V) : (∑ i ∈ X, if x ∉ C i then w x else 0) ≤ b := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    change (d x : ℚ) * (b / (d x : ℚ)) ≤ b
    by_cases zero : (d x : ℚ) = 0
    · simp [zero]
    rw [← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ zero]
  suffices (X.card : ℚ) * a ≤ (I.card : ℚ) * b by exact_mod_cast this
  calc
    (X.card : ℚ) * a = ∑ _i ∈ X, (a : ℚ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ X, ∑ x ∈ I, if x ∉ C i then w x else 0 := sum_le_sum row
    _ = ∑ x ∈ I, ∑ i ∈ X, if x ∉ C i then w x else 0 := sum_comm
    _ ≤ ∑ _x ∈ I, (b : ℚ) := sum_le_sum (fun x _ => col x)
    _ = (I.card : ℚ) * b := by rw [sum_const, nsmul_eq_mul]

variable {I : Finset V} {X : Finset ι} {C : ι → Finset V} {d : ℕ}

/-- Include the fixed row, decreasing the required shift on its columns. -/
private theorem restrict_row (fail : ¬ ExtraRow I X C (d + 1)) {i : ι} (hi : i ∈ X) :
    ¬ ExtraRow (I \ C i) (X.erase i) C d := by
  rintro ⟨Y, sub, _, count, e, he, disj⟩
  have fresh : i ∉ Y := fun h => (notMem_erase i X) (sub h)
  have ex := mem_erase.mp (mem_sdiff.mp he).1
  have lift : I \ (insert i Y).biUnion C = (I \ C i) \ Y.biUnion C := by
    rw [biUnion_insert]
    ext z
    simp [not_or, and_assoc]
  apply fail
  refine ⟨insert i Y, insert_subset_iff.mpr ⟨hi, sub.trans (erase_subset _ _)⟩,
    insert_nonempty _ _, ?_, e, ?_, ?_⟩
  · rw [lift, card_insert_of_notMem fresh]
    omega
  · exact mem_sdiff.mpr ⟨ex.2, fun h =>
      (mem_sdiff.mp he).2 ((mem_insert.mp h).resolve_left ex.1)⟩
  · rwa [lift]

/-- Through a fixed column x in the row the same shift applies on one
fewer column, since adjoining the fixed row restores precisely x. -/
private theorem restrict_column (fail : ¬ ExtraRow I X C d) {i : ι} (hi : i ∈ X)
    {x : V} (hx : x ∈ I \ C i) :
    ¬ ExtraRow ((I \ C i).erase x) ((X.filter fun j => x ∉ C j).erase i) C d := by
  rintro ⟨Y, sub, _, count, e, he, disj⟩
  let J := X.filter fun j => x ∉ C j
  have fresh : i ∉ Y := fun h => (notMem_erase i J) (sub h)
  have ex := mem_erase.mp (mem_sdiff.mp he).1
  have ec := mem_filter.mp ex.2
  have avoid : x ∉ Y.biUnion C := by
    intro mem
    obtain ⟨j, jy, xj⟩ := mem_biUnion.mp mem
    exact (mem_filter.mp (mem_of_mem_erase (sub jy))).2 xj
  have lift : I \ (insert i Y).biUnion C =
      insert x (((I \ C i).erase x) \ Y.biUnion C) := by
    rw [biUnion_insert]
    ext y
    by_cases eq : y = x
    · subst y
      simp [(mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2, avoid]
    simp [eq, not_or, and_assoc]
  apply fail
  refine ⟨insert i Y, insert_subset_iff.mpr ⟨hi,
    sub.trans ((erase_subset _ _).trans (filter_subset _ _))⟩,
    insert_nonempty _ _, ?_, e, ?_, ?_⟩
  · rw [lift, card_insert_of_notMem (fun h => (notMem_erase _ _) ((mem_sdiff.mp h).1)),
      card_insert_of_notMem fresh]
    omega
  · exact mem_sdiff.mpr ⟨ec.1, fun h =>
      (mem_sdiff.mp he).2 ((mem_insert.mp h).resolve_left ex.1)⟩
  · rw [lift, disjoint_insert_left]
    exact ⟨ec.2, disj⟩

private theorem nonempty_rows (fail : ¬ ExtraRow I X C 1) (small : ¬ X.card ≤ 1)
    (i : ι) (hi : i ∈ X) : (I \ C i).Nonempty := by
  obtain ⟨e, he⟩ := card_pos.mp (show 0 < (X.erase i).card by
    have := card_erase_add_one hi
    omega)
  apply nonempty_iff_ne_empty.mpr
  intro empty
  apply fail
  refine ⟨{i}, singleton_subset_iff.mpr hi, singleton_nonempty i, ?_, e, ?_, ?_⟩
  · simp [empty]
  · simpa [and_comm] using he
  · simp [empty]

/-- Failure at shift one permits at most two rows per column when I is nonempty. -/
theorem extra_row_shift_one (fail : ¬ ExtraRow I X C 1) : X.card ≤ max 1 (2 * I.card) := by
  induction I using Finset.strongInductionOn generalizing X with
  | _ I ih =>
    by_cases small : X.card ≤ 1
    · exact small.trans (le_max_left _ _)
    have rows := nonempty_rows fail small
    have bound : X.card * 1 ≤ I.card * 2 := by
      refine weighted_rows I X C 1 2 rows ?_
      intro i hi x hx
      have proper : (I \ C i).erase x ⊂ I :=
        Finset.ssubset_of_ssubset_of_subset (erase_ssubset hx) sdiff_subset
      have low := ih _ proper (restrict_column fail hi hx)
      have col : i ∈ X.filter fun j => x ∉ C j := mem_filter.mpr ⟨hi, (mem_sdiff.mp hx).2⟩
      have := card_erase_add_one col
      have := card_erase_add_one hx
      omega
    omega

/-- At shift two the first restriction bounds each row from below.
Unless some degree attains k + 2 in a row of size k, the weighted
incidence count is too small for the number of rows. -/
private theorem saturated_incidence (fail : ¬ ExtraRow I X C 2)
    (many : I.card + 2 ≤ X.card) (large : 3 ≤ X.card) :
    ∃ i ∈ X, ∃ x ∈ I \ C i,
      (I \ C i).card + 2 ≤ (X.filter fun j => x ∉ C j).card := by
  have half (i : ι) (hi : i ∈ X) : X.card - 1 ≤ 2 * (I \ C i).card := by
    have le := extra_row_shift_one (restrict_row fail hi)
    have := card_erase_add_one hi
    omega
  have rows (i : ι) (hi : i ∈ X) : (I \ C i).Nonempty := by
    have := half i hi
    exact card_pos.mp (by omega)
  by_contra! low
  have bound : X.card * (X.card - 1) ≤ I.card * (X.card + 1) := by
    refine weighted_rows I X C _ _ rows ?_
    intro i hi x hx
    have deg := low i hi x hx
    have step := Nat.mul_le_mul_left (X.card - 1) (show
      (X.filter fun j => x ∉ C j).card ≤ (I \ C i).card + 1 by omega)
    apply step.trans
    have eq : X.card + 1 = X.card - 1 + 2 := by omega
    rw [eq, Nat.mul_add, Nat.add_mul, Nat.mul_one]
    exact Nat.add_le_add_left (half i hi) _
  have eq : X.card - 1 + 1 = X.card := by omega
  nlinarith [Nat.mul_le_mul_right (X.card + 1) many]

private theorem extra_row_shift_two (fail : ¬ ExtraRow I X C 2)
    (many : I.card + 2 ≤ X.card) :
    X.card = I.card + 2 ∧ ∀ i ∈ X, Disjoint I (C i) := by
  induction I using Finset.strongInductionOn generalizing X with
  | _ I ih =>
    by_cases large : 3 ≤ X.card
    swap
    · have empty : I = ∅ := card_eq_zero.mp (by omega)
      exact ⟨by omega, fun i _ => by simp [empty]⟩
    let J (x : V) := X.filter fun j => x ∉ C j
    have through (i : ι) (hi : i ∈ X) (x : V) (hx : x ∈ I \ C i)
        (sat : (I \ C i).card + 2 ≤ (J x).card) :
        (J x).card = (I \ C i).card + 2 ∧
        ∀ j ∈ J x, Disjoint (I \ C i) (C j) := by
      have ix : i ∈ J x := mem_filter.mpr ⟨hi, (mem_sdiff.mp hx).2⟩
      have proper : (I \ C i).erase x ⊂ I :=
        Finset.ssubset_of_ssubset_of_subset (erase_ssubset hx) sdiff_subset
      have dx := card_erase_add_one ix
      have dk := card_erase_add_one hx
      obtain ⟨size, full⟩ := ih _ proper (X := (J x).erase i)
        (restrict_column fail hi hx) (by omega)
      refine ⟨by omega, ?_⟩
      intro j hj
      refine disjoint_left.mpr ?_
      intro y hy hyj
      by_cases eq : j = i
      · subst j
        exact (mem_sdiff.mp hy).2 hyj
      have ne : y ≠ x := fun h => (mem_filter.mp hj).2 (h ▸ hyj)
      exact disjoint_left.mp (full j (mem_erase.mpr ⟨eq, hj⟩))
        (mem_erase.mpr ⟨ne, hy⟩) hyj
    obtain ⟨i, hi, x, hx, sat⟩ := saturated_incidence fail many large
    obtain ⟨size, full⟩ := through i hi x hx sat
    -- Every column of this row has exactly the same set of indices.
    have equal (y : V) (hy : y ∈ I \ C i) : J x = J y := by
      have sub : J x ⊆ J y := by
        intro j hj
        exact mem_filter.mpr ⟨(mem_filter.mp hj).1, disjoint_left.mp (full _ hj) hy⟩
      have cap := (through i hi y hy (size.ge.trans (card_le_card sub))).1
      exact eq_of_subset_of_card_le sub (cap.trans size.symm).le
    -- Every other row meets the fixed row, so belongs to this index set.
    have all : J x = X := by
      refine Subset.antisymm (filter_subset _ _) ?_
      intro j hj
      by_cases eq : j = i
      · subst j
        exact mem_filter.mpr ⟨hi, (mem_sdiff.mp hx).2⟩
      have := card_erase_add_one hi
      obtain ⟨y, hy⟩ := nonempty_rows (restrict_row fail hi)
        (by omega) j (mem_erase.mpr ⟨eq, hj⟩)
      rw [equal y (mem_sdiff.mp hy).1]
      exact mem_filter.mpr ⟨hj, (mem_sdiff.mp hy).2⟩
    rw [all] at size full
    have whole : I \ C i = I := eq_of_subset_of_card_le sdiff_subset (by omega)
    rw [whole] at size full
    exact ⟨size, full⟩

/-- If a selection with an extra row fails at shift d ≥ 2 and there
are at least |I| + d rows, then there are exactly |I| + d rows and each
is all of I. This obstruction is sharp, since selecting |I| + d rows
then leaves no extra index. -/
theorem extra_row_rigidity (shift : 2 ≤ d) (many : I.card + d ≤ X.card)
    (fail : ¬ ExtraRow I X C d) :
    X.card = I.card + d ∧ ∀ i ∈ X, Disjoint I (C i) := by
  induction d, shift using Nat.le_induction generalizing I X with
  | base => exact extra_row_shift_two fail many
  | succ d hd ih =>
    have step (i : ι) (hi : i ∈ X) : X.card = I.card + (d + 1) ∧ I \ C i = I := by
      have sub : I \ C i ⊆ I := sdiff_subset
      have := card_le_card sub
      have := card_erase_add_one hi
      have size := (ih (I := I \ C i) (X := X.erase i) (by omega) (restrict_row fail hi)).1
      exact ⟨by omega, eq_of_subset_of_card_le sub (by omega)⟩
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < X.card by omega)
    refine ⟨(step _ hi).1, ?_⟩
    intro j hj
    rw [← (step j hj).2]
    exact disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2

/-- A strict surplus of rows always gives a selection with an extra row. -/
theorem extra_row (I : Finset V) (X : Finset ι) (C : ι → Finset V) (d : ℕ)
    (shift : 2 ≤ d) (many : I.card + d < X.card) : ExtraRow I X C d := by
  by_contra fail
  exact many.ne (extra_row_rigidity shift many.le fail).1.symm

/-- Representatives of points outside a maximal free set. This is the
same construction as in the exact-size selection proof in SuffixEntropy. -/
private theorem free_representatives (Ω : Finset V) (b : ℕ) (Good : Finset V → Prop)
    (pieces : ∀ P ⊆ Ω, P.card = b → ∃ T ⊆ P, T.Nonempty ∧ Good T) :
    ∃ I ⊆ Ω, I.card < b ∧ ∃ F : V → Finset V,
      ∀ x ∈ Ω \ I, x ∈ F x ∧ F x ⊆ insert x I ∧ Good (F x) := by
  classical
  let free (S : Finset V) := ¬ ∃ T ⊆ S, T.Nonempty ∧ Good T
  have empty : free ∅ := by simp [free]
  obtain ⟨I, hi, maximal⟩ := exists_max_image (Ω.powerset.filter free) card
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), empty⟩⟩
  obtain ⟨mem, none⟩ := mem_filter.mp hi
  have sub := mem_powerset.mp mem
  have small : I.card < b := by
    by_contra! many
    obtain ⟨P, pin, size⟩ := exists_subset_card_eq many
    obtain ⟨T, tin, ne, good⟩ := pieces _ (pin.trans sub) size
    exact none ⟨T, tin.trans pin, ne, good⟩
  refine ⟨I, sub, small, ?_⟩
  refine (Classical.skolem (p := fun x (A : Finset V) =>
    x ∈ Ω \ I → x ∈ A ∧ A ⊆ insert x I ∧ Good A)).mp ?_
  intro x
  by_cases hx : x ∈ Ω \ I
  swap
  · exact ⟨∅, fun h => (hx h).elim⟩
  obtain ⟨xΩ, xi⟩ := mem_sdiff.mp hx
  have grow : ¬ free (insert x I) := by
    intro larger
    have le := maximal (insert x I) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨xΩ, sub⟩), larger⟩)
    rw [card_insert_of_notMem xi] at le
    omega
  obtain ⟨A, ain, ne, good⟩ := not_not.mp grow
  refine ⟨A, fun _ => ⟨?_, ain, good⟩⟩
  by_contra xa
  refine none ⟨A, ?_, ne, good⟩
  intro y hy
  exact (mem_insert.mp (ain hy)).resolve_left (fun eq => xa (eq ▸ hy))

/-- On b + c points with b < c, if every b-set contains a nonempty
member of the family, then there are nested members of sizes c and c + 1. -/
theorem select_nested (Ω : Finset V) (b c : ℕ) (size : Ω.card = b + c) (lt : b < c)
    (Good : Finset V → Prop) (empty : Good ∅)
    (join : ∀ {S T}, Good S → Good T → Good (S ∪ T))
    (pieces : ∀ P ⊆ Ω, P.card = b → ∃ T ⊆ P, T.Nonempty ∧ Good T) :
    ∃ S ⊆ Ω, S.card = c ∧ Good S ∧ ∃ y ∈ Ω \ S, Good (insert y S) := by
  obtain ⟨I, sub, small, F, cover⟩ := free_representatives Ω b Good pieces
  have many : I.card + (c - I.card) < (Ω \ I).card := by
    rw [card_sdiff_of_subset sub]
    omega
  obtain ⟨Y, out, _, count, e, he, disj⟩ :=
    extra_row I (Ω \ I) F (c - I.card) (by omega) many
  let S := Y.biUnion F
  have good : Good S := by
    change Good (Y.biUnion F)
    suffices ∀ Z ⊆ Y, Good (Z.biUnion F) from this _ (Subset.refl Y)
    intro Z
    induction Z using Finset.induction_on with
    | empty => simpa using fun _ : (∅ : Finset V) ⊆ Y => empty
    | @insert x Z _ ih =>
      intro inc
      obtain ⟨xy, zy⟩ := insert_subset_iff.mp inc
      rw [biUnion_insert]
      exact join (cover _ (out xy)).2.2 (ih zy)
  have low : Y ⊆ S := fun x hx => mem_biUnion.mpr ⟨x, hx, (cover _ (out hx)).1⟩
  have high : S ⊆ Y ∪ I := by
    refine biUnion_subset.mpr ?_
    intro x hx
    exact (cover _ (out hx)).2.1.trans
      (insert_subset_iff.mpr ⟨mem_union_left _ hx, subset_union_right⟩)
  have full : S ∪ I = Y ∪ I := Subset.antisymm (union_subset high subset_union_right)
    (union_subset (low.trans subset_union_left) subset_union_right)
  have sep : Disjoint Y I := disjoint_left.mpr fun _ hy => (mem_sdiff.mp (out hy)).2
  have total := card_union_of_disjoint
    (show Disjoint S (I \ S) from disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha)
  rw [union_sdiff_self_eq_union, full, card_union_of_disjoint sep] at total
  change (I \ S).card + (c - I.card) = Y.card at count
  obtain ⟨outside, fresh⟩ := mem_sdiff.mp he
  obtain ⟨eΩ, ei⟩ := mem_sdiff.mp outside
  obtain ⟨ee, inside, member⟩ := cover e outside
  have es : e ∉ S := fun h => ei ((mem_union.mp (high h)).resolve_left fresh)
  have lift : F e ∪ S = insert e S := by
    refine Subset.antisymm (union_subset ?_ (subset_insert _ _))
      (insert_subset_iff.mpr ⟨mem_union_left _ ee, subset_union_right⟩)
    intro y hy
    rcases mem_insert.mp (inside hy) with eq | yi
    · exact mem_insert.mpr (Or.inl eq)
    apply mem_insert_of_mem
    by_contra ys
    exact disjoint_left.mp disj (mem_sdiff.mpr ⟨yi, ys⟩) hy
  refine ⟨S, high.trans (union_subset (out.trans sdiff_subset) sub), by omega,
    good, e, mem_sdiff.mpr ⟨eΩ, es⟩, ?_⟩
  rw [← lift]
  exact join member good

end Stars
