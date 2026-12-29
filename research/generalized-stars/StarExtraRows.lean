import StarNestedSelection

/-!
# Intersections with several extra rows

Rows are the complements I \ C i used in StarNestedSelection.lean.
Restrictions to one row or to the rows through a column keep all the
extra indices distinct. The degree induction and reciprocal weights
extend the Frankl–Katona argument in that file.
-/

namespace Stars
open Finset

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

/-- Select a nonempty Y with intersection of size |Y| - d and a
disjoint set E of q further indices whose rows contain the intersection. -/
def ExtraRows (I : Finset V) (X : Finset ι) (C : ι → Finset V) (q d : ℕ) : Prop :=
  ∃ Y ⊆ X, Y.Nonempty ∧ (I \ Y.biUnion C).card + d = Y.card ∧
    ∃ E ⊆ X \ Y, E.card = q ∧ ∀ e ∈ E, Disjoint (I \ Y.biUnion C) (C e)

namespace Extras
variable {I : Finset V} {X : Finset ι} {C : ι → Finset V} {q d : ℕ}

theorem one (ok : ExtraRow I X C d) : ExtraRows I X C 1 d := by
  obtain ⟨Y, sub, ne, size, e, he, disj⟩ := ok
  exact ⟨Y, sub, ne, size, {e}, singleton_subset_iff.mpr he, card_singleton _,
    by simpa using disj⟩

theorem restrict_row (fail : ¬ ExtraRows I X C q (d+1)) {i : ι} (hi : i ∈ X) :
    ¬ ExtraRows (I \ C i) (X.erase i) C q d := by
  rintro ⟨Y, sub, _, count, E, inside, size, disj⟩
  have fresh : i ∉ Y := fun h => (notMem_erase i X) (sub h)
  have lift : I \ (insert i Y).biUnion C = (I \ C i) \ Y.biUnion C := by
    rw [biUnion_insert]
    ext z
    simp [not_or, and_assoc]
  apply fail
  refine ⟨insert i Y, insert_subset_iff.mpr ⟨hi, sub.trans (erase_subset _ _)⟩,
    insert_nonempty _ _, ?_, E, ?_, size, ?_⟩
  · rw [lift, card_insert_of_notMem fresh]
    omega
  · intro e he
    obtain ⟨ex, ey⟩ := mem_sdiff.mp (inside he)
    obtain ⟨ei, ex⟩ := mem_erase.mp ex
    exact mem_sdiff.mpr ⟨ex, fun h => ey ((mem_insert.mp h).resolve_left ei)⟩
  · rwa [lift]

theorem restrict_column (fail : ¬ ExtraRows I X C q d) {i : ι} (hi : i ∈ X)
    {x : V} (hx : x ∈ I \ C i) :
    ¬ ExtraRows ((I \ C i).erase x) ((X.filter fun j => x ∉ C j).erase i) C q d := by
  rintro ⟨Y, sub, _, count, E, inside, size, disj⟩
  let J := X.filter fun j => x ∉ C j
  have fresh : i ∉ Y := fun h => (notMem_erase i J) (sub h)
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
    insert_nonempty _ _, ?_, E, ?_, size, ?_⟩
  · rw [lift, card_insert_of_notMem (fun h => (notMem_erase _ _) ((mem_sdiff.mp h).1)),
      card_insert_of_notMem fresh]
    omega
  · intro e he
    obtain ⟨ex, ey⟩ := mem_sdiff.mp (inside he)
    obtain ⟨ei, ex⟩ := mem_erase.mp ex
    exact mem_sdiff.mpr ⟨(mem_filter.mp ex).1, fun h => ey ((mem_insert.mp h).resolve_left ei)⟩
  · intro e he
    rw [lift, disjoint_insert_left]
    exact ⟨(mem_filter.mp (mem_of_mem_erase (mem_sdiff.mp (inside he)).1)).2, disj _ he⟩

/-- Full rows need |I|+d indices for the selection, leaving fewer than q. -/
theorem full_bound (hd : 1 ≤ d) (fail : ¬ ExtraRows I X C q d)
    (full : ∀ i ∈ X, Disjoint I (C i)) : X.card < I.card+d+q := by
  by_contra! large
  obtain ⟨Y, sub, size⟩ := exists_subset_card_eq
    (show I.card+d ≤ X.card by omega)
  obtain ⟨E, out, count⟩ := exists_subset_card_eq
    (show q ≤ (X \ Y).card by rw [card_sdiff_of_subset sub]; omega)
  have sep : Disjoint I (Y.biUnion C) := by
    refine disjoint_left.mpr ?_
    intro x hx mem
    obtain ⟨i, hi, inside⟩ := mem_biUnion.mp mem
    exact disjoint_left.mp (full _ (sub hi)) hx inside
  apply fail
  refine ⟨Y, sub, card_pos.mp (by omega), ?_, E, out, count, ?_⟩
  · rw [sdiff_eq_self_of_disjoint sep, size]
  · rw [sdiff_eq_self_of_disjoint sep]
    exact fun e he => full _ (mem_sdiff.mp (out he)).1

/-- Any d rows meet, since an empty intersection would work with
arbitrary extra indices. -/
theorem meet (hd : 1 ≤ d) (many : d+q ≤ X.card) (fail : ¬ ExtraRows I X C q d)
    {S : Finset ι} (sub : S ⊆ X) (small : S.card ≤ d) :
    (I \ S.biUnion C).Nonempty := by
  obtain ⟨Y, sy, yx, size⟩ := exists_subsuperset_card_eq sub small (by omega)
  obtain ⟨E, out, count⟩ := exists_subset_card_eq
    (show q ≤ (X \ Y).card by rw [card_sdiff_of_subset yx]; omega)
  by_contra empty
  have zero : I \ Y.biUnion C = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro x hx
    obtain ⟨xi, left⟩ := mem_sdiff.mp hx
    apply empty
    refine ⟨x, mem_sdiff.mpr ⟨xi, ?_⟩⟩
    intro hit
    obtain ⟨i, hi, mem⟩ := mem_biUnion.mp hit
    exact left (mem_biUnion.mpr ⟨i, sy hi, mem⟩)
  exact fail ⟨Y, yx, card_pos.mp (by omega), by simp [zero, size],
    E, out, count, by simp [zero]⟩

/-- If every column degree at a row of size k were less than kN/h,
that row would contribute more than h when each incidence in column x
has weight N / degree(x). Every column contributes at most N. -/
theorem heavy (hd : 1 ≤ d) (many : d+q ≤ X.card) (fail : ¬ ExtraRows I X C q d) :
    ∃ i ∈ X, ∃ x ∈ I \ C i,
      X.card * (I \ C i).card ≤ I.card * (X.filter fun j => x ∉ C j).card := by
  have ne : X.Nonempty := card_pos.mp (by omega)
  let D (x : V) := (X.filter fun j => x ∉ C j).card
  let w (x : V) : ℚ := X.card / (D x : ℚ)
  by_contra! low
  have row (i : ι) (hi : i ∈ X) :
      (I.card : ℚ) < ∑ x ∈ I, if x ∉ C i then w x else 0 := by
    have live : (I \ C i).Nonempty := by
      simpa using meet hd many fail (singleton_subset_iff.mpr hi) (by simpa using hd)
    rw [← sum_filter, filter_notMem_eq_sdiff]
    let k := (I \ C i).card
    have hk : (0 : ℚ) < k := Nat.cast_pos.mpr (card_pos.mpr live)
    calc
      (I.card : ℚ) = ∑ _x ∈ I \ C i, (I.card : ℚ) / k := by
        rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ hk.ne']
      _ < _ := by
        refine sum_lt_sum_of_nonempty live ?_
        intro x hx
        have pos : 0 < D x := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, (mem_sdiff.mp hx).2⟩⟩
        apply (div_lt_div_iff₀ hk (Nat.cast_pos.mpr pos)).mpr
        exact_mod_cast low i hi x hx
  have col (x : V) : (∑ i ∈ X, if x ∉ C i then w x else 0) ≤ X.card := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    change (D x : ℚ) * (X.card / (D x : ℚ)) ≤ X.card
    by_cases zero : (D x : ℚ) = 0
    · simp [zero]
    rw [← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ zero]
  refine (lt_irrefl (X.card * (I.card : ℚ))) ?_
  calc
    (X.card : ℚ) * I.card = ∑ _i ∈ X, (I.card : ℚ) := by rw [sum_const, nsmul_eq_mul]
    _ < ∑ i ∈ X, ∑ x ∈ I, if x ∉ C i then w x else 0 := sum_lt_sum_of_nonempty ne row
    _ = ∑ x ∈ I, ∑ i ∈ X, if x ∉ C i then w x else 0 := sum_comm
    _ ≤ ∑ _x ∈ I, (X.card : ℚ) := sum_le_sum (fun x _ => col x)
    _ = (X.card : ℚ) * I.card := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem shift_one (fail : ¬ ExtraRows I X C q 1) :
    X.card ≤ max q ((q+1)*I.card) := by
  induction I using Finset.strongInductionOn generalizing X with
  | _ I ih =>
    by_cases small : X.card ≤ q
    · exact small.trans (le_max_left _ _)
    obtain ⟨i, hi, x, hx, weight⟩ := heavy le_rfl (by omega) fail
    have col : i ∈ X.filter fun j => x ∉ C j := mem_filter.mpr ⟨hi, (mem_sdiff.mp hx).2⟩
    have proper : (I \ C i).erase x ⊂ I :=
      Finset.ssubset_of_ssubset_of_subset (erase_ssubset hx) sdiff_subset
    have cap : (X.filter fun j => x ∉ C j).card ≤ (q+1)*(I \ C i).card := by
      have low := ih _ proper (restrict_column fail hi hx)
      have := card_erase_add_one col
      rw [← card_erase_add_one hx, Nat.mul_add, Nat.mul_one]
      omega
    refine le_trans ?_ (le_max_right _ _)
    apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr (show (I \ C i).Nonempty from ⟨x,hx⟩))
    exact weight.trans ((Nat.mul_le_mul_left _ cap).trans_eq (by ac_rfl))

end Extras
end Stars
