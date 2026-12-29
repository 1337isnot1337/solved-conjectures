import StarExtraRows

/-!
# Saturated columns and short rows

Keep only the combinatorial part of the descent in StarExtraBound.
Its numerical hypothesis says that a sufficiently large restriction
through a heavy column must have all rows full. This forces the column
degree below the threshold and rules out a column in every row.
-/

namespace Stars.Extras.Sharp
open Finset

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    {I : Finset V} {X : Finset ι} {C : ι → Finset V} {q d : ℕ}

/-- A row of size at most d could be intersected with one further row
for each of its columns, leaving an empty intersection in at most d+1
steps. A common column would already violate the degree bound. -/
private theorem row_size (many : I.card+q+d ≤ X.card) (ph : 0 < I.card)
    (fail : ¬ ExtraRows I X C q (d+1))
    (low : ∀ i ∈ X, ∀ x ∈ I \ C i,
      X.card*(I \ C i).card ≤ I.card*(X.filter fun j => x ∉ C j).card →
      (X.filter fun j => x ∉ C j).card < (I \ C i).card+q+d)
    (i : ι) (hi : i ∈ X) : d+1 ≤ (I \ C i).card := by
  have miss (x : V) : ∃ j ∈ X, x ∈ I \ C i → x ∈ C j := by
    by_cases hx : x ∈ I \ C i
    · by_contra none
      have common : (X.filter fun j => x ∉ C j) = X :=
        filter_eq_self.mpr (fun j hj h => none ⟨j, hj, fun _ => h⟩)
      have small : (I \ C i).card ≤ I.card := card_le_card sdiff_subset
      have deg := low i hi x hx (by rw [common, Nat.mul_comm I.card]; exact Nat.mul_le_mul_left _ small)
      rw [common] at deg
      omega
    exact ⟨i, hi, fun h => (hx h).elim⟩
  choose f inX omitCol using miss
  let S := insert i ((I \ C i).image f)
  have sub : S ⊆ X := by
    refine insert_subset_iff.mpr ⟨hi, ?_⟩
    intro j hj
    obtain ⟨x, _, rfl⟩ := mem_image.mp hj
    exact inX x
  by_contra! short
  have small : S.card ≤ d+1 := (card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans (by omega)) _)
  obtain ⟨x, hx⟩ := meet (by omega) (by omega) fail sub small
  obtain ⟨xi, out⟩ := mem_sdiff.mp hx
  have row : x ∈ I \ C i :=
    mem_sdiff.mpr ⟨xi, fun h => out (mem_biUnion.mpr ⟨i, mem_insert_self .., h⟩)⟩
  exact out (mem_biUnion.mpr ⟨f x, mem_insert_of_mem (mem_image_of_mem f row), omitCol x row⟩)

/-- If the large column restrictions are full, every heavy incidence
has subthreshold degree, and every row has at least d+1 columns. -/
theorem column_bounds (hd : 1 ≤ d) (many : I.card+q+d ≤ X.card)
    (fail : ¬ ExtraRows I X C q (d+1)) (bad : ¬ ∀ i ∈ X, Disjoint I (C i))
    (children : ∀ i ∈ X, ∀ x ∈ I \ C i,
      X.card*(I \ C i).card ≤ I.card*(X.filter fun j => x ∉ C j).card →
      (I \ C i).card+q+d ≤ (X.filter fun j => x ∉ C j).card →
      ∀ j ∈ (X.filter fun j => x ∉ C j).erase i, Disjoint ((I \ C i).erase x) (C j)) :
    (∀ i ∈ X, d+1 ≤ (I \ C i).card) ∧
    (∀ i ∈ X, ∀ x ∈ I \ C i,
      X.card*(I \ C i).card ≤ I.card*(X.filter fun j => x ∉ C j).card →
      (X.filter fun j => x ∉ C j).card < (I \ C i).card+q+d) := by
  have ph : 0 < I.card := by
    by_contra! small
    have empty : I = ∅ := card_eq_zero.mp (by omega)
    exact bad (by simp [empty])
  refine (fun low => ⟨row_size many ph fail low, low⟩) ?_
  intro i hi x hx weight
  by_contra! big
  let J (y : V) := X.filter fun j => y ∉ C j
  have through (y : V) (hy : y ∈ I \ C i) (le : (J x).card ≤ (J y).card) :
      (J y).card = (I \ C i).card+q+d ∧
      ∀ j ∈ J y, Disjoint (I \ C i) (C j) := by
    have iy : i ∈ J y := mem_filter.mpr ⟨hi, (mem_sdiff.mp hy).2⟩
    have count := card_erase_add_one iy
    have cut := card_erase_add_one hy
    have high := big.trans le
    have smaller : ¬ ExtraRows ((I \ C i).erase y) ((J y).erase i) C q (d+1) :=
      restrict_column fail hi hy
    have full := children i hi y hy (weight.trans (Nat.mul_le_mul_left _ le)) high
    have cap := full_bound (by omega) smaller full
    refine ⟨by omega, ?_⟩
    intro j hj
    refine disjoint_left.mpr ?_
    intro z hz hzj
    by_cases eq : j = i
    · subst j
      exact (mem_sdiff.mp hz).2 hzj
    have ne : z ≠ y := fun h => (mem_filter.mp hj).2 (h ▸ hzj)
    exact disjoint_left.mp (full j (mem_erase.mpr ⟨eq, hj⟩))
      (mem_erase.mpr ⟨ne, hz⟩) hzj
  obtain ⟨size, full⟩ := through x hx le_rfl
  have equal (y : V) (hy : y ∈ I \ C i) : J x = J y := by
    have sub : J x ⊆ J y := by
      intro j hj
      exact mem_filter.mpr ⟨(mem_filter.mp hj).1, disjoint_left.mp (full _ hj) hy⟩
    have cap := (through y hy (card_le_card sub)).1
    exact eq_of_subset_of_card_le sub (cap.trans size.symm).le
  have all : J x = X := by
    refine Subset.antisymm (filter_subset _ _) ?_
    intro j hj
    have sub : ({i,j} : Finset ι) ⊆ X := insert_subset_iff.mpr ⟨hi, singleton_subset_iff.mpr hj⟩
    have small : ({i,j} : Finset ι).card ≤ d+1 :=
      (card_insert_le _ _).trans (by rw [card_singleton]; omega)
    obtain ⟨y, hy⟩ := meet (by omega) (by omega) fail sub small
    obtain ⟨yi, out⟩ := mem_sdiff.mp hy
    have left : y ∉ C i := fun h => out (mem_biUnion.mpr ⟨i, by simp, h⟩)
    have right : y ∉ C j := fun h => out (mem_biUnion.mpr ⟨j, by simp, h⟩)
    rw [equal y (mem_sdiff.mpr ⟨yi,left⟩)]
    exact mem_filter.mpr ⟨hj,right⟩
  rw [all] at size full
  have whole : I \ C i = I := eq_of_subset_of_card_le sdiff_subset (by omega)
  rw [whole] at full
  exact bad full

end Stars.Extras.Sharp
