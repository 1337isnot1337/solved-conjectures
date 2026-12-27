import StarFirstDefs

/-!
# From two exposure costs to a marked term

Write P(j) for the degree product before level j. An exposure
with K−1 costs P(K) and g further costs P(j) is bounded by the
marked term at K when j−K ≤ g and g is positive.
-/
namespace Stars
open Finset

variable {r n K j g : ℕ} {d : ℕ → ℕ}

private theorem first_extra_power (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (last : ∀ k ∈ Ico 2 r, d k ≤ d (r-1)) (fit : blockProduct d 1 r ≤ n)
    (lo : 1 ≤ K) (hi : K < r) (kj : K ≤ j) (jr : j < r) (pg : 1 ≤ g) (gap : j-K ≤ g) :
    blockProduct d 1 j ^ g ≤ n^(g-1) * blockProduct d 1 (K+1) := by
  let c := d (r-1)
  have cp : 0 < c := pos _ (mem_Ico.mpr (by omega))
  have budget : blockProduct d 1 j * c ≤ n := by
    have tail : c ≤ blockProduct d j r := by
      apply single_le_prod _ (mem_Ico.mpr (by omega))
      intro k hk
      obtain ⟨jk, kr⟩ := mem_Ico.mp hk
      exact pos k (mem_Ico.mpr ⟨by omega, kr⟩)
    exact (Nat.mul_le_mul_left _ tail).trans
      ((prod_Ico_consecutive d (by omega : 1 ≤ j) jr.le).le.trans fit)
  have ratio : blockProduct d 1 j ≤ c^(g-1) * blockProduct d 1 (K+1) := by
    rcases le_total j (K+1) with short | long
    · exact (first_prefix_mono pos short hi).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos cp))
    have each (k) (hk : k ∈ Ico (K+1) j) : d k ≤ c := by
      obtain ⟨a,b⟩ := mem_Ico.mp hk
      exact last k (mem_Ico.mpr (by omega))
    have prod : blockProduct d (K+1) j ≤ c^(j-(K+1)) := by
      simpa [blockProduct] using prod_le_prod each
    rw [mul_comm]
    exact (prod_Ico_consecutive d (by omega : 1 ≤ K+1) long).ge.trans
      (Nat.mul_le_mul_left _ (prod.trans (Nat.pow_le_pow_right cp (by omega))))
  calc
    _ = blockProduct d 1 j ^ (g-1) * blockProduct d 1 j := by
      rw [← pow_succ, Nat.sub_add_cancel pg]
    _ ≤ _ := Nat.mul_le_mul_left _ ratio
    _ = (blockProduct d 1 j * c)^(g-1) * blockProduct d 1 (K+1) := by rw [mul_pow, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left budget _)

/-- All the extra coordinates beyond the first K can be paid for at
the full alphabet size while retaining one factor P(K+1). -/
theorem first_cost_bound (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (last : ∀ k ∈ Ico 2 r, d k ≤ d (r-1)) (fit : blockProduct d 1 r ≤ n)
    (lo : 2 ≤ K) (hi : K < r) (kj : K ≤ j) (jr : j < r)
    (pg : 1 ≤ g) (gap : j-K ≤ g) (count : K-1+g ≤ r) :
    n^(r-(K-1+g)) * blockProduct d 1 K ^ (K-1) * blockProduct d 1 j ^ g ≤
      markedTerm r n d K := by
  have extra := first_extra_power pos last fit (by omega : 1 ≤ K) hi kj jr pg gap
  refine (Nat.mul_le_mul_left _ extra).trans_eq ?_
  unfold markedTerm
  rw [← mul_assoc, mul_right_comm _ (blockProduct d 1 K ^ (K-1)),
    ← pow_add, show r-(K-1+g)+(g-1) = r-K by omega]

/-- If there is no first split, the marked terms are already dominated
by the suffix at the last level. -/
theorem first_marked_inactive {k : ℕ} (lo : 2 ≤ k) (hi : k < r)
    (pos : ∀ i ∈ Ico 1 r, 0 < d i) (last : ∀ i ∈ Ico 2 r, d i ≤ d (r-1))
    (fit : blockProduct d 1 r ≤ n) (split : ∃ i ∈ Ico 1 r, 1 < d i) (one : d 1 = 1) :
    markedTerm r n d k ≤ suffixMaximum r n d := by
  obtain ⟨i, mem, many⟩ := split
  obtain ⟨li, ir⟩ := mem_Ico.mp mem
  have ne : i ≠ 1 := by rintro rfl; omega
  have active := many.trans_le (last i (mem_Ico.mpr ⟨by omega, ir⟩))
  have cap : blockProduct d 1 k ^ (k-1) ≤ n^(k-2) := by
    have h := first_extra_power (K := 1) (j := k) (g := k-1)
      pos last fit le_rfl (by omega) (by omega) hi (by omega) le_rfl
    have init : blockProduct d 1 (1+1) = 1 := by
      rw [blockProduct, Nat.Ico_succ_singleton, prod_singleton, one]
    rwa [init, mul_one, Nat.sub_sub] at h
  have next := (first_prefix_mono pos hi le_rfl).trans fit
  have bound : markedTerm r n d k ≤ n^(r-1) := by
    unfold markedTerm
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ cap) next).trans_eq ?_
    rw [← pow_add, ← pow_succ, show r-k+(k-2)+1 = r-1 by omega]
  refine bound.trans (Finset.le_sup_of_le (b := r-1)
    (mem_filter.mpr ⟨mem_Ico.mpr (by omega), active⟩) ?_)
  have positive := blockProduct_pos (i := r-1) pos (by omega) le_rfl
  have np := (blockProduct_pos pos le_rfl le_rfl).trans_le fit
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (lt_min np positive))

end Stars
