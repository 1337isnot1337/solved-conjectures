import StarFirst
import SuffixSmallerBoundsLower

/-!
# Splits at the first and last levels

Specialize the bound of StarFirst to the two active levels 1 and b.
Before b the marked terms decrease with their size, and the term at
b is at most the first suffix volume. The two suffix constructions
come from SuffixSmallerBoundsLower.
-/

namespace Stars.FirstAny
open Finset

variable {r n b : ℕ} {d : ℕ → ℕ}

private theorem last_products (rank : r = b+1) (low : 3 ≤ b)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (active : ∀ k, k ∈ [1,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k) :
    (∀ k ∈ Ico 2 r, d k ≤ d (r-1)) ∧
    (∀ k, 2 ≤ k → k ≤ b → blockProduct d 1 k = d 1) ∧
    blockProduct d 1 r = d 1 * d b := by
  have unit (k) (lo : 2 ≤ k) (hi : k < b) : d k = 1 := by
    have hp := pos k (mem_Ico.mpr (by omega))
    by_contra ne
    have step := (active k).mpr ⟨by omega, by omega, by omega⟩
    simp [show k ≠ 1 by omega, hi.ne] at step
  have pref (k) (lo : 2 ≤ k) (hi : k ≤ b) : blockProduct d 1 k = d 1 := by
    refine prod_eq_single 1 ?_ (fun h => (h (mem_Ico.mpr (by omega))).elim)
    intro j hj ne
    obtain ⟨jl,jh⟩ := mem_Ico.mp hj
    exact unit j (by omega) (by omega)
  refine ⟨?_, pref, ?_⟩
  · intro k hk
    obtain ⟨lo,hi⟩ := mem_Ico.mp hk
    rw [show r-1 = b by omega]
    rcases (show k ≤ b by omega).eq_or_lt with eq | lt
    · exact eq ▸ le_rfl
    rw [unit k lo lt]
    exact pos b (mem_Ico.mpr (by omega))
  have last : blockProduct d b r = d b := by
    rw [blockProduct, rank, Nat.Ico_succ_singleton, prod_singleton]
  have join : blockProduct d 1 b * blockProduct d b r = blockProduct d 1 r :=
    prod_Ico_consecutive d (by omega) (by omega)
  rw [← join, pref b (by omega) le_rfl, last]

/-- Evaluation of the earlier first-level formula when the only other
active degree is the last one, at level b ≥ 3. -/
theorem last_formula (rank : r = b+1) (low : 3 ≤ b) (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (active : ∀ k, k ∈ [1,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k) (fit : d 1 * d b ≤ n) :
    firstMaximum r n d =
      max (max (n^(r-b) * (d 1*d b)^b) (n^(r-2) * d 1^2)) (n^b * d b) := by
  obtain ⟨_,pref,full⟩ := last_products rank low pos active
  have budget := full.le.trans fit
  have factor : d 1 ≤ d 1 * d b := Nat.le_mul_of_pos_right _ (pos b (mem_Ico.mpr (by omega)))
  have last : blockProduct d b r = d b := by
    rw [blockProduct, rank, Nat.Ico_succ_singleton, prod_singleton]
  have splits : ((Ico 1 r).filter fun i => 1 < d i) = {1,b} := by
    ext i
    simp [and_assoc, ← active i]
  have marked (k) (lo : 2 ≤ k) (hi : k < b) :
      markedTerm r n d k = n^(r-k) * d 1^k := by
    rw [markedTerm, pref k lo hi.le, pref (k+1) (by omega) hi, mul_assoc, ← pow_succ,
      Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [firstMaximum, ite_eq_left budget, suffixMaximum_of_fits pos budget, splits, sup_insert,
    sup_singleton, full, last, show r-1 = b by omega, show r-b = 1 by omega, pow_one, pow_one,
    max_right_comm]
  apply congrArg (fun t => max t (n^b * d b))
  refine le_antisymm (max_le (le_max_left _ _) (Finset.sup_le ?_)) (max_le_max le_rfl ?_)
  · intro k hk
    obtain ⟨lo,hi⟩ := mem_Ico.mp hk
    rcases (show k ≤ b by omega).eq_or_lt with eq | lt
    · subst k
      rw [markedTerm, pref b lo le_rfl, ← rank, full, mul_assoc, show r-b = 1 by omega, pow_one]
      refine le_max_of_le_left (Nat.mul_le_mul_left _ ?_)
      refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left factor (b-1))).trans_eq ?_
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ b)]
    rw [marked k lo lt]
    apply le_max_of_le_right
    calc
      _ = n^(r-k) * d 1^(k-2) * d 1^2 := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel lo]
      _ ≤ n^(r-k) * n^(k-2) * d 1^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (factor.trans fit) _))
      _ = _ := by rw [← pow_add, show r-k+(k-2) = r-2 by omega]
  rw [← marked 2 le_rfl low]
  exact le_sup (f := markedTerm r n d) (mem_Ico.mpr (by omega))

/-- Bounds for the relation maximum at the endpoint r = b+1. -/
theorem last_bounds (rank : r = b+1) (low : 3 ≤ b) (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (active : ∀ k, k ∈ [1,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k) (fit : d 1 * d b ≤ n) :
    let H := max (max (n^(r-b) * (d 1*d b)^b) (n^(r-2) * d 1^2)) (n^b * d b)
    relationMaximum r n d ≤ H ∧ H ≤ (2*r)^b * relationMaximum r n d := by
  obtain ⟨last,_,full⟩ := last_products rank low pos active
  have budget := full.le.trans fit
  have split : ∃ i ∈ Ico 1 r, 1 < d i :=
    ⟨1,mem_Ico.mpr (by omega),((active 1).mp (by simp)).2.2⟩
  have eq := last_formula rank low pos active fit
  refine ⟨(first_relation_bound (by omega) pos last).trans_eq eq,
    eq.ge.trans ((first_construction_bound pos split last).trans (max_le ?_ ?_))⟩
  · rw [suffixMaximum_of_fits pos budget]
    apply Finset.sup_le
    intro i hi
    obtain ⟨mem,step⟩ := mem_filter.mp hi
    obtain ⟨lo,lt⟩ := mem_Ico.mp mem
    have cost : blockProduct d i r ≤ n := by
      refine le_trans (Nat.le_mul_of_pos_left _ (blockProduct_pos pos le_rfl lt.le)) ?_
      exact (prod_Ico_consecutive d lo lt.le).le.trans budget
    exact (Smaller.suffix_maximum_lower pos lo lt step cost).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))

end Stars.FirstAny
