import StarGreedy
import StarConstruct

/-!
# Matching suffix bounds when the last degree is maximal

An interval of length m ending before the last position has product U
at most b^m, where b is the last degree. The suffix starting at the
same level has product at least U*b. If that suffix product reaches n,
its capped term is n^r. Otherwise U^m ≤ (U*b)^(m-1)*b ≤ n^(m-1)*b,
so the greedy term is at most the term for the final split.
-/

namespace Stars
open Finset

/-- The final branching degree dominates all earlier degrees. -/
def LastDegreeMaximal (r : ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ k ∈ Ico 1 r, d k ≤ d (r-1)

/-- The largest active suffix term, with each support capped by the alphabet size. -/
def suffixMaximum (r n : ℕ) (d : ℕ → ℕ) : ℕ :=
  ((Ico 1 r).filter fun i => 1 < d i).sup fun i =>
    n^i * (min n (blockProduct d i r))^(r-i)

variable {r n i j : ℕ} {d : ℕ → ℕ}

/-- Nondecreasing degrees in particular attain their maximum at the end. -/
theorem lastDegreeMaximal_of_monotone (mono : MonotoneOn d (Set.Ico 1 r)) :
    LastDegreeMaximal r d := by
  intro k hk
  obtain ⟨lo, hi⟩ := mem_Ico.mp hk
  exact mono (Set.mem_Ico.mpr ⟨lo, hi⟩) (Set.mem_Ico.mpr (by omega)) (by omega)

private theorem split_lt_product (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (lo : 1 ≤ i) (ij : i < j) (hi : j ≤ r) (split : 1 < d i) :
    1 < blockProduct d i j := by
  apply split.trans_le
  apply single_le_prod _ (mem_Ico.mpr ⟨le_rfl, ij⟩)
  intro k hk
  obtain ⟨ik, kj⟩ := mem_Ico.mp hk
  exact pos k (mem_Ico.mpr ⟨lo.trans ik, kj.trans_le hi⟩)

private theorem interior_power {m U b : ℕ} (pos : 0 < m) (small : U ≤ b^m)
    (fit : U*b ≤ n) : U^m ≤ n^(m-1)*b := by
  calc
    _ = U^(m-1)*U := by rw [← pow_succ, Nat.sub_add_cancel pos]
    _ ≤ U^(m-1)*b^m := Nat.mul_le_mul_left _ small
    _ = (U*b)^(m-1)*b := by rw [mul_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel pos]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left fit _)

/-- Only the degrees from the start of the interval onward need to be compared. -/
theorem greedy_interval_le_suffix_from (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (last : ∀ k ∈ Ico i r, d k ≤ d (r-1)) (lo : 1 ≤ i) (ij : i < j) (hi : j ≤ r)
    (split : 1 < d i) :
    n^(r-(j-i)) * (min n (blockProduct d i j))^(j-i) ≤ suffixMaximum r n d := by
  have at_i : n^i * (min n (blockProduct d i r))^(r-i) ≤ suffixMaximum r n d :=
    le_sup (f := fun k => n^k * (min n (blockProduct d k r))^(r-k))
      (mem_filter.mpr ⟨mem_Ico.mpr ⟨lo, ij.trans_le hi⟩, split⟩)
  rcases hi.eq_or_lt with rfl | jr
  · rwa [Nat.sub_sub_self ij.le]
  rcases le_total n (blockProduct d i r) with full | fit
  · rw [min_eq_left full, ← pow_add, Nat.add_sub_of_le (by omega : i ≤ r)] at at_i
    refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (min_le_left _ _) _)) ?_
    rwa [← pow_add, Nat.sub_add_cancel (by omega : j-i ≤ r)]
  have small : blockProduct d i j ≤ d (r-1)^(j-i) := by
    have le (k) (hk : k ∈ Ico i j) : d k ≤ d (r-1) := by
      obtain ⟨ik, kj⟩ := mem_Ico.mp hk
      exact last k (mem_Ico.mpr ⟨ik, kj.trans jr⟩)
    simpa [blockProduct] using prod_le_prod le
  have tail : d (r-1) ≤ blockProduct d j r := by
    apply single_le_prod _ (mem_Ico.mpr (by omega))
    intro k hk
    obtain ⟨jk, kr⟩ := mem_Ico.mp hk
    exact pos k (mem_Ico.mpr ⟨by omega, kr⟩)
  have budget : blockProduct d i j * d (r-1) ≤ n :=
    (Nat.mul_le_mul_left _ tail).trans ((prod_Ico_consecutive d ij.le jr.le).le.trans fit)
  have cap : d (r-1) ≤ n :=
    (Nat.le_mul_of_pos_left _ (blockProduct_pos pos lo jr.le)).trans budget
  have active := split.trans_le (last i (mem_Ico.mpr ⟨le_rfl, ij.trans jr⟩))
  refine Finset.le_sup_of_le (b := r-1)
    (mem_filter.mpr ⟨mem_Ico.mpr (by omega), active⟩) ?_
  have single : blockProduct d (r-1) r = d (r-1) := by
    unfold blockProduct
    rw [show Ico (r-1) r = {r-1} by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using Nat.Ico_succ_singleton (r-1)]
    exact prod_singleton _ _
  rw [single, min_eq_right cap, show r-(r-1) = 1 by omega, pow_one]
  calc
    _ ≤ n^(r-(j-i)) * (n^(j-i-1) * d (r-1)) := Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (min_le_right _ _) _).trans (interior_power (by omega) small budget))
    _ = _ := by rw [← mul_assoc, ← pow_add, show r-(j-i)+(j-i-1) = r-1 by omega]

/-- Every active interval is bounded by an active suffix when the final degree is maximal. -/
theorem greedy_interval_le_suffix (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (last : LastDegreeMaximal r d) (lo : 1 ≤ i) (ij : i < j) (hi : j ≤ r)
    (split : 1 < d i) :
    n^(r-(j-i)) * (min n (blockProduct d i j))^(j-i) ≤ suffixMaximum r n d := by
  refine greedy_interval_le_suffix_from pos ?_ lo ij hi split
  intro k hk
  obtain ⟨ik, kr⟩ := mem_Ico.mp hk
  exact last k (mem_Ico.mpr ⟨lo.trans ik, kr⟩)

/-- The largest active suffix term bounds every obstructing relation. -/
theorem greedy_suffix_relation {V A : Type*} [DecidableEq V] [Fintype V] [DecidableEq A]
    [Fintype A] (R : Finset (V → A)) (hr : Fintype.card V = r) (size : Fintype.card A ≤ n)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (last : LastDegreeMaximal r d) (obs : Obstructing R d) :
    R.card ≤ suffixMaximum r n d := by
  obtain ⟨i, j, lo, ij, hi, split, bound⟩ := greedy_obstruction_bound R r n d hr size obs
  exact bound.trans (greedy_interval_le_suffix pos last lo ij hi split)

/-- Every active suffix term has the order of a star-free construction
up to a factor depending only on the uniformity. -/
theorem suffix_maximum_lower (room : r ≤ n) (pos : ∀ k ∈ Ico 1 r, 0 < d k) :
    suffixMaximum r n d ≤ (4*r)^r * starMaximum r n d := by
  apply Finset.sup_le
  intro i hi
  obtain ⟨inside, split⟩ := mem_filter.mp hi
  obtain ⟨lo, lt⟩ := mem_Ico.mp inside
  have many := split_lt_product pos lo lt le_rfl split
  obtain ⟨E, uniform, free, count⟩ := direct_lower d lo lt many pos room
  have best := (starMaximum_isGreatest r n d pos).2 ⟨E, ⟨uniform, free⟩, rfl⟩
  have cap : blockProduct d i r ≤ continuationSize d i r :=
    (Nat.le_add_left _ _).trans (continuation_lower lo lt pos)
  calc
    _ ≤ n^i * (min n (continuationSize d i r))^(r-i) := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (min_le_min_left n cap) _)
    _ ≤ _ := count
    _ ≤ (2*r)^r * 2^r * starMaximum r n d :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow r i)) best
    _ = _ := by rw [← mul_pow, show 2*r*2 = 4*r by omega]

/-- All three quantities have the same order up to constants depending
only on r. This includes nondecreasing degrees by lastDegreeMaximal_of_monotone. -/
theorem greedy_suffix_bounds (room : r ≤ n) (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (split : ∃ i ∈ Ico 1 r, 1 < d i) (last : LastDegreeMaximal r d) :
    starMaximum r n d ≤ upperFactor r * relationMaximum r n d ∧
    relationMaximum r n d ≤ suffixMaximum r n d ∧
    suffixMaximum r n d ≤ (4*r)^r * starMaximum r n d := by
  refine ⟨(maxima_reduction r n d room pos split).1, ?_, suffix_maximum_lower room pos⟩
  obtain ⟨R, obs, card⟩ := (relationMaximum_isGreatest r n d split).1
  exact card.ge.trans (greedy_suffix_relation R (Fintype.card_fin r)
    (Fintype.card_fin n).le pos last obs)

/-- If the entire branching product fits in the alphabet, all caps disappear. -/
theorem suffixMaximum_of_fits (pos : ∀ k ∈ Ico 1 r, 0 < d k) (fit : blockProduct d 1 r ≤ n) :
    suffixMaximum r n d = ((Ico 1 r).filter fun i => 1 < d i).sup
      (fun i => n^i * blockProduct d i r ^ (r-i)) := by
  apply Finset.sup_congr rfl
  intro i hi
  obtain ⟨lo, _⟩ := mem_Ico.mp (mem_filter.mp hi).1
  have cap : blockProduct d i r ≤ blockProduct d 1 r := by
    apply prod_le_prod_of_subset_of_one_le _ (fun k hk _ => pos k hk)
    intro k hk
    obtain ⟨ik, kr⟩ := mem_Ico.mp hk
    exact mem_Ico.mpr ⟨lo.trans ik, kr⟩
  rw [min_eq_right (cap.trans fit)]

end Stars
