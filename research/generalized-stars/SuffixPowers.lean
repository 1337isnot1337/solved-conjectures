import SuffixBridge

/-!
# Products of branching degrees and natural power comparisons

The index intervals are one-based and exclude their right endpoints.
Passing from powers to logarithms allows us to use the suffix estimate
without introducing real powers into the cardinality bounds.
-/

namespace Stars
open Finset

/-- The branching product between levels i and j. -/
def blockProduct (d : ℕ → ℕ) (i j : ℕ) : ℕ := ∏ k ∈ Ico i j, d k

/-- Every order has a test at some active level i and later position j.
For the tested coordinate, all realized prefixes of length i have support
at most the product over [i,j). Position j is entry j-1 of the list. -/
def Obstructing {V A : Type*} [DecidableEq V] [Fintype V] [DecidableEq A]
    (R : Finset (V → A)) (d : ℕ → ℕ) : Prop :=
  ∀ l : List V, l.Nodup → l.toFinset = univ →
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ Fintype.card V ∧ 1 < d i ∧
      ∃ y : V, l[j - 1]? = some y ∧ ∀ x ∈ R,
        ((fiber R (l.take i).toFinset x).image (fun z => z y)).card ≤ blockProduct d i j

variable {d : ℕ → ℕ} {r i j : ℕ} {L : List ℕ}

theorem blockProduct_pos (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (lo : 1 ≤ i) (hi : j ≤ r) : 0 < blockProduct d i j := by
  refine prod_pos fun k hk => pos k ?_
  obtain ⟨left, right⟩ := mem_Ico.mp hk
  exact mem_Ico.mpr ⟨lo.trans left, right.trans_le hi⟩

/-- Consecutive active levels have no intervening factor above one. -/
theorem adjacent_product (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (sorted : L.Pairwise (· < ·))
    (active : ∀ k, k ∈ L ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (adj : List.IsInfix [i,j] L) :
    blockProduct d i r = d i * blockProduct d j r := by
  have ij : i < j := by simpa using sorted.sublist adj.sublist
  have hi := (active i).mp (adj.subset (by simp))
  have hj := (active j).mp (adj.subset (by simp))
  have single : blockProduct d i j = d i := by
    refine prod_eq_single i ?_ (fun h => (h (mem_Ico.mpr ⟨le_rfl, ij⟩)).elim)
    intro k hk ne
    obtain ⟨ik,kj⟩ := mem_Ico.mp hk
    have bound := pos k (mem_Ico.mpr ⟨hi.1.trans ik, kj.trans hj.2.1⟩)
    by_contra bad
    have split := (active k).mpr ⟨by omega, by omega, by omega⟩
    obtain ⟨s,t,eq⟩ := adj
    rw [← eq] at sorted split
    obtain ⟨left,_,right⟩ := List.pairwise_append.mp sorted
    rcases List.mem_append.mp split with first | last
    · rcases List.mem_append.mp first with pre | pair
      · exact (not_lt_of_ge ik) ((List.pairwise_append.mp left).2.2 k pre i (by simp))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at pair
      omega
    exact kj.not_ge (right j (by simp) k last).le
  exact (prod_Ico_consecutive d ij.le hj.2.1.le).symm.trans
    (congrArg (· * blockProduct d j r) single)

private theorem log_product {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (s t : ℕ) :
    Real.log (↑(a ^ s * b ^ t) : ℝ) = s * Real.log a + t * Real.log b := by
  have pa : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have pb : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Real.log_mul (pow_pos pa _).ne'
    (pow_pos pb _).ne', Real.log_pow, Real.log_pow]

/-- Comparison with a rectangular product, in logarithmic units. -/
theorem volume_log_lt {n Q p M : ℕ} (hn : 0 < n) (hq : 0 < Q) (hp : p ≤ r)
    (large : n ^ (r - p) * Q ^ p < M) :
    ((r : ℝ) - p) * Real.log n + p * Real.log Q < Real.log M := by
  have positive : 0 < n ^ (r - p) * Q ^ p := mul_pos (pow_pos hn _) (pow_pos hq _)
  have h := Real.log_lt_log (Nat.cast_pos.mpr positive) (Nat.cast_lt.mpr large)
  rwa [log_product hn hq, Nat.cast_sub hp] at h

/-- Raise the fractional comparison to the gap j-i before taking logs. -/
theorem power_step {n M a Q B : ℕ}
    (ij : i < j) (jr : j < r) (hb : 0 < B) (ha : 0 < a) (eq : Q = a * B) (qn : Q ≤ n)
    (volume : n ^ i * Q ^ (r - i) < M)
    (power : (n ^ (r - 1) * Q) ^ (j - i) < M ^ (j - i) * a ^ (r - i - 1)) :
    RelationStep r n M (r - i, Q) (r - j, B) := by
  have hq : 0 < Q := by rw [eq]; exact mul_pos ha hb
  have hn := hq.trans_le qn
  have hm : 0 < M := (Nat.zero_le _).trans_lt volume
  have bq : B ≤ Q := by rw [eq]; exact Nat.le_mul_of_pos_left _ ha
  unfold RelationStep
  dsimp only
  refine ⟨by omega, by omega, hb, bq, qn, max_lt ?_ ?_⟩
  · exact volume_log_lt hn hq (Nat.sub_le _ _) (by rwa [Nat.sub_sub_self (by omega)])
  have hg : (0 : ℝ) < ↑(j - i : ℕ) := Nat.cast_pos.mpr (by omega)
  have base : 0 < n ^ (r - 1) * Q := mul_pos (pow_pos hn _) hq
  have lt := Real.log_lt_log (Nat.cast_pos.mpr (pow_pos base (j - i))) (Nat.cast_lt.mpr power)
  have left : Real.log (↑(n ^ (r - 1) * Q) : ℝ) =
      ((r : ℝ) - 1) * Real.log n + Real.log Q := by
    simpa [Nat.cast_sub (show 1 ≤ r by omega)] using log_product hn hq (r - 1) 1
  have ratio : Real.log (Q : ℝ) - Real.log B = Real.log a := by
    rw [eq, Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr ha).ne' (Nat.cast_pos.mpr hb).ne',
      add_sub_cancel_right]
  rw [Nat.cast_pow, Real.log_pow, left, log_product hm ha,
    Nat.cast_sub (show 1 ≤ r - i by omega), Nat.cast_one] at lt
  rw [show r - i - (r - j) = j - i by omega, ratio, sub_lt_comm, lt_div_iff₀ hg]
  linarith only [lt]

end Stars
