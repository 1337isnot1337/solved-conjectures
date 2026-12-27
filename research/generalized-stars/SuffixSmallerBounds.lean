import SuffixSmallerRelation
import SuffixSmallerFamily

/-!
# When the first complete suffix gives the upper bound

Every adjacent rate is at most the loss of the next complete suffix.
This propagates a local comparison to the entire list. With just two
levels one can also use the better of the two complete suffixes.
-/

namespace Stars.Smaller
open Finset

variable {r n a b : ℕ} {d : ℕ → ℕ}

private theorem exp_volume (i : ℕ) (hi : i ≤ r) (hn : 0 < n)
    (hq : 0 < blockProduct d i r) :
    (n : ℝ)^r * Real.exp (-(↑(r-i) * deficit r n d i)) =
      ↑(n^i * blockProduct d i r ^ (r-i)) := by
  have pn : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have pq : (0 : ℝ) < blockProduct d i r := Nat.cast_pos.mpr hq
  have eq : (r : ℝ) * Real.log n + -(↑(r-i) * deficit r n d i) =
      i * Real.log n + ↑(r-i) * Real.log (blockProduct d i r) := by
    rw [Nat.cast_sub hi, deficit]
    ring
  rw [show (n : ℝ)^r = Real.exp (r * Real.log n) by
        rw [Real.exp_nat_mul, Real.exp_log pn],
    ← Real.exp_add, eq, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log pn, Real.exp_log pq, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]

private theorem propagate (f : ℕ → ℝ) (a : ℕ) (tail : List ℕ)
    (h : ∀ i j, List.IsInfix [i,j] (a :: tail) → f i ≤ f j) :
    ∀ i ∈ a :: tail, f a ≤ f i := by
  induction tail generalizing a with
  | nil => simp
  | cons b t ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | mem
    · exact le_rfl
    exact (h a b ⟨[], t, rfl⟩).trans (ih b (fun u v adj => h u v (List.infix_cons adj)) i mem)

/-- Local comparisons suffice even when there are more than two splits. -/
theorem first_upper (tail : List ℕ) (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (sorted : (a :: tail).Pairwise (· < ·))
    (active : ∀ k, k ∈ a :: tail ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (small : blockProduct d a r ≤ n) (late : r-a ≤ a+1)
    (steps : ∀ i j, List.IsInfix [i,j] (a :: tail) →
      ↑(r-i) * deficit r n d i ≤ rate (r-i) (j-i) (deficit r n d i) (deficit r n d j)) :
    relationMaximum r n d ≤ n^a * blockProduct d a r ^ (r-a) := by
  have ha := (active a).mp (by simp)
  have pa := blockProduct_pos pos ha.1 le_rfl
  let f (i : ℕ) := ↑(r-i) * deficit r n d i
  have head := propagate f a tail (by
    intro i j adj
    have ij : i < j := by simpa using sorted.sublist adj.sublist
    have mem : i ∈ a :: tail := adj.subset (by simp)
    have hi := (active i).mp mem
    have hj := (active j).mp (adj.subset (by simp))
    have ai : a ≤ i := by
      rcases List.mem_cons.mp mem with rfl | inTail
      · exact le_rfl
      exact ((List.pairwise_cons.mp sorted).1 i inTail).le
    have qi := (product_mono pos a i ha.1 ai hi.2.1.le).trans small
    have qj := product_mono pos i j hi.1 ij.le hj.2.1.le
    have hd : 0 ≤ deficit r n d i :=
      sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr (blockProduct_pos pos hi.1 le_rfl))
        (Nat.cast_le.mpr qi))
    have hb : deficit r n d i ≤ deficit r n d j :=
      sub_le_sub_left (Real.log_le_log (Nat.cast_pos.mpr (blockProduct_pos pos hj.1 le_rfl))
        (Nat.cast_le.mpr qj)) _
    have bound := rate_le (g := j-i) (m := r-i) (by omega) (by omega) hd hb
    rw [show r-i-(j-i) = r-j by omega] at bound
    exact (steps i j adj).trans bound)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [← exp_volume a ha.2.1.le (pa.trans_le small) pa]
  exact relation_upper tail pos sorted active small (f a)
    (by rw [min_eq_right late])
    (fun i j adj => (head i (adj.subset (by simp))).trans (steps i j adj))

section Two
variable (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : a < b)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (small : blockProduct d a r ≤ n) (late : r-a ≤ a+1)
include pos ab active small late

/-- At two levels, compare the step with the smaller loss of the two
suffixes. The larger volume is then an upper bound. -/
theorem two_volumes
    (steps : min (↑(r-a) * deficit r n d a) (↑(r-b) * deficit r n d b) ≤
      rate (r-a) (b-a) (deficit r n d a) (deficit r n d b)) :
    relationMaximum r n d ≤ max (n^a * blockProduct d a r ^ (r-a))
      (n^b * blockProduct d b r ^ (r-b)) := by
  have ha := (active a).mp (by simp)
  have hb := (active b).mp (by simp)
  have pa := blockProduct_pos pos ha.1 le_rfl
  have hn := pa.trans_le small
  let L := min (↑(r-a) * deficit r n d a) (↑(r-b) * deficit r n d b)
  have bound := relation_upper [b] pos (by simp [ab]) active small L
    (by rw [min_eq_right late]; exact min_le_left _ _) (by
      intro i j adj
      obtain ⟨rfl, rfl⟩ : i = a ∧ j = b := by simpa using adj.eq_of_length rfl
      exact steps)
  rcases min_choice (↑(r-a) * deficit r n d a) (↑(r-b) * deficit r n d b) with h | h
  · rw [show L = _ from h, exp_volume a ha.2.1.le hn pa] at bound
    exact le_max_of_le_left (Nat.cast_le.mp bound)
  rw [show L = _ from h, exp_volume b hb.2.1.le hn (blockProduct_pos pos hb.1 le_rfl)] at bound
  exact le_max_of_le_right (Nat.cast_le.mp bound)

omit late in
/-- Rewrite an integer power comparison using the losses at the two
splitting levels. The logarithm of the earlier degree is the difference
of their loss thresholds. -/
private theorem growth_log {p q : ℕ}
    (growth : n ^ p ≤ d a ^ q * blockProduct d a r ^ p) :
    0 ≤ deficit r n d a ∧
    (p : ℝ) * deficit r n d a ≤ q * (deficit r n d b - deficit r n d a) := by
  have ha := (active a).mp (by simp)
  have hb := (active b).mp (by simp)
  have pa := blockProduct_pos pos ha.1 le_rfl
  have pq : (0 : ℝ) < blockProduct d a r := Nat.cast_pos.mpr pa
  have pp : (0 : ℝ) < d a := Nat.cast_pos.mpr (Nat.zero_lt_of_lt ha.2.2)
  have pb : (0 : ℝ) < blockProduct d b r := Nat.cast_pos.mpr (blockProduct_pos pos hb.1 le_rfl)
  have sorted : [a,b].Pairwise (· < ·) := by simp [ab]
  have link := adjacent_product pos sorted active (show List.IsInfix [a,b] [a,b] from
    ⟨[], [], rfl⟩)
  have eq : deficit r n d b = deficit r n d a + Real.log (d a) := by
    rw [deficit, deficit, link, Nat.cast_mul, Real.log_mul pp.ne' pb.ne']
    ring
  have logle := Real.log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (pa.trans_le small)))
    (Nat.cast_le.mpr growth)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    Real.log_mul (pow_pos pp _).ne' (pow_pos pq _).ne', Real.log_pow, Real.log_pow,
    Real.log_pow] at logle
  refine ⟨sub_nonneg.mpr (Real.log_le_log pq (Nat.cast_le.mpr small)), ?_⟩
  rw [eq, add_sub_cancel_left, deficit, mul_sub, sub_le_iff_le_add]
  exact logle

/-- The natural-power test for a long suffix, used also in its exact
and two-sided consequences. -/
def LongGrowth (r n a b : ℕ) (d : ℕ → ℕ) : Prop :=
  n ^ ((b-a)*(r-a-(b-a)-1)) ≤
    d a ^ (r-a+(b-a)^2-(b-a)-2) * blockProduct d a r ^ ((b-a)*(r-a-(b-a)-1))

/-- For m ≥ 3g+2 use the exponents g(m−g−1) and m+g²−g−2,
where m = r−a and g = b−a. -/
theorem long_upper (long : 3*(b-a)+2 ≤ r-a)
    (growth : LongGrowth r n a b d) :
    relationMaximum r n d ≤ n^a * blockProduct d a r ^ (r-a) := by
  unfold LongGrowth at growth
  obtain ⟨hd, h⟩ := growth_log pos ab active small growth
  rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ r-a-(b-a) by omega),
    Nat.cast_sub (show b-a ≤ r-a by omega),
    Nat.cast_sub (show 2 ≤ r-a+(b-a)^2-(b-a) by omega),
    Nat.cast_sub (show b-a ≤ r-a+(b-a)^2 by omega),
    Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at h
  apply first_upper [b] pos (by simp [ab]) active small late
  intro i j adj
  obtain ⟨rfl, rfl⟩ : i = a ∧ j = b := by simpa using adj.eq_of_length rfl
  exact rate_long (by omega) long hd h

/-- When m = (g+1)² the sufficient power comparison has exponents
g² and 2g−1. It applies for every gap of at least two. -/
theorem family_upper (gap : 2 ≤ b-a) (square : r-a = (b-a+1)^2)
    (growth : n ^ ((b-a)^2) ≤ d a ^ (2*(b-a)-1) * blockProduct d a r ^ ((b-a)^2)) :
    relationMaximum r n d ≤ n^a * blockProduct d a r ^ (r-a) := by
  obtain ⟨hd, h⟩ := growth_log pos ab active small growth
  rw [Nat.cast_pow, Nat.cast_sub (show 1 ≤ 2*(b-a) by omega), Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one] at h
  apply first_upper [b] pos (by simp [ab]) active small late
  intro i j adj
  obtain ⟨rfl, rfl⟩ : i = a ∧ j = b := by simpa using adj.eq_of_length rfl
  exact rate_square gap square hd h

end Two
end Stars.Smaller
