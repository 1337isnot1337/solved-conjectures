import Conjectures.MatroidBasisMatching.Basic
import Conjectures.MatroidBasisMatching.Rows
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Single crossing, consecutive differences and the exact star range

`single_crossing` is the normalized comparison of the star with a fixed threshold.
`block_identity` writes `F_{t+1} - F_t` as gains minus one loss term; it gives the monotone list
`F_1 ≥ F_2 ≥ …` when `n ≥ p * r + p - 2`, and the ties for `p = 2`, `n = 2 * r`.
-/

namespace MatroidBasisMatching

open Finset

lemma vandermonde_range (a b r : ℕ) :
    (a + b).choose r = ∑ j ∈ range (r + 1), a.choose j * b.choose (r - j) := by
  rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma thrCount_eq_range (n m r t : ℕ) : thrCount n m r t =
    ∑ j ∈ range (r + 1), if t ≤ j then m.choose j * (n - m).choose (r - j) else 0 := by
  rw [thrCount, ← sum_filter]
  congr 1
  ext j; simp only [mem_Icc, mem_filter, mem_range]; omega

/-- Cross-multiplied form of the written single-crossing inequality.  With `m = p * t - 1` and
`d = r - t + 1`, the quotient `(F_1(n) - F_t(n)) / C(n - m, d)` is nondecreasing in `n ≥ m`. -/
theorem single_crossing {p r t n n' : ℕ} (hp : 1 ≤ p) (ht : 1 ≤ t) (htr : t ≤ r)
    (hn : p * t - 1 ≤ n) (hnn : n ≤ n') :
    ((F p r 1 n : ℤ) - F p r t n) * (n' - (p * t - 1)).choose (r - t + 1) ≤
      ((F p r 1 n' : ℤ) - F p r t n') * (n - (p * t - 1)).choose (r - t + 1) := by
  have hpt : p ≤ p * t := Nat.le_mul_of_pos_right p ht
  have expand : ∀ k, p * t - 1 ≤ k → ((F p r 1 k : ℤ) - F p r t k) =
      ∑ j ∈ range (r + 1), (((p * t - 1).choose j : ℤ) - (p * t - 1 - (p - 1)).choose j -
        (if t ≤ j then ((p * t - 1).choose j : ℤ) else 0)) *
        ((k - (p * t - 1)).choose (r - j) : ℤ) := by
    intro k hk
    have h1 := thrCount_one (n := k) (m := p * 1 - 1) (r := r) (by omega)
    have h2 := vandermonde_range (p * t - 1) (k - (p * t - 1)) r
    have h3 := vandermonde_range (p * t - 1 - (p - 1)) (k - (p * t - 1)) r
    rw [Nat.add_sub_cancel' hk] at h2
    rw [show p * t - 1 - (p - 1) + (k - (p * t - 1)) = k - (p * 1 - 1) by omega] at h3
    have h4 : (F p r 1 k : ℤ) = (k.choose r : ℤ) - (k - (p * 1 - 1)).choose r := by
      rw [F]; push_cast [← h1]; ring
    rw [h4, h2, h3, F, thrCount_eq_range]
    push_cast
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [expand n hn, expand n' (hn.trans hnn), sum_mul, sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [mem_range] at hj
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hnn
  have hs' : n' - (p * t - 1) = n - (p * t - 1) + s := by omega
  rw [hs']
  have hmono : (p * t - 1 - (p - 1)).choose j ≤ (p * t - 1).choose j :=
    Nat.choose_le_choose _ (Nat.sub_le _ _)
  split_ifs with h
  · have hc := choose_cross (x := n - (p * t - 1)) le_rfl (show r - j ≤ r - t + 1 by omega) s
    have hc' : ((n - (p * t - 1)).choose (r - t + 1) : ℤ) * (n - (p * t - 1) + s).choose (r - j) ≤
      (n - (p * t - 1) + s).choose (r - t + 1) * (n - (p * t - 1)).choose (r - j) := by
        exact_mod_cast hc
    have h0 : (0 : ℤ) ≤ (p * t - 1 - (p - 1)).choose j := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hc' h0]
  · have hc := choose_cross (x := n - (p * t - 1)) le_rfl (show r - t + 1 ≤ r - j by omega) s
    have hc' : ((n - (p * t - 1)).choose (r - j) : ℤ) * (n - (p * t - 1) + s).choose (r - t + 1) ≤
      (n - (p * t - 1) + s).choose (r - j) * (n - (p * t - 1)).choose (r - t + 1) := by
        exact_mod_cast hc
    have h0 : (0 : ℤ) ≤ ((p * t - 1).choose j : ℤ) - (p * t - 1 - (p - 1)).choose j := by
      have : ((p * t - 1 - (p - 1)).choose j : ℤ) ≤ (p * t - 1).choose j := by exact_mod_cast hmono
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hc' h0]

/-- The sets avoiding one test, as a truncated row. -/
theorem thrCount_add_avoid {n m r t : ℕ} (h : m ≤ n) :
    thrCount n m r t + adj^[n - m] (cut t (adj^[m] unit0)) r = n.choose r := by
  have hv := vandermonde_range m (n - m) r
  rw [Nat.add_sub_cancel' h] at hv
  rw [hv, thrCount_eq_range, iter_eq_sum, adj_iter_unit0, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [cut]
  split_ifs <;> omega

/-- Enlarging a core by one vertex adds the sets whose `t`-th element is the new vertex. -/
theorem thrCount_succ_core {n m r t : ℕ} (h : m < n) (ht : 1 ≤ t) (htr : t ≤ r) :
    thrCount n (m + 1) r t = thrCount n m r t + m.choose (t - 1) * (n - 1 - m).choose (r - t) := by
  have h1 := thrCount_add_avoid (r := r) (t := t) h.le
  have h2 := thrCount_add_avoid (r := r) (t := t) (show m + 1 ≤ n from h)
  rw [show n - m = (n - 1 - m) + 1 by omega, Function.iterate_succ_apply, adj_cut t ht, iter_add] at h1
  beta_reduce at h1
  rw [iter_point, ← Function.iterate_succ_apply' adj m, adj_iter_unit0, adj_iter_unit0] at h1
  rw [show n - (m + 1) = n - 1 - m by omega, adj_iter_unit0] at h2
  simp only [htr, ite_eq_left, Nat.succ_eq_add_one] at h1
  omega

/-- `C(N, s - v)`, read as zero when `v > s`. -/
def down (N s v : ℕ) : ℕ := if v ≤ s then N.choose (s - v) else 0

/-- The gains when a block of `p` new vertices joins a core of size `m` and the threshold moves
from `t` to `t + 1`, with `N` vertices remaining and `s = r - t`. -/
def gains (p m N t s : ℕ) : ℕ :=
  ∑ b ∈ Icc 1 p, ∑ v ∈ Icc 1 p, p.choose (b + v) * down m t b * down N s v

theorem block_identity (p m N t s : ℕ) (hs : 1 ≤ s) :
    thrCount (m + p + N) (m + p) (t + s) (t + 1) + m.choose t * N.choose s =
      thrCount (m + p + N) m (t + s) t + gains p m N t s := by
  classical
  set r := t + s with hr
  let T : ℕ × ℕ → ℕ := fun x => m.choose x.1 * p.choose x.2 * N.choose (r - x.1 - x.2)
  let P : Finset (ℕ × ℕ) := {x ∈ range (r + 1) ×ˢ range (r + 1) | x.1 + x.2 ≤ r}
  have memP : ∀ x, x ∈ P ↔ x.1 + x.2 ≤ r := by
    intro x; simp only [P, mem_filter, mem_product, mem_range]; omega
  have h1 : thrCount (m + p + N) m r t = ∑ x ∈ P with t ≤ x.1, T x := by
    rw [thrCount, show m + p + N - m = p + N by omega]
    have : ∀ i ∈ Icc t r, m.choose i * (p + N).choose (r - i) =
        ∑ j ∈ range (r - i + 1), T (i, j) := by
      intro i _
      rw [vandermonde_range, mul_sum]
      exact sum_congr rfl fun j _ => by simp only [T]; ring
    rw [sum_congr rfl this, sum_sigma']
    refine sum_nbij' (fun x => (x.1, x.2)) (fun x => ⟨x.1, x.2⟩) ?_ ?_ ?_ ?_ ?_ <;>
      intro x hx <;> simp only [mem_sigma, mem_Icc, mem_range, mem_filter, memP] at * <;> omega
  have h2 : thrCount (m + p + N) (m + p) r (t + 1) = ∑ x ∈ P with t + 1 ≤ x.1 + x.2, T x := by
    rw [thrCount, show m + p + N - (m + p) = N by omega]
    have : ∀ k ∈ Icc (t + 1) r, (m + p).choose k * N.choose (r - k) =
        ∑ i ∈ range (k + 1), T (i, k - i) := by
      intro k _
      rw [vandermonde_range, sum_mul]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      simp only [T]; rw [show r - i - (k - i) = r - k by omega]
    rw [sum_congr rfl this, sum_sigma']
    refine sum_nbij' (fun x => (x.2, x.1 - x.2)) (fun x => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx; simp only [mem_sigma, mem_Icc, mem_range, mem_filter, memP] at *; omega
    · intro x hx; simp only [mem_sigma, mem_Icc, mem_range, mem_filter, memP] at *; omega
    · rintro ⟨k, i⟩ hx
      simp only [mem_sigma, mem_Icc, mem_range] at hx
      simp only [Sigma.mk.injEq, heq_eq_eq, and_true]; omega
    · rintro ⟨i, j⟩ hx; simp
    · intro x hx; rfl
  have h3 : ∑ x ∈ P with t ≤ x.1, T x =
      (∑ x ∈ P with t ≤ x.1 ∧ t + 1 ≤ x.1 + x.2, T x) + m.choose t * N.choose s := by
    have e : ({x ∈ P | t ≤ x.1} : Finset (ℕ × ℕ)) =
        insert (t, 0) {x ∈ P | t ≤ x.1 ∧ t + 1 ≤ x.1 + x.2} := by
      ext ⟨i, j⟩; simp only [mem_filter, memP, mem_insert, Prod.mk.injEq]; omega
    rw [e, sum_insert (by simp), add_comm]
    congr 1
    simp only [T, Nat.choose_zero_right, mul_one]; congr 2; omega
  have h4 : ∑ x ∈ P with t + 1 ≤ x.1 + x.2, T x =
      (∑ x ∈ P with t ≤ x.1 ∧ t + 1 ≤ x.1 + x.2, T x) +
        ∑ x ∈ P with x.1 < t ∧ t + 1 ≤ x.1 + x.2, T x := by
    rw [← sum_union]
    · congr 1; ext x; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨a, b⟩; rcases Nat.lt_or_ge x.1 t with h | h
        · exact Or.inr ⟨a, h, b⟩
        · exact Or.inl ⟨a, h, b⟩
      · rintro (⟨a, _, b⟩ | ⟨a, _, b⟩) <;> exact ⟨a, b⟩
    · rw [disjoint_left]; intro x hx hx'
      simp only [mem_filter] at hx hx'; omega
  have h5 : ∑ x ∈ P with x.1 < t ∧ t + 1 ≤ x.1 + x.2, T x = gains p m N t s := by
    rw [gains, ← sum_product']
    have e : ∑ x ∈ Icc 1 p ×ˢ Icc 1 p, p.choose (x.1 + x.2) * down m t x.1 * down N s x.2 =
        ∑ x ∈ Icc 1 p ×ˢ Icc 1 p with x.1 ≤ t ∧ x.2 ≤ s ∧ x.1 + x.2 ≤ p,
          p.choose (x.1 + x.2) * m.choose (t - x.1) * N.choose (s - x.2) := by
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      unfold down
      split_ifs with a b c c b <;> first | rfl | simp_all
      all_goals rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    have e' : ∑ x ∈ P with x.1 < t ∧ t + 1 ≤ x.1 + x.2, T x =
        ∑ x ∈ P with (x.1 < t ∧ t + 1 ≤ x.1 + x.2) ∧ x.2 ≤ p, T x := by
      rw [← filter_filter (fun x : ℕ × ℕ => x.1 < t ∧ t + 1 ≤ x.1 + x.2) (fun x => x.2 ≤ p) P,
        sum_filter (fun x : ℕ × ℕ => x.2 ≤ p)]
      refine sum_congr rfl fun x _ => ?_
      split_ifs with h
      · rfl
      · simp only [T]; rw [Nat.choose_eq_zero_of_lt (by omega : p < x.2)]; simp
    rw [e, e']
    refine sum_nbij' (fun x => (t - x.1, x.1 + x.2 - t)) (fun x => (t - x.1, x.1 + x.2))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, memP, mem_product, mem_Icc] at *; omega
    · intro x hx
      simp only [mem_filter, memP, mem_product, mem_Icc] at *; omega
    · rintro ⟨i, j⟩ hx
      simp only [mem_filter, memP] at hx
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨i, j⟩ hx
      simp only [mem_filter, mem_product, mem_Icc] at hx
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨i, j⟩ hx
      simp only [mem_filter, memP] at hx
      simp only [T]
      rw [show t - i + (i + j - t) = j by omega, show t - (t - i) = i by omega,
        show s - (i + j - t) = r - i - j by omega]
      ring
  rw [h1, h2, h3, h4, h5]; ring

/-- Ratio of a lowered binomial coefficient to the original one. -/
lemma down_eq {N s : ℕ} (hsN : s ≤ N) (v : ℕ) : (down N s v : ℝ) =
    N.choose s * ∏ i ∈ range v, (((s - i : ℕ) : ℝ) / ((N : ℝ) - s + 1 + i)) := by
  have hN : (s : ℝ) ≤ N := by exact_mod_cast hsN
  induction v with
  | zero => simp [down]
  | succ v ih =>
    rw [prod_range_succ, ← mul_assoc, ← ih]
    have hpos : (0 : ℝ) < (N : ℝ) - s + 1 + v := by
      have : (0 : ℝ) ≤ v := by positivity
      linarith
    rw [mul_div_assoc', eq_div_iff hpos.ne']
    unfold down
    rcases lt_trichotomy v s with h | h | h
    · rw [ite_eq_left (by omega : v + 1 ≤ s), ite_eq_left h.le]
      obtain ⟨k, hk⟩ : ∃ k, s - v = k + 1 := ⟨s - v - 1, by omega⟩
      have e := Nat.choose_succ_right_eq N k
      rw [show s - (v + 1) = k by omega, hk]
      have e2 : ((N - k : ℕ) : ℝ) = (N : ℝ) - s + 1 + v := by
        have : N - k + s = N + 1 + v := by omega
        have : ((N - k : ℕ) : ℝ) + s = N + 1 + v := by exact_mod_cast this
        linarith
      rw [← e2]; exact_mod_cast e.symm
    · subst h; simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp

lemma down_le {N s : ℕ} (hsN : s ≤ N) {x : ℝ} (hx : (s : ℝ) ≤ x * ((N : ℝ) - s + 1)) (v : ℕ) :
    (down N s v : ℝ) ≤ N.choose s * x ^ v := by
  have hN : (s : ℝ) ≤ N := by exact_mod_cast hsN
  have hN1 : (0 : ℝ) < (N : ℝ) - s + 1 := by linarith
  have hx0 : 0 ≤ x := by
    by_contra h
    have h0 : (0 : ℝ) ≤ s := by positivity
    nlinarith
  rw [down_eq hsN]
  gcongr
  rw [← card_range v, ← prod_const]
  simp only [card_range]
  refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
  · have : (0 : ℝ) ≤ i := by positivity
    have : (0 : ℝ) ≤ (N : ℝ) - s + 1 + i := by linarith
    positivity
  · have hi : (0 : ℝ) ≤ i := by positivity
    rw [div_le_iff₀ (by linarith)]
    have : ((s - i : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le _ _
    nlinarith

/-- Collecting a double sum over `b, v ≥ 1`, `b + v ≤ p` by the value of `b + v`. -/
lemma sum_by_total (p : ℕ) (g h : ℕ → ℝ) (hg : ∀ j, p < j → g j = 0) :
    ∑ b ∈ Icc 1 p, ∑ v ∈ Icc 1 p, g (b + v) * h v =
      ∑ j ∈ range (p + 1), g j * ∑ v ∈ Ico 1 j, h v := by
  have e : ∑ b ∈ Icc 1 p, ∑ v ∈ Icc 1 p, g (b + v) * h v =
      ∑ x ∈ Icc 1 p ×ˢ Icc 1 p with x.1 + x.2 ≤ p, g (x.1 + x.2) * h x.2 := by
    rw [← sum_product', sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with a
    · rfl
    · rw [hg _ (by omega)]; simp
  simp_rw [mul_sum]
  rw [e, sum_sigma']
  refine sum_nbij' (fun x => ⟨x.1 + x.2, x.2⟩) (fun x => (x.1 - x.2, x.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx; simp only [mem_filter, mem_product, mem_Icc, mem_sigma, mem_range, mem_Ico] at *
    omega
  · intro x hx; simp only [mem_filter, mem_product, mem_Icc, mem_sigma, mem_range, mem_Ico] at *
    omega
  · rintro ⟨i, j⟩ hx; simp
  · rintro ⟨i, j⟩ hx
    simp only [mem_sigma, mem_range, mem_Ico] at hx
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]; omega
  · intro x hx; rfl

/-- Binomial moments. -/
lemma binom_moment (p k : ℕ) (hk : k ≤ p) (x : ℝ) :
    ∑ j ∈ range (p + 1), (p.choose j : ℝ) * x ^ j * (j.choose k : ℝ) =
      p.choose k * x ^ k * (1 + x) ^ (p - k) := by
  have h0 : ∀ j ∈ range (p + 1), j ∉ Ico k (p + 1) →
      (p.choose j : ℝ) * x ^ j * (j.choose k : ℝ) = 0 := by
    intro j hj hj'
    rw [mem_range] at hj; rw [mem_Ico] at hj'
    rw [Nat.choose_eq_zero_of_lt (by omega : j < k)]; simp
  rw [← sum_subset (fun j hj => by rw [mem_Ico] at hj; rw [mem_range]; omega) h0,
    sum_Ico_eq_sum_range, show p + 1 - k = (p - k) + 1 by omega, add_comm (1 : ℝ) x, add_pow,
    mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have e := Nat.choose_mul (n := p) (k := k + i) (s := k) (by omega)
  rw [show k + i - k = i by omega] at e
  have e' : (p.choose (k + i) : ℝ) * ((k + i).choose k : ℝ) =
      p.choose k * (p - k).choose i := by exact_mod_cast e
  rw [pow_add, one_pow]
  linear_combination (x ^ k * x ^ i) * e'

/-- The bound for the total gain: the weights of all gain types sum to one. -/
lemma sum_weights (p : ℕ) (hp : 2 ≤ p) :
    ∑ b ∈ Icc 1 p, ∑ v ∈ Icc 1 p, (p.choose (b + v) : ℝ) * (1 / ((p : ℝ) - 1)) ^ (b + v) = 1 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  set x : ℝ := 1 / ((p : ℝ) - 1) with hx
  have h := sum_by_total p (fun j => (p.choose j : ℝ) * x ^ j) (fun _ => 1)
    (fun j hj => by rw [Nat.choose_eq_zero_of_lt hj]; simp)
  simp only [mul_one] at h
  rw [h]
  have e : ∀ j ∈ range (p + 1), (p.choose j : ℝ) * x ^ j * ∑ _v ∈ Ico 1 j, (1 : ℝ) =
      (p.choose j : ℝ) * x ^ j * (j.choose 1 : ℝ) - (p.choose j : ℝ) * x ^ j * (j.choose 0 : ℝ) +
        if j = 0 then 1 else 0 := by
    intro j _
    rcases j with _ | j
    · simp
    · simp; ring
  rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, binom_moment p 1 (by omega),
    binom_moment p 0 (by omega)]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hq : (1 : ℝ) ≤ q := by push_cast at hp'; linarith
  have hx1 : ((q + 1 : ℕ) : ℝ) * x = 1 + x := by
    rw [hx]; push_cast
    have : (q : ℝ) ≠ 0 := by linarith
    rw [add_sub_cancel_right]; field_simp
  simp only [Nat.choose_one_right, pow_one, hx1, Nat.choose_zero_right, pow_zero, Nat.sub_zero,
    Nat.add_sub_cancel]
  simp
  ring

/-- **One step of the star range**: with `m = p * t - 1` and `N ≥ p * s - 1`, the threshold count
does not increase.  It strictly decreases if `N ≥ p * s`, or if `t = 1` and `p ≥ 3`. -/
theorem list_step {p t s N : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t) (hs : 1 ≤ s) (hN : p * s ≤ N + 1) :
    thrCount (p * t - 1 + p + N) (p * t - 1 + p) (t + s) (t + 1) ≤
        thrCount (p * t - 1 + p + N) (p * t - 1) (t + s) t ∧
      (p * s ≤ N ∨ (t = 1 ∧ 3 ≤ p) →
        thrCount (p * t - 1 + p + N) (p * t - 1 + p) (t + s) (t + 1) <
          thrCount (p * t - 1 + p + N) (p * t - 1) (t + s) t) := by
  have hid := block_identity p (p * t - 1) N t s hs
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h2t : 2 * t ≤ p * t := Nat.mul_le_mul_right _ hp
  have h2s : 2 * s ≤ p * s := Nat.mul_le_mul_right _ hp
  have hmt : t ≤ p * t - 1 := by omega
  have hsN : s ≤ N := by omega
  set x : ℝ := 1 / ((p : ℝ) - 1) with hx
  have hxp : x * ((p : ℝ) - 1) = 1 := by rw [hx]; field_simp
  have hx0 : 0 < x := by rw [hx]; positivity
  have hm : ((p * t - 1 : ℕ) : ℝ) = p * t - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hm1 : (t : ℝ) ≤ x * (((p * t - 1 : ℕ) : ℝ) - t + 1) := by
    rw [hm]; have : x * ((p : ℝ) * t - 1 - t + 1) = x * ((p : ℝ) - 1) * t := by ring
    rw [this, hxp]; linarith
  have hNr : (p : ℝ) * s ≤ N + 1 := by exact_mod_cast hN
  have hN1 : (s : ℝ) ≤ x * ((N : ℝ) - s + 1) := by
    have : x * ((p : ℝ) * s - s) = x * ((p : ℝ) - 1) * s := by ring
    have h2 : x * ((p : ℝ) * s - s) ≤ x * ((N : ℝ) - s + 1) := by gcongr; linarith
    rw [this, hxp] at h2; linarith
  have hL1 : (0 : ℝ) < (p * t - 1).choose t := by exact_mod_cast Nat.choose_pos hmt
  have hL2 : (0 : ℝ) < N.choose s := by exact_mod_cast Nat.choose_pos hsN
  have hsum : ∑ b ∈ Icc 1 p, ∑ v ∈ Icc 1 p, (p.choose (b + v) : ℝ) *
      ((p * t - 1).choose t * x ^ b) * (N.choose s * x ^ v) =
      (p * t - 1).choose t * N.choose s := by
    have := sum_weights p hp
    rw [← hx] at this
    calc _ = ((p * t - 1).choose t * N.choose s : ℝ) *
          ∑ b ∈ Icc 1 p, ∑ v ∈ Icc 1 p, (p.choose (b + v) : ℝ) * x ^ (b + v) := by
          simp_rw [mul_sum]
          exact sum_congr rfl fun b _ => sum_congr rfl fun v _ => by rw [pow_add]; ring
      _ = _ := by rw [this, mul_one]
  have hterm : ∀ b v : ℕ, (p.choose (b + v) : ℝ) * (down (p * t - 1) t b : ℝ) * (down N s v : ℝ) ≤
      (p.choose (b + v) : ℝ) * ((p * t - 1).choose t * x ^ b) * (N.choose s * x ^ v) := by
    intro b v
    gcongr
    · exact down_le hmt hm1 b
    · exact down_le hsN hN1 v
  have hg : (gains p (p * t - 1) N t s : ℝ) = ∑ b ∈ Icc 1 p, ∑ v ∈ Icc 1 p,
      (p.choose (b + v) : ℝ) * (down (p * t - 1) t b : ℝ) * (down N s v : ℝ) := by
    rw [gains]; push_cast; rfl
  constructor
  · have : (gains p (p * t - 1) N t s : ℝ) ≤ (p * t - 1).choose t * N.choose s := by
      rw [hg, ← hsum]
      exact sum_le_sum fun b _ => sum_le_sum fun v _ => hterm b v
    have : gains p (p * t - 1) N t s ≤ (p * t - 1).choose t * N.choose s := by exact_mod_cast this
    omega
  · intro hstrict
    have : (gains p (p * t - 1) N t s : ℝ) < (p * t - 1).choose t * N.choose s := by
      rw [hg, ← hsum, ← sum_product', ← sum_product']
      refine sum_lt_sum (fun y _ => hterm y.1 y.2) ?_
      rcases hstrict with h | ⟨rfl, h3⟩
      · refine ⟨(1, 1), by simp; omega, ?_⟩
        have hc : (0 : ℝ) < p.choose (1 + 1) := by exact_mod_cast Nat.choose_pos hp
        have hd : (0 : ℝ) < down (p * t - 1) t 1 := by
          rw [down, ite_eq_left ht]; exact_mod_cast Nat.choose_pos (by omega)
        have hd2 : (down N s 1 : ℝ) < N.choose s * x ^ 1 := by
          rw [down_eq hsN]
          simp only [prod_range_one, Nat.sub_zero, Nat.cast_zero, add_zero, pow_one]
          gcongr
          have hh : (p : ℝ) * s ≤ N := by exact_mod_cast h
          have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
          rw [div_lt_iff₀ (by nlinarith)]
          have : x * ((p : ℝ) * s - s) = x * ((p : ℝ) - 1) * s := by ring
          have h2 : x * ((p : ℝ) * s - s) < x * ((N : ℝ) - s + 1) := by gcongr; linarith
          rw [this, hxp] at h2; linarith
        calc _ < (p.choose (1 + 1) : ℝ) * (down (p * t - 1) t 1 : ℝ) * (N.choose s * x ^ 1) := by
              gcongr
          _ ≤ _ := by gcongr; exact down_le hmt hm1 1
      · refine ⟨(2, 1), by simp; omega, ?_⟩
        have hc : (0 : ℝ) < p.choose (2 + 1) := by exact_mod_cast Nat.choose_pos h3
        have : down (p * 1 - 1) 1 2 = 0 := by simp [down]
        simp only [this]
        have : (0 : ℝ) < (p.choose (2 + 1) : ℝ) * (((p * 1 - 1).choose 1 : ℕ) * x ^ 2) *
          (N.choose s * x ^ 1) := by positivity
        simpa using this
    have : gains p (p * t - 1) N t s < (p * t - 1).choose t * N.choose s := by exact_mod_cast this
    omega

/-- Translating `F_t`, `F_{t+1}` to the block notation. -/
lemma F_block {p r t n : ℕ} (hp : 1 ≤ p) (ht : 1 ≤ t) (htr : t < r) (hn : p * r ≤ n + 1) :
    F p r t n = thrCount (p * t - 1 + p + (n + 1 - p * (t + 1))) (p * t - 1) (t + (r - t)) t ∧
    F p r (t + 1) n = thrCount (p * t - 1 + p + (n + 1 - p * (t + 1))) (p * t - 1 + p)
      (t + (r - t)) (t + 1) := by
  have h1 : p * (t + 1) ≤ p * r := Nat.mul_le_mul_left _ htr
  have h2 : p * (t + 1) = p * t + p := by ring
  have h3 : p ≤ p * t := Nat.le_mul_of_pos_right p ht
  rw [F, F, show p * t - 1 + p + (n + 1 - p * (t + 1)) = n by omega,
    show t + (r - t) = r by omega, show p * (t + 1) - 1 = p * t - 1 + p by omega]
  exact ⟨rfl, rfl⟩

/-- **The exact star range.**  For `n ≥ p * r + p - 2` the threshold counts are nonincreasing. -/
theorem F_succ_le {p r t n : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t) (htr : t < r)
    (hn : p * r + p ≤ n + 2) : F p r (t + 1) n ≤ F p r t n := by
  obtain ⟨h1, h2⟩ := F_block (n := n) (by omega : 1 ≤ p) ht htr (by omega)
  have e : p * (t + 1) + p * (r - t) = p * r + p := by
    rw [← Nat.mul_add, show t + 1 + (r - t) = r + 1 by omega]; ring
  have h3 : p * (t + 1) ≤ p * r := Nat.mul_le_mul_left _ htr
  rw [h1, h2]
  exact (list_step hp ht (by omega) (by omega)).1

/-- In the star range the first step is strict for `p ≥ 3`, and all steps are strict once
`n ≥ p * r + p - 1`. -/
theorem F_succ_lt {p r t n : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t) (htr : t < r)
    (hn : p * r + p ≤ n + 2) (h : p * r + p ≤ n + 1 ∨ (t = 1 ∧ 3 ≤ p)) :
    F p r (t + 1) n < F p r t n := by
  obtain ⟨h1, h2⟩ := F_block (n := n) (by omega : 1 ≤ p) ht htr (by omega)
  have e : p * (t + 1) + p * (r - t) = p * r + p := by
    rw [← Nat.mul_add, show t + 1 + (r - t) = r + 1 by omega]; ring
  have h3 : p * (t + 1) ≤ p * r := Nat.mul_le_mul_left _ htr
  rw [h1, h2]
  exact (list_step hp ht (by omega) (by omega)).2 (by omega)

theorem F_antitone {p r n : ℕ} (hp : 2 ≤ p) (hn : p * r + p ≤ n + 2) {t u : ℕ} (ht : 1 ≤ t)
    (htu : t ≤ u) (hur : u ≤ r) : F p r u n ≤ F p r t n := by
  induction u, htu using Nat.le_induction with
  | base => exact le_rfl
  | succ u h ih => exact (F_succ_le hp (ht.trans h) hur hn).trans (ih (by omega))

/-- For `p = 2` and `n = 2 * r` all threshold counts are equal. -/
theorem F_tie {r t : ℕ} (ht : 1 ≤ t) (htr : t < r) : F 2 r (t + 1) (2 * r) = F 2 r t (2 * r) := by
  obtain ⟨h1, h2⟩ := F_block (p := 2) (n := 2 * r) (by omega) ht htr (by omega)
  have hid := block_identity 2 (2 * t - 1) (2 * r + 1 - 2 * (t + 1)) t (r - t) (by omega)
  rw [← h1, ← h2] at hid
  have hg : gains 2 (2 * t - 1) (2 * r + 1 - 2 * (t + 1)) t (r - t) =
      (2 * t - 1).choose t * (2 * r + 1 - 2 * (t + 1)).choose (r - t) := by
    have e1 : down (2 * t - 1) t 1 = (2 * t - 1).choose t := by
      rw [down, ite_eq_left ht]; exact Nat.choose_symm_of_eq_add (by omega)
    have e2 : down (2 * r + 1 - 2 * (t + 1)) (r - t) 1 =
        (2 * r + 1 - 2 * (t + 1)).choose (r - t) := by
      rw [down, ite_eq_left (by omega)]; exact Nat.choose_symm_of_eq_add (by omega)
    have hI : Icc 1 2 = ({1, 2} : Finset ℕ) := rfl
    have c4 : Nat.choose 2 4 = 0 := rfl
    simp [gains, hI, e1, e2, c4]
  omega

/-- Complementing the core: at `n = p * r + p - 2` the counts for `t` and `r - t + 1` are
complementary. -/
theorem F_symmetry {p r t n : ℕ} (hp : 1 ≤ p) (ht : 1 ≤ t) (htr : t ≤ r)
    (hn : n + 2 = p * r + p) : F p r t n + F p r (r - t + 1) n = n.choose r := by
  have e : p * t + p * (r - t + 1) = p * r + p := by
    rw [← Nat.mul_add, show t + (r - t + 1) = r + 1 by omega]; ring
  have h1 : p ≤ p * t := Nat.le_mul_of_pos_right p ht
  have h2 : p ≤ p * (r - t + 1) := Nat.le_mul_of_pos_right p (by omega)
  have hv := vandermonde_range (p * t - 1) (n - (p * t - 1)) r
  rw [show p * t - 1 + (n - (p * t - 1)) = n by omega] at hv
  rw [hv, F, F, thrCount_eq_range, thrCount_eq_range,
    ← sum_range_reflect (fun j => if r - t + 1 ≤ j then _ else 0), ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [show n - (p * (r - t + 1) - 1) = p * t - 1 by omega,
    show n - (p * t - 1) = p * (r - t + 1) - 1 by omega,
    show r + 1 - 1 - j = r - j by omega, show r - (r - j) = j by omega]
  by_cases h : t ≤ j
  · rw [ite_eq_left h, ite_eq_right (by omega)]; rfl
  · rw [ite_eq_right h, ite_eq_left (by omega)]; ring

end MatroidBasisMatching
