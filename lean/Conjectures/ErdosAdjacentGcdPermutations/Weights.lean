import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local weight inequalities for the finite inequality of Appendix A

For a list of integers with all adjacent gcds at least `d` the weight of an entry `b` is `d / b`.
This file proves the inequalities about at most two entries between consecutive peaks, that is,
entries of weight greater than `1 / 2`, together with the bounds for two and three consecutive
nonpeaks.
-/

namespace ErdosAdjacentGcdPermutations

/-- Amount charged at a peak of weight `y` to the side whose neighbour is `n` times the peak
entry.  The value `n = 0` stands for no neighbour.  The three ranges are the rows of the table in
Appendix A.2: the side with `n = 2, 3, 4` respectively may exceed its budget and passes the excess
on to the other side. -/
noncomputable def tt (y : ℝ) (n : ℕ) : ℝ :=
  if 13 / 21 < y ∧ y ≤ 2 / 3 then (if n = 2 then -(1 / 12) else 1 / 12)
  else if 13 / 18 < y ∧ y ≤ 3 / 4 then (if n = 3 then -(1 / 24) else 1 / 24)
  else if 26 / 33 < y ∧ y ≤ 4 / 5 then (if n = 4 then -(1 / 60) else 1 / 60)
  else 0

lemma tt_add {y : ℝ} {m n : ℕ} (h : ¬ (m = n ∧ 2 ≤ m)) : 0 ≤ tt y m + tt y n := by
  unfold tt
  split_ifs <;> first | (exfalso; omega) | norm_num

lemma tt_half {y : ℝ} (hy : y ≤ 1) (n : ℕ) : y / 2 + tt y n ≤ 1 / 2 := by
  unfold tt
  split_ifs <;> linarith

lemma tt_gen (y : ℝ) (n : ℕ) : (y ≤ 2 / 3 ∧ tt y n ≤ 1 / 12) ∨ (y ≤ 3 / 4 ∧ tt y n ≤ 1 / 24) ∨
    (y ≤ 4 / 5 ∧ tt y n ≤ 1 / 60) ∨ tt y n ≤ 0 := by
  unfold tt
  split_ifs with h1 _ h2 _ h3 _
  · exact Or.inl ⟨h1.2, by norm_num⟩
  · exact Or.inl ⟨h1.2, by norm_num⟩
  · exact Or.inr (Or.inl ⟨h2.2, by norm_num⟩)
  · exact Or.inr (Or.inl ⟨h2.2, by norm_num⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3.2, by norm_num⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h3.2, by norm_num⟩))
  · exact Or.inr (Or.inr (Or.inr le_rfl))

lemma tt_two (y : ℝ) : (y ≤ 13 / 21 ∧ tt y 2 ≤ 0) ∨ (y ≤ 2 / 3 ∧ tt y 2 ≤ -(1 / 12)) ∨
    (2 / 3 < y ∧ y ≤ 3 / 4 ∧ tt y 2 ≤ 1 / 24) ∨ (2 / 3 < y ∧ y ≤ 4 / 5 ∧ tt y 2 ≤ 1 / 60) ∨
    (2 / 3 < y ∧ tt y 2 ≤ 0) := by
  by_cases h1 : y ≤ 13 / 21
  · left
    refine ⟨h1, ?_⟩
    unfold tt
    split_ifs <;> first | (exfalso; linarith) | norm_num
  · by_cases h2 : y ≤ 2 / 3
    · right; left
      exact ⟨h2, by rw [tt, ite_eq_left ⟨not_le.1 h1, h2⟩, ite_eq_left rfl]⟩
    · rcases tt_gen y 2 with h | h | h | h
      · exact absurd h.1 h2
      · exact Or.inr (Or.inr (Or.inl ⟨not_le.1 h2, h⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨not_le.1 h2, h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨not_le.1 h2, h⟩)))

lemma tt_three (y : ℝ) : (y ≤ 2 / 3 ∧ tt y 3 ≤ 1 / 12) ∨ (y ≤ 13 / 18 ∧ tt y 3 ≤ 0) ∨
    (y ≤ 3 / 4 ∧ tt y 3 ≤ -(1 / 24)) ∨ (3 / 4 < y ∧ y ≤ 4 / 5 ∧ tt y 3 ≤ 1 / 60) ∨
    (3 / 4 < y ∧ tt y 3 ≤ 0) := by
  by_cases h0 : y ≤ 2 / 3
  · left
    refine ⟨h0, ?_⟩
    unfold tt
    split_ifs <;> norm_num
  · by_cases h1 : y ≤ 13 / 18
    · right; left
      refine ⟨h1, ?_⟩
      unfold tt
      split_ifs <;> first | (exfalso; linarith) | norm_num
    · by_cases h2 : y ≤ 3 / 4
      · right; right; left
        refine ⟨h2, ?_⟩
        rw [tt, ite_eq_right (fun h => h0 h.2), ite_eq_left ⟨not_le.1 h1, h2⟩, ite_eq_left rfl]
      · rcases tt_gen y 3 with h | h | h | h
        · exact absurd h.1 h0
        · exact absurd h.1 h2
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨not_le.1 h2, h⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨not_le.1 h2, h⟩)))

lemma tt_four (y : ℝ) : (y ≤ 2 / 3 ∧ tt y 4 ≤ 1 / 12) ∨ (y ≤ 3 / 4 ∧ tt y 4 ≤ 1 / 24) ∨
    (y ≤ 26 / 33 ∧ tt y 4 ≤ 0) ∨ (y ≤ 4 / 5 ∧ tt y 4 ≤ -(1 / 60)) ∨
    (4 / 5 < y ∧ tt y 4 ≤ 0) := by
  by_cases h3 : y ≤ 3 / 4
  · rcases tt_gen y 4 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · by_cases h1 : y ≤ 2 / 3
      · exact Or.inl ⟨h1, h.2.trans (by norm_num)⟩
      · exact Or.inr (Or.inl ⟨h3, h.2.trans (by norm_num)⟩)
    · exact Or.inr (Or.inl ⟨h3, h.trans (by norm_num)⟩)
  · by_cases h1 : y ≤ 26 / 33
    · right; right; left
      refine ⟨h1, ?_⟩
      unfold tt
      split_ifs <;> first | (exfalso; linarith) | norm_num
    · by_cases h2 : y ≤ 4 / 5
      · right; right; right; left
        refine ⟨h2, ?_⟩
        rw [tt, ite_eq_right (fun h => h3 (h.2.trans (by norm_num))), ite_eq_right (fun h => h3 h.2),
          ite_eq_left ⟨not_le.1 h1, h2⟩, ite_eq_left rfl]
      · right; right; right; right
        refine ⟨not_le.1 h2, ?_⟩
        unfold tt
        split_ifs <;> first | (exfalso; linarith) | norm_num

/-- Splitting a neighbour quotient into the cases that matter. -/
lemma bins {n : ℕ} (hn : 2 ≤ n) {y v : ℝ} (hv : 0 < v) (h : y = n * v) :
    (n = 2 ∧ y = 2 * v) ∨ (n = 3 ∧ y = 3 * v) ∨ (n = 4 ∧ y = 4 * v) ∨ (5 ≤ n ∧ 5 * v ≤ y) := by
  rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n) with rfl | rfl | rfl | h5
  · left; exact ⟨rfl, by rw [h]; norm_num⟩
  · right; left; exact ⟨rfl, by rw [h]; norm_num⟩
  · right; right; left; exact ⟨rfl, by rw [h]; norm_num⟩
  · right; right; right
    refine ⟨h5, ?_⟩
    rw [h]
    have : (5 : ℝ) ≤ n := by exact_mod_cast h5
    gcongr

lemma lt_step {m n : ℕ} (hmn : n < m) {x y v : ℝ} (hv : 0 < v) (hx : x = m * v) (hy : y = n * v) :
    y + v ≤ x := by
  have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hmn
  rw [hx, hy]
  nlinarith

/-- One nonpeak between two peaks. -/
lemma gap_one {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ≠ n) {s x y : ℝ} (hs : 0 < s)
    (hx : x = m * s) (hy : y = n * s) (hx1 : x ≤ 1) (hy1 : y ≤ 1) :
    (x + y) / 2 + s + tt x m + tt y n ≤ 13 / 12 := by
  wlog h : n < m generalizing m n x y
  · have := this hn hm hmn.symm hy hx hy1 hx1 (by omega)
    linarith
  have h1 := lt_step h hs hx hy
  have h2 : m = n + 1 ∨ y + 2 * s ≤ x := by
    rcases (by omega : m = n + 1 ∨ n + 2 ≤ m) with h | h
    · exact Or.inl h
    · right
      have : (n : ℝ) + 2 ≤ m := by exact_mod_cast h
      rw [hx, hy]
      nlinarith
  have h3 : m = n + 1 → x = y + s := by
    rintro rfl
    rw [hx, hy]
    push_cast
    ring
  have h4 : x = y + s ∨ y + 2 * s ≤ x := h2.imp_left h3
  have hxt := tt_gen x m
  rcases bins hn hs hy with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨-, e⟩
  · rcases tt_two y with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h5', h6⟩ | ⟨h5, h5', h6⟩ | ⟨h5, h6⟩ <;>
    rcases hxt with ⟨h7, h8⟩ | ⟨h7, h8⟩ | ⟨h7, h8⟩ | h8 <;> rcases h4 with h4 | h4 <;> linarith
  · rcases tt_three y with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h5', h6⟩ | ⟨h5, h6⟩ <;>
    rcases hxt with ⟨h7, h8⟩ | ⟨h7, h8⟩ | ⟨h7, h8⟩ | h8 <;> rcases h4 with h4 | h4 <;> linarith
  · rcases tt_four y with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    rcases hxt with ⟨h7, h8⟩ | ⟨h7, h8⟩ | ⟨h7, h8⟩ | h8 <;> rcases h4 with h4 | h4 <;> linarith
  · rcases tt_gen y n with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | h6 <;>
    rcases hxt with ⟨h7, h8⟩ | ⟨h7, h8⟩ | ⟨h7, h8⟩ | h8 <;> linarith

/-- One side of a gap with two nonpeaks, when the nonpeak has weight at most `1 / 3`. -/
lemma side_third {n : ℕ} (hn : 2 ≤ n) {y v : ℝ} (hv : 0 < v) (hy : y = n * v) (hy1 : y ≤ 1)
    (h : v ≤ 1 / 3) : y / 2 + v + tt y n ≤ 5 / 6 := by
  rcases bins hn hv hy with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨-, e⟩
  · rcases tt_two y with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h5', h6⟩ | ⟨h5, h5', h6⟩ | ⟨h5, h6⟩ <;> linarith
  · rcases tt_three y with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h5', h6⟩ | ⟨h5, h6⟩ <;> linarith
  · rcases tt_four y with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
  · rcases tt_gen y n with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | h6 <;> linarith

/-- One side of a gap with two nonpeaks, when the nonpeak has weight at most `1 / 4`. -/
lemma side_quarter {n : ℕ} (hn : 2 ≤ n) {y v : ℝ} (hv : 0 < v) (hy : y = n * v) (hy1 : y ≤ 1)
    (h : v ≤ 1 / 4) : y / 2 + v + tt y n ≤ 3 / 4 := by
  rcases bins hn hv hy with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨-, e⟩
  · rcases tt_two y with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h5', h6⟩ | ⟨h5, h5', h6⟩ | ⟨h5, h6⟩ <;> linarith
  · rcases tt_three y with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h5', h6⟩ | ⟨h5, h6⟩ <;> linarith
  · rcases tt_four y with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
  · rcases tt_gen y n with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | h6 <;> linarith

set_option maxHeartbeats 1600000 in
/-- Two nonpeaks when the first one exceeds `1 / 3`: here `x = D * v`. -/
lemma gap_two_core {D n : ℕ} (hD : 3 ≤ D) (hn : 2 ≤ n) (hne : n ≠ D) {x y v : ℝ} (hv : 0 < v)
    (hx : x = D * v) (hy : y = n * v) (hx0 : 2 / 3 < x) (hx1 : x ≤ 1) (hy1 : y ≤ 1) :
    x + tt x 2 + y / 2 + v + tt y n ≤ 13 / 8 := by
  have h1 : y + v ≤ x ∨ x + v ≤ y := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (lt_step h hv hx hy)
    · exact Or.inr (lt_step h hv hy hx)
  have hxt : (x ≤ 3 / 4 ∧ tt x 2 ≤ 1 / 24) ∨ (x ≤ 4 / 5 ∧ tt x 2 ≤ 1 / 60) ∨ tt x 2 ≤ 0 := by
    rcases tt_gen x 2 with h | h
    · exact absurd h.1 (not_le.2 hx0)
    · exact h
  have hDb : (D = 3 ∧ x = 3 * v) ∨ (D = 4 ∧ x = 4 * v) ∨ 5 * v ≤ x := by
    rcases bins (by omega : 2 ≤ D) hv hx with h | h | h | h
    · omega
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h.2)
  rcases bins hn hv hy with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨h5, e⟩
  · rcases hDb with ⟨-, e'⟩ | ⟨-, e'⟩ | e' <;>
    rcases tt_two y with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h5', h6⟩ | ⟨h5, h5', h6⟩ | ⟨h5, h6⟩ <;>
    rcases hxt with ⟨h7, h8⟩ | ⟨h7, h8⟩ | h8 <;> rcases h1 with h1 | h1 <;> linarith
  · rcases hDb with ⟨h, -⟩ | ⟨-, e'⟩ | e'
    · omega
    all_goals
      rcases tt_three y with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h5', h6⟩ | ⟨h5, h6⟩ <;>
      rcases hxt with ⟨h7, h8⟩ | ⟨h7, h8⟩ | h8 <;> rcases h1 with h1 | h1 <;> linarith
  · rcases hDb with ⟨-, e'⟩ | ⟨h, -⟩ | e'
    · rcases tt_four y with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
      rcases hxt with ⟨h7, h8⟩ | ⟨h7, h8⟩ | h8 <;> rcases h1 with h1 | h1 <;> linarith
    · omega
    · rcases tt_four y with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
      rcases hxt with ⟨h7, h8⟩ | ⟨h7, h8⟩ | h8 <;> rcases h1 with h1 | h1 <;> linarith
  · rcases hDb with ⟨-, e'⟩ | ⟨-, e'⟩ | e' <;>
    rcases tt_gen y n with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | h6 <;>
    rcases hxt with ⟨h7, h8⟩ | ⟨h7, h8⟩ | h8 <;> rcases h1 with h1 | h1 <;> linarith

/-- Relation between the weights `u, v` of adjacent entries: `p * u = q * v ≤ 1`. -/
def Lnk (p q : ℕ) (u v : ℝ) : Prop :=
  0 < p ∧ 0 < q ∧ Nat.Coprime p q ∧ p ≠ q ∧ (p : ℝ) * u = q * v ∧ (p : ℝ) * u ≤ 1

lemma Lnk.symm {p q : ℕ} {u v : ℝ} (h : Lnk p q u v) : Lnk q p v u :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.1 ▸ h.2.2.2.2.2⟩

lemma quot_le {p k : ℕ} {u c : ℝ} (hu : c < u) (hc : 0 ≤ c) (h : (p : ℝ) * u ≤ 1)
    (hk : 1 ≤ (k + 1 : ℕ) * c) : p ≤ k := by
  by_contra hlt
  have h1 : ((k + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast (by omega : k + 1 ≤ p)
  have h2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  nlinarith

/-- Two adjacent nonpeaks do not both exceed `1 / 3`. -/
lemma not_both_third {p q : ℕ} {u v : ℝ} (h : Lnk p q u v) (hu : u ≤ 1 / 2) (hv : v ≤ 1 / 2) :
    u ≤ 1 / 3 ∨ v ≤ 1 / 3 := by
  obtain ⟨hp, hq, -, hne, he, h1⟩ := h
  by_contra hc
  push Not at hc
  have hp2 : p ≤ 2 := quot_le hc.1 (by norm_num) h1 (by norm_num)
  have hq2 : q ≤ 2 := quot_le hc.2 (by norm_num) (he ▸ h1) (by norm_num)
  interval_cases p <;> interval_cases q <;> norm_num at he hne <;> linarith

/-- Two adjacent weights do not both lie in `(1 / 4, 1 / 3]`. -/
lemma not_both_quarter {p q : ℕ} {u v : ℝ} (h : Lnk p q u v) (hu : u ≤ 1 / 3) (hv : v ≤ 1 / 3) :
    u ≤ 1 / 4 ∨ v ≤ 1 / 4 := by
  obtain ⟨hp, hq, -, hne, he, h1⟩ := h
  by_contra hc
  push Not at hc
  have hp2 : p ≤ 3 := quot_le hc.1 (by norm_num) h1 (by norm_num)
  have hq2 : q ≤ 3 := quot_le hc.2 (by norm_num) (he ▸ h1) (by norm_num)
  interval_cases p <;> interval_cases q <;> norm_num at he hne <;> linarith

/-- If the first of two adjacent nonpeaks exceeds `1 / 3`, then `2 * u = D * v` for an integer
`D ≥ 3`. -/
lemma big_ratio {p q : ℕ} {u v : ℝ} (h : Lnk p q u v) (hu0 : 1 / 3 < u)
    (hv : v ≤ 1 / 3) : ∃ D : ℕ, 3 ≤ D ∧ 2 * u = D * v := by
  obtain ⟨hp, hq, hcop, hne, he, h1⟩ := h
  have hp2 : p ≤ 2 := quot_le hu0 (by norm_num) h1 (by norm_num)
  have hpq : p < q := by
    by_contra hc
    have : (q : ℝ) ≤ p := by exact_mod_cast (not_lt.1 hc)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
    nlinarith
  interval_cases p
  · refine ⟨2 * q, by omega, ?_⟩
    push_cast at he ⊢
    linarith
  · refine ⟨q, by omega, ?_⟩
    push_cast at he
    linarith

/-- Two nonpeaks between two peaks. -/
lemma gap_two {p q m n : ℕ} {u v x y : ℝ} (h : Lnk p q u v) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hu0 : 0 < u) (hv0 : 0 < v) (hu : u ≤ 1 / 2) (hv : v ≤ 1 / 2) (hx : x = m * u) (hy : y = n * v)
    (hx1 : x ≤ 1) (hy1 : y ≤ 1) (hxy : x ≠ y) :
    (x + y) / 2 + u + v + tt x m + tt y n ≤ 13 / 8 := by
  by_cases hu3 : u ≤ 1 / 3
  · by_cases hv3 : v ≤ 1 / 3
    · have h1 := side_third hm hu0 hx hx1 hu3
      have h2 := side_third hn hv0 hy hy1 hv3
      rcases not_both_quarter h hu3 hv3 with h4 | h4
      · have h3 := side_quarter hm hu0 hx hx1 h4
        linarith
      · have h3 := side_quarter hn hv0 hy hy1 h4
        linarith
    · rw [not_le] at hv3
      obtain ⟨D, hD, he⟩ := big_ratio h.symm hv3 hu3
      have hn2 : n = 2 := by
        have := quot_le (k := 2) hv3 (by norm_num) (hy ▸ hy1) (by norm_num)
        omega
      subst hn2
      push_cast at hy
      have := gap_two_core hD hm (fun h => hxy (by rw [hx, hy, he, h])) hu0 (hy.trans he) hx
        (by linarith) hy1 hx1
      linarith
  · rw [not_le] at hu3
    have hv3 : v ≤ 1 / 3 := (not_both_third h hu hv).resolve_left (by linarith)
    obtain ⟨D, hD, he⟩ := big_ratio h hu3 hv3
    have hm2 : m = 2 := by
      have := quot_le (k := 2) hu3 (by norm_num) (hx ▸ hx1) (by norm_num)
      omega
    subst hm2
    push_cast at hx
    have := gap_two_core hD hn (fun h => hxy (by rw [hx, hy, he, h])) hv0 (hx.trans he) hy
      (by linarith) hx1 hy1
    linarith

lemma two_sum {p q : ℕ} {u v : ℝ} (h : Lnk p q u v) (hu : u ≤ 1 / 2) (hv : v ≤ 1 / 2) :
    u + v ≤ 5 / 6 := by
  rcases not_both_third h hu hv with h | h <;> linarith

lemma ratio_cases {D : ℕ} (hD : 3 ≤ D) {u v : ℝ} (hu : u ≤ 1 / 2) (hv : 1 / 6 < v)
    (h : 2 * u = D * v) : 2 * u = 3 * v ∨ 2 * u = 4 * v ∨ 2 * u = 5 * v := by
  have h5 : D ≤ 5 := quot_le hv (by norm_num) (by linarith) (by norm_num)
  interval_cases D <;> norm_num at h <;> simp [h]

/-- Three consecutive nonpeaks weigh at most `7 / 6`. -/
lemma three_sum {p q r t : ℕ} {u v w : ℝ} (h : Lnk p q u v) (h' : Lnk r t v w) (huw : u ≠ w)
    (hv0 : 0 < v) (hu : u ≤ 1 / 2) (hv : v ≤ 1 / 2) (hw : w ≤ 1 / 2) : u + v + w ≤ 7 / 6 := by
  by_cases h1 : u ≤ 1 / 3
  · rcases not_both_third h' hv hw with h2 | h2 <;> linarith
  · by_cases h2 : w ≤ 1 / 3
    · rcases not_both_third h hu hv with h3 | h3 <;> linarith
    · rw [not_le] at h1 h2
      have hv3 : v ≤ 1 / 3 := (not_both_third h hu hv).resolve_left (by linarith)
      by_cases h6 : v ≤ 1 / 6
      · linarith
      · rw [not_le] at h6
        obtain ⟨D, hD, he⟩ := big_ratio h h1 hv3
        obtain ⟨E, hE, he'⟩ := big_ratio h'.symm h2 hv3
        rcases ratio_cases hD hu h6 he with a | a | a <;>
          rcases ratio_cases hE hw h6 he' with b | b | b <;>
          first
          | exact absurd (by linarith) huw
          | linarith

/-- Adjacent entries with gcd at least `d` have linked weights. -/
lemma exists_lnk {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hd : d ≤ Nat.gcd a b) :
    ∃ p q, Lnk p q ((d : ℝ) / a) ((d : ℝ) / b) := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
  have hg' : (0 : ℝ) < Nat.gcd a b := by exact_mod_cast hg
  have ea : (a : ℝ) = Nat.gcd a b * (a / Nat.gcd a b : ℕ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have eb : (b : ℝ) = Nat.gcd a b * (b / Nat.gcd a b : ℕ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have hp : 0 < a / Nat.gcd a b := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg
  have hq : 0 < b / Nat.gcd a b := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg
  have hp' : (0 : ℝ) < (a / Nat.gcd a b : ℕ) := by exact_mod_cast hp
  have hq' : (0 : ℝ) < (b / Nat.gcd a b : ℕ) := by exact_mod_cast hq
  have e1 : ((a / Nat.gcd a b : ℕ) : ℝ) * ((d : ℝ) / a) = d / Nat.gcd a b := by
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [← mul_div_assoc, div_eq_div_iff ha' hg'.ne']
    conv_rhs => rw [ea]
    ring
  have e2 : ((b / Nat.gcd a b : ℕ) : ℝ) * ((d : ℝ) / b) = d / Nat.gcd a b := by
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [← mul_div_assoc, div_eq_div_iff hb' hg'.ne']
    conv_rhs => rw [eb]
    ring
  refine ⟨a / Nat.gcd a b, b / Nat.gcd a b, hp, hq, Nat.coprime_div_gcd_div_gcd hg, fun h => ?_,
    e1.trans e2.symm, ?_⟩
  · refine hab ?_
    rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left a b), h, Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
  · rw [e1, div_le_one hg']
    exact_mod_cast hd

/-- The neighbour of a peak is a multiple of it. -/
lemma peak_mult {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hd : d ≤ Nat.gcd a b)
    (hp : a < 2 * d) : ∃ n, 2 ≤ n ∧ b = n * a := by
  have h1 : Nat.gcd a b = a := by
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left a b
    have hk1 : k < 2 := by
      by_contra h
      have : Nat.gcd a b * 2 ≤ Nat.gcd a b * k := Nat.mul_le_mul_left _ (by omega)
      omega
    interval_cases k
    · omega
    · omega
  obtain ⟨n, hn⟩ := Nat.gcd_eq_left_iff_dvd.1 h1
  refine ⟨n, ?_, by rw [hn, mul_comm]⟩
  by_contra h
  interval_cases n <;> omega

end ErdosAdjacentGcdPermutations
