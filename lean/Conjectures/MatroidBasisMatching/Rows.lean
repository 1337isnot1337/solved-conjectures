import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rows built one vertex at a time

A row `z : ℕ → ℕ` records, for each `j`, how many admissible `j`-subsets a ground set has.
Adding a free vertex sends `z j` to `z j + z (j - 1)` (`adj`), and a core with threshold `t`
truncates the row at `t` (`cut`).  Both operations preserve log-concavity in the two-index form
`LC`, and ratios of rows are monotone (`row_chain`).  Binomial coefficients are the row built from
the unit mass at zero, which gives `choose_cross`.
-/

namespace MatroidBasisMatching

open Finset

/-- Add one free vertex to the ground set of a row. -/
def adj (z : ℕ → ℕ) : ℕ → ℕ
  | 0 => z 0
  | j + 1 => z (j + 1) + z j

/-- Keep only the entries below the threshold `t`. -/
def cut (t : ℕ) (z : ℕ → ℕ) : ℕ → ℕ := fun j => if j < t then z j else 0

/-- Log-concavity in the form `z i * z (j + 1) ≤ z (i + 1) * z j` for `i ≤ j`. -/
def LC (z : ℕ → ℕ) : Prop := ∀ i j, i ≤ j → z i * z (j + 1) ≤ z (i + 1) * z j

/-- The unit mass at zero. -/
def unit0 : ℕ → ℕ := fun j => if j = 0 then 1 else 0

lemma adj_zero (z : ℕ → ℕ) : adj z 0 = z 0 := rfl
lemma adj_succ (z : ℕ → ℕ) (j : ℕ) : adj z (j + 1) = z (j + 1) + z j := rfl

lemma LC.adj {z : ℕ → ℕ} (h : LC z) : LC (adj z) := by
  intro i j hij
  rcases i with _ | i
  · rcases j with _ | j
    · simp only [adj_zero, adj_succ]; exact (mul_comm _ _).le
    · simp only [adj_zero, adj_succ]
      have h1 := h 0 (j + 1) (by omega)
      nlinarith [Nat.zero_le (z 1 * z j), h 0 (j + 1) (by omega)]
  · obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp only [adj_succ]
    have h1 := h (i + 1) (j + 1) hij
    have h2 := h i j (by omega)
    have h3 : z i * z (j + 1 + 1) ≤ z (i + 1 + 1) * z j := by
      rcases Nat.lt_or_ge i j with hlt | hge
      · exact (h i (j + 1) (by omega)).trans (h (i + 1) j (by omega))
      · obtain rfl : i = j := by omega
        exact (mul_comm _ _).le
    nlinarith

lemma LC.cut {z : ℕ → ℕ} (h : LC z) (t : ℕ) : LC (cut t z) := by
  intro i j hij
  simp only [MatroidBasisMatching.cut]
  by_cases h1 : j + 1 < t
  · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_left (by omega), ite_eq_left (by omega)]; exact h i j hij
  · rw [ite_eq_right h1]; simp

lemma LC.iter {z : ℕ → ℕ} (h : LC z) (e : ℕ) : LC (MatroidBasisMatching.adj^[e] z) := by
  induction e with
  | zero => exact h
  | succ e ih => rw [Function.iterate_succ_apply']; exact ih.adj

lemma lc_unit0 : LC unit0 := by
  intro i j _
  simp [unit0]

lemma adj_mono {y z : ℕ → ℕ} (h : ∀ j, y j ≤ z j) : ∀ j, adj y j ≤ adj z j
  | 0 => h 0
  | _ + 1 => Nat.add_le_add (h _) (h _)

lemma iter_mono {y z : ℕ → ℕ} (h : ∀ j, y j ≤ z j) (e : ℕ) :
    ∀ j, adj^[e] y j ≤ adj^[e] z j := by
  induction e with
  | zero => exact h
  | succ e ih => simp only [Function.iterate_succ_apply']; exact adj_mono ih

lemma le_adj (z : ℕ → ℕ) : ∀ j, z j ≤ adj z j
  | 0 => le_rfl
  | _ + 1 => Nat.le_add_right _ _

lemma adj_iter_unit0 (n : ℕ) : adj^[n] unit0 = n.choose := by
  induction n with
  | zero => ext j; rcases j with _ | j <;> simp [unit0]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext j
    rcases j with _ | j
    · simp [adj_zero]
    · rw [adj_succ, Nat.choose_succ_succ, add_comm]

lemma adj_add (y z : ℕ → ℕ) : adj (fun j => y j + z j) = fun j => adj y j + adj z j := by
  ext j; rcases j with _ | j <;> simp only [adj_zero, adj_succ]; omega

lemma iter_add (e : ℕ) (y z : ℕ → ℕ) :
    adj^[e] (fun j => y j + z j) = fun j => adj^[e] y j + adj^[e] z j := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [Function.iterate_succ_apply', ih, adj_add]

/-- A point mass of size `c` at `t`, after `e` free vertices. -/
lemma iter_point (e t c : ℕ) : ∀ j, adj^[e] (fun j => if j = t then c else 0) j =
    if t ≤ j then c * e.choose (j - t) else 0 := by
  induction e with
  | zero =>
    intro j
    rcases lt_trichotomy j t with h | h | h
    · simp [h.ne, Nat.not_le.2 h]
    · simp [h]
    · have : (0 : ℕ).choose (j - t) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h.ne', h.le, this]
  | succ e ih =>
    intro j
    rw [Function.iterate_succ_apply']
    rcases j with _ | j
    · rw [adj_zero, ih]; rcases t with _ | t <;> simp
    · rw [adj_succ, ih, ih]
      rcases lt_trichotomy (j + 1) t with h | h | h
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      · subst h; simp
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
          show j + 1 - t = (j - t) + 1 by omega, Nat.choose_succ_succ]; ring

/-- Rows after `N` free vertices as a convolution. -/
lemma iter_eq_sum (N : ℕ) (z : ℕ → ℕ) : ∀ r, adj^[N] z r =
    ∑ j ∈ range (r + 1), z j * N.choose (r - j) := by
  induction N with
  | zero =>
    intro r
    rw [sum_range_succ, sum_eq_zero]
    · simp
    · intro j hj
      rw [mem_range] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
  | succ N ih =>
    intro r
    rw [Function.iterate_succ_apply']
    rcases r with _ | r
    · rw [adj_zero, ih]; simp
    · rw [adj_succ, ih, ih, sum_range_succ, sum_range_succ _ (r + 1)]
      have : ∀ j ∈ range (r + 1), z j * (N + 1).choose (r + 1 - j) =
          z j * N.choose (r + 1 - j) + z j * N.choose (r - j) := by
        intro j hj
        rw [mem_range] at hj
        rw [show r + 1 - j = (r - j) + 1 by omega, Nat.choose_succ_succ]; ring
      rw [sum_congr rfl this, sum_add_distrib]
      simp; ring

/-- Moving a core past one vertex: the sets whose `t`-th element is that vertex. -/
lemma adj_cut (t : ℕ) (ht : 1 ≤ t) (z : ℕ → ℕ) :
    adj (cut t z) = fun j => cut t (adj z) j + if j = t then z (t - 1) else 0 := by
  ext j
  rcases j with _ | j
  · simp only [adj_zero, cut]; rw [ite_eq_right (by omega : ¬ 0 = t)]; rfl
  · simp only [adj_succ, cut]
    rcases lt_trichotomy (j + 1) t with h | h | h
    · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left h, ite_eq_right h.ne]; rfl
    · subst h; simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- One step of the ratio comparison between an earlier and a later row. -/
lemma row_step {z : ℕ → ℕ} (h : LC z) (k : ℕ) : ∀ i j, i ≤ j →
    adj^[k] z i * z (j + 1) ≤ adj^[k] z (i + 1) * z j := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro i j hij
    simp only [Function.iterate_succ_apply']
    have h1 := ih i j hij
    rcases i with _ | i
    · simp only [adj_zero, adj_succ]; nlinarith [Nat.zero_le (adj^[k] z 0 * z j)]
    · simp only [adj_succ]
      have h2 := ih i j (by omega)
      nlinarith

/-- The written inequality (2): adding a vertex to an earlier row at a larger index
multiplies by at least as much as adding it to a later row at a smaller index. -/
lemma row_ratio {z : ℕ → ℕ} (h : LC z) (d k : ℕ) {j l : ℕ} (hjl : j ≤ l) :
    adj^[d] z l * adj^[d + k + 1] z j ≤ adj^[d + 1] z l * adj^[d + k] z j := by
  have e : ∀ i, adj^[d + k] z i = adj^[k] (adj^[d] z) i := fun i => by
    rw [← Function.iterate_add_apply, add_comm]
  have hs := row_step (h.iter d) k
  rw [Function.iterate_succ_apply' _ (d + k), Function.iterate_succ_apply' _ d]
  rcases j with _ | j
  · rw [adj_zero]; exact Nat.mul_le_mul_right _ (le_adj _ _)
  · obtain ⟨l, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    rw [adj_succ, adj_succ, e, e]
    have := hs j l (by omega)
    nlinarith

/-- Ratios of rows over `s` further vertices. -/
lemma row_chain {z : ℕ → ℕ} (h : LC z) (d k : ℕ) {j l : ℕ} (hjl : j ≤ l)
    (hl : 0 < adj^[d] z l) (hj : 0 < adj^[d] z j) (s : ℕ) :
    adj^[d] z l * adj^[d + k + s] z j ≤ adj^[d + s] z l * adj^[d + k] z j := by
  have mono : ∀ (e a i : ℕ), adj^[a] z i ≤ adj^[a + e] z i := by
    intro e a i
    induction e with
    | zero => exact le_rfl
    | succ e ih =>
      rw [← add_assoc, Function.iterate_succ_apply']; exact ih.trans (le_adj _ _)
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
    have h1 := row_ratio h (d + s) k hjl
    have p1 : 0 < adj^[d + s] z l := hl.trans_le (mono _ _ _)
    have p2 : 0 < adj^[d + k + s] z j := by
      rw [add_assoc]; exact hj.trans_le (mono _ _ _)
    rw [show d + s + k = d + k + s by omega] at h1
    have h2 := Nat.mul_le_mul ih h1
    rw [← add_assoc, ← add_assoc]
    refine Nat.le_of_mul_le_mul_left (c := adj^[d + s] z l * adj^[d + k + s] z j) ?_
      (Nat.mul_pos p1 p2)
    calc _ = adj^[d] z l * adj^[d + k + s] z j *
          (adj^[d + s] z l * adj^[d + k + s + 1] z j) := by ring
      _ ≤ _ := h2
      _ = _ := by ring

/-- Monotone ratios of binomial coefficients: for `x ≤ y` and `u ≤ v`, adding `s` to the top
index helps `choose _ v` at `x` at least as much as `choose _ u` at `y`. -/
theorem choose_cross {x y u v : ℕ} (hxy : x ≤ y) (huv : u ≤ v) (s : ℕ) :
    x.choose v * (y + s).choose u ≤ (x + s).choose v * y.choose u := by
  rcases Nat.lt_or_ge x v with h | h
  · rw [Nat.choose_eq_zero_of_lt h]; simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hxy
  have := row_chain lc_unit0 x k huv (by rw [adj_iter_unit0]; exact Nat.choose_pos h)
    (by rw [adj_iter_unit0]; exact Nat.choose_pos (huv.trans h)) s
  simpa only [adj_iter_unit0] using this

end MatroidBasisMatching
