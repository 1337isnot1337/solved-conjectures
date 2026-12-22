import Conjectures.BellSkandera.Rounding

/-!
# Bell–Skandera: linear bounds for shadows

For positive integers `a, b` the cone construction gives `b * minShadow h n ≤ a * n + W` for
every `n`, where `W` is the sum over `j < h` of the maxima over `A` of
`b C(A, j) - a C(A, j + 1)` (`minShadow_linear`). The maximum is attained at
`A = j + ⌊j b / a⌋` (`choose_linear_le`). The function `psi` computes `W` (`minShadow_psi`).
-/

namespace BellSkandera

open Finset

lemma minShadowOn_rank_zero (N n : ℕ) (hn : n ≤ 1) : minShadowOn N 0 n = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
  · have := minShadowOn_le (N := N) (h := 0) (A := ∅) (empty_subset _)
    simpa using this
  · have := minShadowOn_le (N := N) (h := 0) (A := {∅}) (by simp)
    simpa using this

theorem minShadowOn_linear {a b : ℕ} {w : ℕ → ℕ}
    (hw : ∀ j A : ℕ, b * A.choose j ≤ a * A.choose (j + 1) + w j) :
    ∀ N h n, n ≤ N.choose h → b * minShadowOn N h n ≤ a * n + ∑ j ∈ range h, w j := by
  intro N
  induction N with
  | zero =>
    intro h n hn
    rcases h with _ | h
    · rw [minShadowOn_rank_zero _ _ (by simpa using hn)]; simp
    · have : n = 0 := by simpa using hn
      subst this
      have := minShadowOn_le (N := 0) (h := h + 1) (A := ∅) (empty_subset _)
      have h0 : minShadowOn 0 (h + 1) 0 = 0 := by simpa using this
      rw [h0]; simp
  | succ N ih =>
    intro h n hn
    rcases h with _ | h
    · rw [minShadowOn_rank_zero _ _ (by simpa using hn)]; simp
    by_cases hs : n ≤ N.choose (h + 1)
    · exact (Nat.mul_le_mul_left b (minShadowOn_le_of_le (Nat.le_succ N) hs)).trans (ih _ _ hs)
    · push Not at hs
      obtain ⟨u, rfl⟩ : ∃ u, n = N.choose (h + 1) + u := ⟨n - N.choose (h + 1), by omega⟩
      have hu : u ≤ N.choose h := by have := Nat.choose_succ_succ' N h; omega
      have h1 := Nat.mul_le_mul_left b (minShadowOn_cone hu)
      have h2 := ih h u hu
      have h3 := hw h N
      rw [sum_range_succ]
      nlinarith

theorem minShadow_linear {a b : ℕ} {w : ℕ → ℕ}
    (hw : ∀ j A : ℕ, b * A.choose j ≤ a * A.choose (j + 1) + w j) {h : ℕ} (hh : 1 ≤ h) (n : ℕ) :
    b * minShadow h n ≤ a * n + ∑ j ∈ range h, w j :=
  (Nat.mul_le_mul_left b (minShadow_le_minShadowOn (le_choose_add n h hh))).trans
    (minShadowOn_linear hw _ _ _ (le_choose_add n h hh))

/-- The maximizing index. -/
def topIdx (a b j : ℕ) : ℕ := j + j * b / a

lemma le_topIdx (a b j : ℕ) : j ≤ topIdx a b j := Nat.le_add_right _ _

/-- `b C(A, j) - a C(A, j + 1)` is largest at `A = topIdx a b j`. -/
lemma choose_linear_le {a b : ℕ} (ha : 0 < a) (j A : ℕ) :
    (b : ℤ) * A.choose j - a * A.choose (j + 1) ≤
      b * (topIdx a b j).choose j - a * (topIdx a b j).choose (j + 1) := by
  rcases j with _ | j
  · simp [topIdx]; positivity
  set T := topIdx a b (j + 1) with hT
  have hTv : T = j + 1 + (j + 1) * b / a := rfl
  set f : ℕ → ℤ := fun A => (b : ℤ) * A.choose (j + 1) - a * A.choose (j + 1 + 1) with hf
  have hdiff : ∀ A, f (A + 1) - f A = b * A.choose j - a * A.choose (j + 1) := by
    intro A
    simp only [hf, Nat.choose_succ_succ' A]
    push_cast; ring
  have hmul : ∀ A, j ≤ A → ((A.choose (j + 1) : ℕ) : ℤ) * (j + 1) = A.choose j * (A - j) := by
    intro A hA
    have h1 : ((A.choose (j + 1) * (j + 1) : ℕ) : ℤ) = ((A.choose j * (A - j) : ℕ) : ℤ) := by
      rw [Nat.choose_succ_right_eq]
    push_cast [Nat.cast_sub hA] at h1
    exact h1
  have hup : ∀ A, A < T → f A ≤ f (A + 1) := by
    intro A hA
    have hd := hdiff A
    rcases Nat.lt_or_ge A j with h | h
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)] at hd
      simp at hd; omega
    · have h1 : (A - j) ≤ (j + 1) * b / a := by omega
      rw [Nat.le_div_iff_mul_le ha] at h1
      have h2 : ((A : ℤ) - j) * a ≤ (j + 1) * b := by
        have : (((A - j) * a : ℕ) : ℤ) ≤ (((j + 1) * b : ℕ) : ℤ) := by exact_mod_cast h1
        push_cast [Nat.cast_sub h] at this; exact this
      have h3 := hmul A h
      have hc : (0 : ℤ) ≤ A.choose j := by positivity
      have h4 : 0 ≤ ((b : ℤ) * A.choose j - a * A.choose (j + 1)) * (j + 1) := by
        have := mul_nonneg hc (sub_nonneg.2 h2)
        linear_combination this + (a : ℤ) * h3
      have := nonneg_of_mul_nonneg_left h4 (by positivity)
      linarith
  have hdown : ∀ A, T ≤ A → f (A + 1) ≤ f A := by
    intro A hA
    have hd := hdiff A
    have h : j ≤ A := (Nat.le_succ j).trans ((le_topIdx a b (j + 1)).trans hA)
    have h1 : (j + 1) * b / a < A - j := by omega
    rw [Nat.div_lt_iff_lt_mul ha] at h1
    have h2 : ((j : ℤ) + 1) * b ≤ (A - j) * a := by
      have : (((j + 1) * b : ℕ) : ℤ) ≤ (((A - j) * a : ℕ) : ℤ) := by exact_mod_cast h1.le
      push_cast [Nat.cast_sub h] at this; exact this
    have h3 := hmul A h
    have hc : (0 : ℤ) ≤ A.choose j := by positivity
    have h4 : 0 ≤ ((a : ℤ) * A.choose (j + 1) - b * A.choose j) * (j + 1) := by
      have := mul_nonneg hc (sub_nonneg.2 h2)
      linear_combination this - (a : ℤ) * h3
    have := nonneg_of_mul_nonneg_left h4 (by positivity)
    linarith
  change f A ≤ f T
  rcases le_total A T with h | h
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h
    have : ∀ e, A + e ≤ T → f A ≤ f (A + e) := by
      intro e
      induction e with
      | zero => intro _; exact le_rfl
      | succ e ih => intro h; exact (ih (by omega)).trans (hup _ (by omega))
    rw [he]; exact this e (by omega)
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h
    have : ∀ e, f (T + e) ≤ f T := by
      intro e
      induction e with
      | zero => exact le_rfl
      | succ e ih => exact (hdown _ (Nat.le_add_right _ _)).trans ih
    rw [he]; exact this e

/-- `raise d X J c` is `C(X + d, J)` when `c = C(X, J)` and `J ≤ X`. -/
def raise : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, c => c
  | d + 1, X, J, c => raise d (X + 1) J (c * (X + 1) / (X + 1 - J))

lemma raise_eq (d : ℕ) : ∀ X J, J ≤ X → raise d X J (X.choose J) = (X + d).choose J := by
  induction d with
  | zero => intro X J _; rfl
  | succ d ih =>
    intro X J h
    have h1 := Nat.choose_mul_succ_eq X J
    rw [raise, h1, Nat.mul_div_cancel _ (by omega), ih (X + 1) J (by omega)]
    congr 1; omega

/-- The largest value of `b C(A, j) - a C(A, j + 1)`, from `c = C(A, j)` at `A = topIdx a b j`. -/
def wVal (a b j A c : ℕ) : ℕ := c * (b * (j + 1) - a * (A - j)) / (j + 1)

/-- `psi a b t j A c s` adds to `s` the values `wVal` for `t` indices starting with `j`, where
`A = topIdx a b j` and `c = C(A, j)`. -/
def psi (a b : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, s => s
  | t + 1, j, A, c, s =>
      psi a b t (j + 1) (topIdx a b (j + 1))
        (raise (topIdx a b (j + 1) - (A + 1)) (A + 1) (j + 1) (c * (A + 1) / (j + 1)))
        (s + wVal a b j A c)

lemma topIdx_succ (a b j : ℕ) : topIdx a b j + 1 ≤ topIdx a b (j + 1) := by
  have : j * b / a ≤ (j + 1) * b / a := Nat.div_le_div_right (by nlinarith)
  simp only [topIdx]; omega

lemma psi_eq (a b t : ℕ) : ∀ j s, psi a b t j (topIdx a b j) ((topIdx a b j).choose j) s =
    s + ∑ i ∈ range t, wVal a b (j + i) (topIdx a b (j + i)) ((topIdx a b (j + i)).choose (j + i)) := by
  induction t with
  | zero => intro j s; simp [psi]
  | succ t ih =>
    intro j s
    have h1 : (topIdx a b j).choose j * (topIdx a b j + 1) / (j + 1) =
        (topIdx a b j + 1).choose (j + 1) := by
      rw [mul_comm, Nat.add_one_mul_choose_eq, Nat.mul_div_cancel _ (by omega)]
    rw [psi, h1, raise_eq _ _ _ (Nat.succ_le_succ (le_topIdx a b j)),
      Nat.add_sub_cancel' (topIdx_succ a b j), ih, sum_range_succ', add_assoc]
    congr 1
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show j + 1 + i = j + (i + 1) by omega]

lemma wVal_spec {a b : ℕ} (ha : 0 < a) (j A : ℕ) :
    b * A.choose j ≤ a * A.choose (j + 1) +
      wVal a b j (topIdx a b j) ((topIdx a b j).choose j) := by
  have h := choose_linear_le (b := b) ha j A
  set T := topIdx a b j with hT
  have hTv : T = j + j * b / a := rfl
  have hTj : j ≤ T := le_topIdx a b j
  have h1 : a * (T - j) ≤ b * (j + 1) := by
    have : T - j = j * b / a := by omega
    rw [this]
    calc a * (j * b / a) ≤ j * b := Nat.mul_div_le _ _
      _ ≤ _ := by nlinarith
  have h2 := Nat.choose_succ_right_eq T j
  have h3 : T.choose j * (b * (j + 1) - a * (T - j)) =
      (b * T.choose j - a * T.choose (j + 1)) * (j + 1) := by
    rw [Nat.mul_sub, Nat.sub_mul]
    congr 1
    · ring
    · rw [mul_assoc, h2]; ring
  rw [wVal, h3, Nat.mul_div_cancel _ (by omega)]
  omega

/-- The linear bound with computable constant. -/
theorem minShadow_psi {a b : ℕ} (ha : 0 < a) (p n : ℕ) :
    b * minShadow (p + 1) n ≤ a * n + psi a b (p + 1) 0 0 1 0 := by
  have h := minShadow_linear (fun j A => wVal_spec (b := b) ha j A) (show 1 ≤ p + 1 by omega) n
  have h2 := psi_eq a b (p + 1) 0 0
  simp only [topIdx, Nat.zero_mul, Nat.zero_div, Nat.choose_zero_right, add_zero, zero_add] at h2
  rw [h2]
  simpa [topIdx] using h

end BellSkandera
