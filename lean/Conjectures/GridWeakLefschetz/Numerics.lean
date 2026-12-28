import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The numerical comparison

All subtractions are truncated subtractions of natural numbers. We write `a = A + 2`, `b = a + δ`
and `d = (A + 1) q + r`.
-/

namespace GridWeakLefschetz

open Finset

/-- The bound for polynomials in an `n × n` box that vanish to order `β` on an `a × b` grid. -/
def boxBound (a b β n : ℕ) : ℕ := ∑ l ∈ range n, (n - b * (β - l / a))

/-- The bound for symmetric polynomials of degree less than `N` in each variable. -/
def symBound (a b β N : ℕ) : ℕ := ∑ l ∈ range N, (N - l - b * (β - l / a))

theorem sum_range_mul_add (F : ℕ → ℕ) (a β s : ℕ) :
    ∑ l ∈ range (a * β + s), F l =
      ∑ i ∈ range β, ∑ c ∈ range a, F (a * i + c) + ∑ c ∈ range s, F (a * β + c) := by
  rw [sum_range_add]
  congr 1
  induction β with
  | zero => simp
  | succ β ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]

theorem mul_add_div_of_lt {a c : ℕ} (i : ℕ) (h : c < a) : (a * i + c) / a = i := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, add_zero]

/-- `symBound` for `N = a β + s`. -/
theorem symBound_eq (a δ β s : ℕ) (ha : 0 < a) :
    symBound a (a + δ) β (a * β + s) =
      ∑ i ∈ range β, ∑ c ∈ range a, (s - c - δ * (i + 1)) + ∑ c ∈ range s, (s - c) := by
  rw [symBound, sum_range_mul_add, ← sum_range_reflect _ β]
  congr 1
  · refine sum_congr rfl fun i hi => sum_congr rfl fun c hc => ?_
    rw [mem_range] at hi hc
    rw [mul_add_div_of_lt _ hc, show β - (β - 1 - i) = i + 1 by omega]
    have : a * β = a * (β - 1 - i) + a * (i + 1) := by rw [← mul_add]; congr 1; omega
    rw [this, add_mul]
    omega
  · refine sum_congr rfl fun c _ => ?_
    have : β - (a * β + c) / a = 0 := by
      rw [Nat.mul_add_div ha]
      exact Nat.sub_eq_zero_of_le (Nat.le_add_right _ _)
    rw [this]
    omega

/-- `boxBound` for `n = a β + s`. -/
theorem boxBound_eq (a δ β s : ℕ) (ha : 0 < a) :
    boxBound a (a + δ) β (a * β + s) =
      a * ∑ i ∈ range β, (s + a * (β - 1 - i) - δ * (i + 1)) + s * (a * β + s) := by
  rw [boxBound, sum_range_mul_add, ← sum_range_reflect _ β, mul_sum]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    refine (sum_congr rfl fun c hc => ?_ :
      _ = ∑ c ∈ range a, (s + a * (β - 1 - i) - δ * (i + 1))).trans
      (by rw [sum_const, card_range, smul_eq_mul])
    rw [mem_range] at hc
    rw [mul_add_div_of_lt _ hc, show β - (β - 1 - i) = i + 1 by omega]
    have : a * β = a * (β - 1 - i) + a * (i + 1) := by rw [← mul_add]; congr 1; omega
    rw [this, add_mul]
    omega
  · refine (sum_congr rfl fun c _ => ?_ : _ = ∑ c ∈ range s, (a * β + s)).trans
      (by rw [sum_const, card_range, smul_eq_mul])
    rw [Nat.mul_add_div ha, Nat.sub_eq_zero_of_le (Nat.le_add_right β (c / a))]
    omega

/-! ### The matching -/

/-- The multiset sum for the cokernels. -/
def cokerSum (A r e x : ℕ) : ℕ :=
  ∑ m ∈ range (e + 1), ∑ c ∈ range (A + 2), ((A + 1) * m + r - c - x)

/-- The multiset sum for the upper bound. -/
def boxSum (A r e x : ℕ) : ℕ :=
  (A + 2) * ∑ m ∈ range (e + 1), (A * m + r + (A + 2) * (e - m) - x)

theorem sub_eq_sub_succ (z x : ℕ) : z - x = (z - (x + 1)) + if x < z then 1 else 0 := by
  split <;> omega

theorem cokerSum_succ (A r e x : ℕ) :
    cokerSum A r e x = cokerSum A r e (x + 1) +
      #{p ∈ range (e + 1) ×ˢ range (A + 2) | x + p.2 < (A + 1) * p.1 + r} := by
  rw [cokerSum, cokerSum, card_filter, sum_product, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [sub_eq_sub_succ]
  congr 1
  refine if_congr ?_ rfl rfl
  dsimp only
  omega

theorem boxSum_succ (A r e x : ℕ) :
    boxSum A r e x = boxSum A r e (x + 1) +
      (A + 2) * #{m ∈ range (e + 1) | x < A * m + r + (A + 2) * (e - m)} := by
  rw [boxSum, boxSum, card_filter, ← mul_add, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun m _ => sub_eq_sub_succ _ _

/-- The number of pairs with `(A + 1) m + c ≤ h` and `c < A + 2` is at most `2 h + 1`. -/
theorem card_pairs_le (A e h : ℕ) :
    #{p ∈ range (e + 1) ×ˢ range (A + 2) | (A + 1) * (e - p.1) + p.2 ≤ h} ≤ 2 * h + 1 := by
  rw [← card_range (2 * h + 1)]
  refine card_le_card_of_injOn
    (fun p => if p.2 < A + 1 then (A + 1) * (e - p.1) + p.2 else h + 1 + (e - p.1)) ?_ ?_
  · rintro ⟨m, c⟩ hp
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hp
    simp only [coe_range, Set.mem_Iio]
    split
    · omega
    · have : e - m ≤ (A + 1) * (e - m) := Nat.le_mul_of_pos_left _ (by omega)
      omega
  · rintro ⟨m, c⟩ hp ⟨m', c'⟩ hp' heq
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hp hp'
    dsimp only at heq
    have key : e - m = e - m' ∧ c = c' := by
      split_ifs at heq with h1 h2 h2
      · have e1 := mul_add_div_of_lt (e - m) h1
        have e2 := mul_add_div_of_lt (e - m') h2
        rw [heq, e2] at e1
        rw [e1] at heq
        exact ⟨e1.symm, by omega⟩
      · omega
      · omega
      · omega
    exact Prod.ext (by dsimp only; omega) key.2

/-- For every threshold the cokernel multiset has at most as many elements above it as the multiset
of the upper bound. This is the counting form of Lemma 4. -/
theorem card_threshold_le (A r e x : ℕ) :
    #{p ∈ range (e + 1) ×ˢ range (A + 2) | x + p.2 < (A + 1) * p.1 + r} ≤
      (A + 2) * #{m ∈ range (e + 1) | x < A * m + r + (A + 2) * (e - m)} := by
  have hval : ∀ m ≤ e, A * m + r + (A + 2) * (e - m) = A * e + r + 2 * (e - m) := by
    intro m hm
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_sub_cancel_left]
    ring
  have hval' : ∀ m ≤ e, (A + 1) * e = (A + 1) * m + (A + 1) * (e - m) := by
    intro m hm
    rw [← mul_add]
    congr 1
    omega
  have hAe : (A + 1) * e = A * e + e := by ring
  by_cases h1 : x < A * e + r
  · have : (range (e + 1)).filter (fun m => x < A * m + r + (A + 2) * (e - m)) = range (e + 1) := by
      refine filter_true_of_mem fun m hm => ?_
      rw [hval m (by rw [mem_range] at hm; omega)]
      omega
    rw [this, card_range]
    refine (card_filter_le _ _).trans (le_of_eq ?_)
    rw [card_product, card_range, card_range, mul_comm]
  · by_cases h2 : (A + 1) * e + r ≤ x
    · rw [filter_false_of_mem, card_empty]
      · exact Nat.zero_le _
      · rintro ⟨m, c⟩ hp
        rw [mem_product, mem_range] at hp
        have := hval' m (by omega)
        dsimp only
        omega
    · obtain ⟨h, hh⟩ : ∃ h, x + 1 + h = (A + 1) * e + r := ⟨(A + 1) * e + r - (x + 1), by omega⟩
      have h3 := card_pairs_le A e h
      have h4 : (range (e + 1) ×ˢ range (A + 2)).filter
          (fun p => x + p.2 < (A + 1) * p.1 + r) = (range (e + 1) ×ˢ range (A + 2)).filter
          (fun p => (A + 1) * (e - p.1) + p.2 ≤ h) := by
        refine filter_congr ?_
        rintro ⟨m, c⟩ hp
        rw [mem_product, mem_range] at hp
        have := hval' m (by omega)
        dsimp only
        omega
      have h5 : range ((e + h) / 2 + 1) ⊆
          (range (e + 1)).filter (fun m => x < A * m + r + (A + 2) * (e - m)) := by
        intro m hm
        rw [mem_range] at hm
        rw [mem_filter, mem_range, hval m (by omega)]
        omega
      have h6 := Finset.card_le_card h5
      rw [card_range] at h6
      rw [h4]
      have h7 := Nat.mul_le_mul_left (A + 2) h6
      have h8 : 2 * ((e + h) / 2 + 1) ≤ (A + 2) * ((e + h) / 2 + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega

/-- At the threshold zero exactly `a - r` elements are not matched. -/
theorem card_zero (A r e : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ A + 2) :
    #{p ∈ range (e + 1) ×ˢ range (A + 2) | 0 + p.2 < (A + 1) * p.1 + r} + (A + 2 - r) =
      (A + 2) * #{m ∈ range (e + 1) | 0 < A * m + r + (A + 2) * (e - m)} := by
  have h3 : (range (e + 1)).filter (fun m => 0 < A * m + r + (A + 2) * (e - m)) = range (e + 1) :=
    filter_true_of_mem fun m _ => by omega
  rw [h3, card_range, card_filter, sum_product, sum_range_succ']
  have h4 : ∀ m ∈ range e, (∑ c ∈ range (A + 2),
      if 0 + (m + 1, c).2 < (A + 1) * (m + 1, c).1 + r then 1 else 0) = A + 2 := by
    intro m _
    rw [sum_congr rfl (g := fun _ => 1), sum_const, card_range, smul_eq_mul, mul_one]
    intro c hc
    rw [mem_range] at hc
    have : (A + 1) * (m + 1) = (A + 1) * m + (A + 1) := by ring
    exact ite_eq_left (by dsimp only; omega)
  have h5 : (∑ c ∈ range (A + 2), if 0 + (0, c).2 < (A + 1) * (0, c).1 + r then 1 else 0) = r := by
    rw [← card_filter]
    have : (range (A + 2)).filter (fun c => 0 + (0, c).2 < (A + 1) * (0, c).1 + r) = range r := by
      ext c
      rw [mem_filter, mem_range, mem_range]
      dsimp only
      omega
    rw [this, card_range]
  rw [sum_congr rfl h4, h5, sum_const, card_range, smul_eq_mul]
  have : (A + 2) * (e + 1) = e * (A + 2) + (A + 2) := by ring
  omega

theorem boxSum_add_le (A r e x : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ A + 2) :
    boxSum A r e x + cokerSum A r e 0 + (if x = 0 then 0 else A + 2 - r) ≤
      cokerSum A r e x + boxSum A r e 0 := by
  induction x with
  | zero => simp [add_comm]
  | succ x ih =>
    rw [ite_eq_right (by omega)]
    rcases Nat.eq_zero_or_pos x with hx | hx
    · subst hx
      have h3 := cokerSum_succ A r e 0
      have h4 := boxSum_succ A r e 0
      have h5 := card_zero A r e h1 h2
      omega
    · rw [ite_eq_right (by omega)] at ih
      have h3 := cokerSum_succ A r e x
      have h4 := boxSum_succ A r e x
      have h5 := card_threshold_le A r e x
      omega

/-! ### The square case -/

theorem sum_range_sub_eq_choose (s : ℕ) : ∑ c ∈ range s, (s - c) = (s + 1).choose 2 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [sum_range_succ', Nat.choose_succ_succ' (s + 1) 1, Nat.choose_one_right, ← ih]
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    omega

theorem two_mul_sum_range_sub {s a : ℕ} (h : a ≤ s + 1) :
    2 * ∑ c ∈ range a, (s - c) + a * (a - 1) = 2 * (a * s) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 := ih (by omega)
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ s by omega)
    rw [sum_range_succ, Nat.add_sub_cancel_left]
    rcases a with _ | a
    · simp
    · simp only [Nat.add_sub_cancel] at h1 ⊢
      nlinarith

theorem two_mul_choose_two (n : ℕ) : 2 * (n + 1).choose 2 = (n + 1) * n := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel' (by
    have := Nat.even_mul_succ_self n
    rw [mul_comm]
    exact this.two_dvd)

/-- The value of the summand in the square case, for `s ≥ a - 1`. -/
theorem symBound_square {a β s : ℕ} (ha : 0 < a) (h : a ≤ s + 1) :
    symBound a a β (a * β + s) + a ^ 2 * (β + 1).choose 2 = (a * β + s + 1).choose 2 := by
  have h1 := symBound_eq a 0 β s ha
  simp only [add_zero, zero_mul, Nat.sub_zero, sum_const, card_range, smul_eq_mul] at h1
  have h2 := two_mul_sum_range_sub h
  have h3 := two_mul_choose_two s
  have h4 := two_mul_choose_two (a * β + s)
  have h5 := two_mul_choose_two β
  rw [h1, sum_range_sub_eq_choose]
  have h6 := congrArg (β * ·) h2
  have h7 := congrArg (a ^ 2 * ·) h5
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at *
  linarith

theorem symBound_square_zero {a β r : ℕ} (ha : 0 < a) (h : r ≤ a) :
    symBound a a β (a * β + r) + a ^ 2 * (β + 1).choose 2 =
      (a * β + r + 1).choose 2 + β * (a - r).choose 2 := by
  have h1 := symBound_eq a 0 β r ha
  simp only [add_zero, zero_mul, Nat.sub_zero, sum_const, card_range, smul_eq_mul] at h1
  have h2 : ∑ c ∈ range a, (r - c) = ∑ c ∈ range r, (r - c) := by
    refine (sum_subset (range_subset_range.2 h) fun c _ hc => ?_).symm
    rw [mem_range] at hc
    omega
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [h1, h2, sum_range_sub_eq_choose, Nat.add_sub_cancel_left]
  have h3 := two_mul_choose_two r
  have h4 := two_mul_choose_two ((r + u) * β + r)
  have h5 := two_mul_choose_two β
  have h6 := congrArg (β * ·) h3
  have h7 := congrArg ((r + u) ^ 2 * ·) h5
  rcases u with _ | u
  · simp only [Nat.choose_zero_succ, add_zero, mul_zero] at *
    linarith
  · have h8 := congrArg (β * ·) (two_mul_choose_two u)
    linarith

theorem two_mul_sum_range (β : ℕ) : 2 * ∑ i ∈ range β, i + β = β ^ 2 := by
  induction β with
  | zero => rfl
  | succ β ih => rw [sum_range_succ]; linarith

theorem boxBound_square {a β s : ℕ} (ha : 0 < a) :
    boxBound a a β (a * β + s) + a ^ 2 * (β + 1).choose 2 = (a * β + s) ^ 2 := by
  have h1 := boxBound_eq a 0 β s ha
  simp only [add_zero, zero_mul, Nat.sub_zero] at h1
  rw [sum_range_reflect (fun i => s + a * i) β, sum_add_distrib, sum_const, card_range,
    smul_eq_mul, ← mul_sum] at h1
  have h2 := congrArg (a ^ 2 * ·) (two_mul_sum_range β)
  have h5 := congrArg (a ^ 2 * ·) (two_mul_choose_two β)
  rw [h1]
  linarith

theorem sum_choose_two (d q : ℕ) :
    (d + 2).choose 3 + ∑ m ∈ range q, (d + (q - m) + 1).choose 2 = (d + q + 2).choose 3 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    rw [← add_assoc, ih, show d + (q + 1) + 2 = (d + q + 2) + 1 by ring,
      Nat.choose_succ_succ' (d + q + 2) 2, show d + (q + 1) + 1 = d + q + 2 by ring, add_comm]

theorem sum_sq (k q : ℕ) :
    (k + 2).choose 3 + ∑ m ∈ range q, (k + 2 * (q - m)) ^ 2 = (k + 2 * q + 2).choose 3 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    rw [← add_assoc, ih, show k + 2 * (q + 1) + 2 = (k + 2 * q + 2) + 1 + 1 by ring,
      Nat.choose_succ_succ' (k + 2 * q + 2 + 1) 2, Nat.choose_succ_succ' (k + 2 * q + 2) 2]
    have h1 := two_mul_choose_two (k + 2 * q + 2)
    have h2 := two_mul_choose_two (k + 2 * q + 1)
    nlinarith

/-! ### The comparison -/

/-- The upper bound `U` for `d = (A + 1) q + r`, in terms of `d` and `q`. -/
def upperValue (a b d q : ℕ) : ℕ :=
  (d - q + 2).choose 3 + ∑ m ∈ range q, boxBound a b (q - m) (d + q - 2 * m)

/-- The value `V` forced by the weak Lefschetz property. -/
def forcedValue (a b d q : ℕ) : ℕ :=
  (d + 2).choose 3 + ∑ m ∈ range q, symBound a b (q - m) (d + q - m)

/-- Lemma 3: the difference in the square case. -/
theorem forcedValue_square (A q r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ A + 1) :
    forcedValue (A + 2) (A + 2) ((A + 1) * q + r) q =
      upperValue (A + 2) (A + 2) ((A + 1) * q + r) q + q * (A + 2 - r).choose 2 := by
  set d := (A + 1) * q + r with hd
  have hdq : d - q = A * q + r := by rw [hd, add_mul, one_mul]; omega
  have hd' : d + q = (A + 2) * q + r := by rw [hd]; ring
  have e1 : ∀ m ∈ range q, symBound (A + 2) (A + 2) (q - m) (d + q - m) +
      (A + 2) ^ 2 * (q - m + 1).choose 2 =
      (d + (q - m) + 1).choose 2 + if m = 0 then q * (A + 2 - r).choose 2 else 0 := by
    intro m hm
    rw [mem_range] at hm
    obtain ⟨β, rfl⟩ := Nat.exists_eq_add_of_lt hm
    rw [show m + β + 1 - m = β + 1 by omega]
    split_ifs with h0
    · subst h0
      have := symBound_square_zero (a := A + 2) (β := 0 + β + 1) (r := r) (by omega) (by omega)
      rw [← hd'] at this
      rw [Nat.sub_zero]
      rw [show β + 1 = 0 + β + 1 by omega]
      exact this
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have := symBound_square (a := A + 2) (β := β + 1) (s := (A + 1) * (m + 1) + r) (by omega) (by
        rw [mul_add]; omega)
      have e : d + (m.succ + β + 1) - m.succ = (A + 2) * (β + 1) + ((A + 1) * (m + 1) + r) := by
        rw [hd', Nat.sub_eq_iff_eq_add (by nlinarith), Nat.succ_eq_add_one]
        ring
      have e' : d + (β + 1) = (A + 2) * (β + 1) + ((A + 1) * (m + 1) + r) := by omega
      rw [e, e', this, add_zero]
  have e2 : ∀ m ∈ range q, boxBound (A + 2) (A + 2) (q - m) (d + q - 2 * m) +
      (A + 2) ^ 2 * (q - m + 1).choose 2 = (A * q + r + 2 * (q - m)) ^ 2 := by
    intro m hm
    rw [mem_range] at hm
    obtain ⟨β, rfl⟩ := Nat.exists_eq_add_of_lt hm
    rw [show m + β + 1 - m = β + 1 by omega]
    have e : d + (m + β + 1) - 2 * m = (A + 2) * (β + 1) + (A * m + r) := by
      rw [hd', Nat.sub_eq_iff_eq_add (by nlinarith)]
      ring
    rw [e, boxBound_square (by omega)]
    ring
  have s1 := sum_congr rfl e1
  have s2 := sum_congr rfl e2
  rw [sum_add_distrib, sum_add_distrib] at s1
  rw [sum_add_distrib] at s2
  have s3 : (∑ m ∈ range q, if m = 0 then q * (A + 2 - r).choose 2 else 0) =
      q * (A + 2 - r).choose 2 := by
    rw [sum_ite_eq' (range q) 0]
    split_ifs with h
    · rfl
    · rw [mem_range, not_lt, Nat.le_zero] at h
      rw [h, zero_mul]
  have s4 := sum_choose_two d q
  have s5 := sum_sq (A * q + r) q
  have s6 : A * q + r + 2 * q = d + q := by rw [hd']; ring
  rw [s6] at s5
  rw [forcedValue, upperValue, hdq]
  omega

theorem sum_triangle (F : ℕ → ℕ → ℕ) (q : ℕ) :
    ∑ m ∈ range q, ∑ i ∈ range (q - m), F m i = ∑ i ∈ range q, ∑ m ∈ range (q - i), F m i :=
  sum_comm' fun m i => by simp only [mem_range]; omega

theorem forcedValue_eq (A q r δ : ℕ) :
    forcedValue (A + 2) (A + 2 + δ) ((A + 1) * q + r) q =
      (((A + 1) * q + r + 2).choose 3 +
        ∑ m ∈ range q, ∑ c ∈ range ((A + 1) * m + r), ((A + 1) * m + r - c)) +
        ∑ i ∈ range q, cokerSum A r (q - 1 - i) (δ * (i + 1)) := by
  rw [forcedValue, add_assoc (Nat.choose _ _)]
  congr 1
  have : ∀ m ∈ range q, symBound (A + 2) (A + 2 + δ) (q - m) ((A + 1) * q + r + q - m) =
      ∑ c ∈ range ((A + 1) * m + r), ((A + 1) * m + r - c) +
        ∑ i ∈ range (q - m), ∑ c ∈ range (A + 2), ((A + 1) * m + r - c - δ * (i + 1)) := by
    intro m hm
    rw [mem_range] at hm
    have e : (A + 1) * q + r + q - m = (A + 2) * (q - m) + ((A + 1) * m + r) := by
      obtain ⟨β, rfl⟩ := Nat.exists_eq_add_of_lt hm
      rw [show m + β + 1 - m = β + 1 by omega, Nat.sub_eq_iff_eq_add (by nlinarith)]
      ring
    rw [e, symBound_eq _ _ _ _ (by omega), add_comm]
  rw [sum_congr rfl this, sum_add_distrib, sum_triangle]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [cokerSum, show q - 1 - i + 1 = q - i by omega]

theorem upperValue_eq (A q r δ : ℕ) :
    upperValue (A + 2) (A + 2 + δ) ((A + 1) * q + r) q =
      ((A * q + r + 2).choose 3 +
        ∑ m ∈ range q, (A * m + r) * ((A + 2) * (q - m) + (A * m + r))) +
        ∑ i ∈ range q, boxSum A r (q - 1 - i) (δ * (i + 1)) := by
  have hdq : (A + 1) * q + r - q = A * q + r := by rw [add_mul, one_mul]; omega
  rw [upperValue, hdq, add_assoc (Nat.choose _ _)]
  congr 1
  have : ∀ m ∈ range q, boxBound (A + 2) (A + 2 + δ) (q - m) ((A + 1) * q + r + q - 2 * m) =
      (A * m + r) * ((A + 2) * (q - m) + (A * m + r)) +
        ∑ i ∈ range (q - m),
          (A + 2) * (A * m + r + (A + 2) * (q - m - 1 - i) - δ * (i + 1)) := by
    intro m hm
    rw [mem_range] at hm
    have e : (A + 1) * q + r + q - 2 * m = (A + 2) * (q - m) + (A * m + r) := by
      obtain ⟨β, rfl⟩ := Nat.exists_eq_add_of_lt hm
      rw [show m + β + 1 - m = β + 1 by omega, Nat.sub_eq_iff_eq_add (by nlinarith)]
      ring
    rw [e, boxBound_eq _ _ _ _ (by omega), add_comm, mul_sum]
  rw [sum_congr rfl this, sum_add_distrib, sum_triangle]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [boxSum, show q - 1 - i + 1 = q - i by omega, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [show q - m - 1 - i = q - 1 - i - m by omega]

/-- The comparison `U + q * choose (a - r + 1) 2 ≤ V` for `b > a`. -/
theorem upperValue_add_le (A q r δ : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ A + 1) (hδ : 0 < δ) :
    upperValue (A + 2) (A + 2 + δ) ((A + 1) * q + r) q + q * (A + 2 - r + 1).choose 2 ≤
      forcedValue (A + 2) (A + 2 + δ) ((A + 1) * q + r) q := by
  have e0 := forcedValue_square A q r h1 h2
  have e1 := forcedValue_eq A q r 0
  have e2 := upperValue_eq A q r 0
  have e3 := forcedValue_eq A q r δ
  have e4 := upperValue_eq A q r δ
  simp only [add_zero, zero_mul] at e1 e2
  have key := sum_le_sum fun i (_ : i ∈ range q) =>
    boxSum_add_le A r (q - 1 - i) (δ * (i + 1)) h1 (by omega)
  have h3 : ∀ i ∈ range q, boxSum A r (q - 1 - i) (δ * (i + 1)) + cokerSum A r (q - 1 - i) 0 +
      (if δ * (i + 1) = 0 then 0 else A + 2 - r) =
      boxSum A r (q - 1 - i) (δ * (i + 1)) + cokerSum A r (q - 1 - i) 0 + (A + 2 - r) := by
    intro i _
    rw [ite_eq_right (by positivity)]
  rw [sum_congr rfl h3, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_range,
    smul_eq_mul] at key
  have h4 : q * (A + 2 - r + 1).choose 2 = q * (A + 2 - r) + q * (A + 2 - r).choose 2 := by
    rw [Nat.choose_succ_succ' (A + 2 - r) 1, Nat.choose_one_right, mul_add]
  omega

/-- If `b ≥ a`, the symmetric bound is zero in all degrees after the last one considered. -/
theorem symBound_eq_zero {a b β N : ℕ} (ha : 0 < a) (hab : a ≤ b) (h : N ≤ a * β) :
    symBound a b β N = 0 := by
  refine sum_eq_zero fun l hl => ?_
  rw [mem_range] at hl
  have h1 := Nat.div_add_mod l a
  have h2 : l / a < β := by
    rw [Nat.div_lt_iff_lt_mul ha, mul_comm]
    omega
  have h3 : a * (β - l / a) ≤ b * (β - l / a) := Nat.mul_le_mul_right _ hab
  have h4 : a * β = a * (l / a) + a * (β - l / a) := by rw [← mul_add]; congr 1; omega
  omega

end GridWeakLefschetz
