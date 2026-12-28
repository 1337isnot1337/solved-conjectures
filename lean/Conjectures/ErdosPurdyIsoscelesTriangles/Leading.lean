import Conjectures.ErdosPurdyIsoscelesTriangles.Arith
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Leading terms of the losses and the shape of formal minimizers
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

lemma power_mean {p : ℕ} (c : Fin p → ℕ) :
    (∑ i, (c i : ℝ)) ^ 3 / (p : ℝ) ^ 2 ≤ ∑ i, (c i : ℝ) ^ 3 := by
  have h := pow_sum_div_card_le_sum_pow (s := (univ : Finset (Fin p))) (f := fun i => (c i : ℝ))
    (fun _ _ => Nat.cast_nonneg _) 2
  simpa using h

lemma sum_sq_le {p : ℕ} (c : Fin p → ℕ) : ∑ i, (c i : ℝ) ^ 2 ≤ (∑ i, (c i : ℝ)) ^ 2 := by
  rw [sq (∑ i, (c i : ℝ)), sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun k => (c k : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i))
    (Nat.cast_nonneg _)

/-! ### Even dimension -/

lemma even_lower (b : Prop) {p : ℕ} (c : Fin p → ℕ) :
    (∑ i, (c i : ℝ)) ^ 3 / (p : ℝ) ^ 2 - 6 * (∑ i, (c i : ℝ)) ^ 2 ≤
      6 * ((∑ i, BB b (c i) : ℤ) : ℝ) := by
  have h1 := power_mean c
  have h2 := sum_sq_le c
  have h3 : ∑ i, (c i : ℝ) ^ 3 - 6 * ∑ i, (c i : ℝ) ^ 2 ≤ 6 * ((∑ i, BB b (c i) : ℤ) : ℝ) := by
    push_cast
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    have h4 := (six_BB b (c i)).1
    have h5 : ((c i : ℤ) : ℝ) ^ 3 - 6 * ((c i : ℤ) : ℝ) ^ 2 + 5 * ((c i : ℤ) : ℝ) ≤
      6 * (BB b (c i) : ℝ) := by exact_mod_cast h4
    have h6 : (0 : ℝ) ≤ c i := Nat.cast_nonneg _
    simp only [Int.cast_natCast] at h5
    linarith
  linarith

/-- A nearly balanced tuple in even dimension. -/
lemma even_upper (b : Prop) {p : ℕ} (hp : 0 < p) (N : ℕ) : ∃ c : Fin p → ℕ, ∑ i, c i = N ∧
    6 * ((∑ i, BB b (c i) : ℤ) : ℝ) ≤ p * ((N : ℝ) / p + 1) ^ 3 + 9 * (N : ℝ) + 6 * p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  -- the first `N % p` circles get one more point
  have hsum : ∑ i : Fin p, (N / p + if (i : ℕ) < N % p then 1 else 0) = N := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← card_filter]
    have : #{i : Fin p | (i : ℕ) < N % p} = N % p := by
      rw [Fin.card_filter_val_lt]; exact min_eq_right (Nat.mod_lt _ hp).le
    rw [this, Nat.div_add_mod]
  refine ⟨fun i => N / p + if (i : ℕ) < N % p then 1 else 0, hsum, ?_⟩
  set c : Fin p → ℕ := fun i => N / p + if (i : ℕ) < N % p then 1 else 0 with hc
  have hsumR : ∑ i, (c i : ℝ) = N := by exact_mod_cast hsum
  have hci : ∀ i, (c i : ℝ) ≤ (N : ℝ) / p + 1 := by
    intro i
    have h1 : c i ≤ N / p + 1 := by simp only [hc]; split_ifs <;> omega
    have h2 : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := Nat.cast_div_le
    have h3 : (c i : ℝ) ≤ ((N / p : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    linarith
  calc 6 * ((∑ i, BB b (c i) : ℤ) : ℝ) ≤ ∑ i, (((N : ℝ) / p + 1) ^ 3 + 9 * (c i : ℝ) + 6) := by
        push_cast
        rw [mul_sum]
        refine sum_le_sum fun i _ => ?_
        have h4 := (six_BB b (c i)).2
        have h5 : 6 * (BB b (c i) : ℝ) ≤ ((c i : ℤ) : ℝ) ^ 3 - 6 * ((c i : ℤ) : ℝ) ^ 2 +
          9 * ((c i : ℤ) : ℝ) + 6 := by exact_mod_cast h4
        simp only [Int.cast_natCast] at h5
        have h6 : (c i : ℝ) ^ 3 ≤ ((N : ℝ) / p + 1) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hci i) 3
        nlinarith [sq_nonneg (c i : ℝ)]
    _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hsumR]; simp; ring

/-! ### Odd dimension -/

/-- The leading cubic form of the loss. -/
lemma cubic_form {p : ℕ} (hp : 0 < p) (s m : ℝ) :
    s ^ 3 / (p : ℝ) ^ 2 + m ^ 3 + 3 * s * m ^ 2 = (1 - alpha p ^ 2) * (s + m) ^ 3 +
      (alpha p * (s + m) - s) ^ 2 * ((s + m) + 2 * s / alpha p) := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have h : (2 * (p : ℝ) ^ 2 + 1) ≠ 0 := by positivity
  unfold alpha; field_simp; ring

lemma od_real (m : ℕ) : (0 : ℝ) ≤ od m ∧ (od m : ℝ) ≤ 1 := by
  unfold od; split_ifs <;> simp

lemma odd_lower {p : ℕ} (hp : 0 < p) (c : Fin p → ℕ) (m : ℕ) {n : ℝ}
    (hn : ∑ i, (c i : ℝ) + m = n) :
    (1 - alpha p ^ 2) * n ^ 3 + (alpha p * n - ∑ i, (c i : ℝ)) ^ 2 * n - 6 * n ^ 2 ≤
      6 * (oddLoss c m : ℝ) := by
  have h1 := power_mean c
  have h2 := sum_sq_le c
  have h0 := six_oddLoss c m
  have h0' : 6 * (oddLoss c m : ℝ) = ∑ i, 6 * (B (c i) : ℝ) + m * ((m - 1) * (m - 2)) +
      3 * (∑ i, (c i : ℝ)) * (m ^ 2 - 4 * m + od m) := by exact_mod_cast h0
  have h3 : ∑ i, (c i : ℝ) ^ 3 - 6 * ∑ i, (c i : ℝ) ^ 2 ≤ ∑ i, 6 * (B (c i) : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    have h4 := (six_B_bounds (c i)).1
    have h5 : ((c i : ℤ) : ℝ) ^ 3 - 6 * ((c i : ℤ) : ℝ) ^ 2 + 5 * ((c i : ℤ) : ℝ) ≤
      6 * (B (c i) : ℝ) := by exact_mod_cast h4
    have h6 : (0 : ℝ) ≤ c i := Nat.cast_nonneg _
    simp only [Int.cast_natCast] at h5
    linarith
  set s := ∑ i, (c i : ℝ) with hs
  have hs0 : 0 ≤ s := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h7 := cubic_form hp s m
  rw [hn] at h7
  have hal := alpha_bounds hp
  have h8 : 0 ≤ (alpha p * n - s) ^ 2 * (2 * s / alpha p) :=
    mul_nonneg (sq_nonneg _) (div_nonneg (by linarith) (by linarith))
  have h9 := (od_real m).1
  have h10 : 0 ≤ s * od m := mul_nonneg hs0 h9
  have h11 : 0 ≤ s * m := mul_nonneg hs0 hm0
  have h12 : n ^ 2 = s ^ 2 + 2 * (s * m) + (m : ℝ) ^ 2 := by rw [← hn]; ring
  rw [h0', h12]
  have h13 : (m : ℝ) * ((m - 1) * (m - 2)) = m ^ 3 - 3 * m ^ 2 + 2 * m := by ring
  have h14 : 3 * s * ((m : ℝ) ^ 2 - 4 * m + od m) = 3 * s * m ^ 2 - 12 * (s * m) + 3 * (s * od m) := by
    ring
  have h15 : (alpha p * n - s) ^ 2 * (n + 2 * s / alpha p) =
    (alpha p * n - s) ^ 2 * n + (alpha p * n - s) ^ 2 * (2 * s / alpha p) := by ring
  rw [h15] at h7
  rw [h13, h14]
  nlinarith [sq_nonneg (m : ℝ)]

/-- A nearly balanced tuple in odd dimension. -/
lemma odd_upper {p : ℕ} (hp : 0 < p) (n : ℕ) : ∃ (c : Fin p → ℕ) (m : ℕ), ∑ i, c i + m = n ∧
    (1 - alpha p) * n ≤ m ∧
    6 * (oddLoss c m : ℝ) ≤ (1 - alpha p ^ 2) * (n : ℝ) ^ 3 + (3 * (p : ℝ) ^ 2 + 14) * n := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hal := alpha_bounds hp
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  set q := ⌊alpha p * n / p⌋₊ with hq
  have hq0 : (0 : ℝ) ≤ alpha p * n / p := by
    have : 0 ≤ alpha p := by linarith
    positivity
  have hq1 : (q : ℝ) ≤ alpha p * n / p := Nat.floor_le hq0
  have hq2 : alpha p * n / p < q + 1 := Nat.lt_floor_add_one _
  have hq1' : (p : ℝ) * q ≤ alpha p * n := by
    rw [le_div_iff₀ (by linarith)] at hq1; linarith
  have hq2' : alpha p * n - p ≤ p * q := by
    rw [div_lt_iff₀ (by linarith)] at hq2; linarith
  have hle : p * q ≤ n := by
    have : ((p * q : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
    exact_mod_cast this
  have hmR : ((n - p * q : ℕ) : ℝ) = n - p * q := by push_cast [Nat.cast_sub hle]; ring
  refine ⟨fun _ => q, n - p * q, by simp; omega, by rw [hmR]; linarith, ?_⟩
  set m := n - p * q with hm
  have h0 := six_oddLoss (fun _ : Fin p => q) m
  have h0' : 6 * (oddLoss (fun _ : Fin p => q) m : ℝ) = ∑ _i : Fin p, 6 * (B q : ℝ) +
      m * ((m - 1) * (m - 2)) + 3 * (∑ _i : Fin p, (q : ℝ)) * (m ^ 2 - 4 * m + od m) := by
    exact_mod_cast h0
  have hBq : 6 * (B q : ℝ) ≤ (q : ℝ) ^ 3 + 9 * q := by
    have h4 := (six_B_bounds q).2
    have h5 : 6 * (B q : ℝ) ≤ ((q : ℤ) : ℝ) ^ 3 - 6 * ((q : ℤ) : ℝ) ^ 2 + 9 * ((q : ℤ) : ℝ) := by
      exact_mod_cast h4
    simp only [Int.cast_natCast] at h5
    nlinarith [sq_nonneg (q : ℝ)]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h0'
  set s : ℝ := p * q with hs
  have hs0 : 0 ≤ s := by positivity
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hsm : s + m = n := by rw [hmR]; ring
  have h7 := cubic_form hp s m
  rw [hsm] at h7
  have e1 : s ^ 3 / (p : ℝ) ^ 2 = p * (q : ℝ) ^ 3 := by rw [hs]; field_simp
  rw [e1] at h7
  have h8 : (alpha p * n - s) ^ 2 * (n + 2 * s / alpha p) ≤ (p : ℝ) ^ 2 * (3 * n) := by
    have h9 : 2 * s / alpha p ≤ 2 * n := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h10 : 0 ≤ 2 * s / alpha p := div_nonneg (by linarith) (by linarith)
    have h11 : (alpha p * n - s) ^ 2 ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact mul_le_mul h11 (by linarith) (by linarith) (by positivity)
  have h9 := (od_real m).2
  have h10 : s * od m ≤ s * 1 := mul_le_mul_of_nonneg_left h9 hs0
  have h11 : 0 ≤ s * m := mul_nonneg hs0 hm0
  have h12 : (p : ℝ) * (6 * (B q : ℝ)) ≤ p * ((q : ℝ) ^ 3 + 9 * q) :=
    mul_le_mul_of_nonneg_left hBq (by linarith)
  have e2 : (p : ℝ) * ((q : ℝ) ^ 3 + 9 * q) = p * (q : ℝ) ^ 3 + 9 * s := by rw [hs]; ring
  have h13 : (m : ℝ) * ((m - 1) * (m - 2)) = m ^ 3 - 3 * m ^ 2 + 2 * m := by ring
  have h14 : 3 * s * ((m : ℝ) ^ 2 - 4 * m + od m) = 3 * s * m ^ 2 - 12 * (s * m) + 3 * (s * od m) := by
    ring
  rw [h0', h13, h14]
  nlinarith [sq_nonneg (m : ℝ)]

/-- A formal minimizer has nearly the balanced number of circle points. -/
lemma odd_min_balance {p : ℕ} (hp : 0 < p) {n : ℕ} (hn : 3 * p ^ 2 + 14 ≤ n) {c : Fin p → ℕ}
    {m : ℕ} (hsum : ∑ i, c i + m = n)
    (hmin : ∀ (c' : Fin p → ℕ) (m' : ℕ), ∑ i, c' i + m' = n → oddLoss c m ≤ oddLoss c' m') :
    (alpha p * n - ∑ i, (c i : ℝ)) ^ 2 ≤ 7 * n := by
  obtain ⟨c', m', h1, _, h2⟩ := odd_upper hp n
  have h3 : (oddLoss c m : ℝ) ≤ oddLoss c' m' := by exact_mod_cast hmin c' m' h1
  have h4 := odd_lower hp c m (n := n) (by exact_mod_cast hsum)
  have h5 : 3 * (p : ℝ) ^ 2 + 14 ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by nlinarith [sq_nonneg (p : ℝ)]
  have h6 : (alpha p * n - ∑ i, (c i : ℝ)) ^ 2 * n ≤ 7 * n * n := by nlinarith
  exact le_of_mul_le_mul_right h6 hn0

/-- Formal minimizers are large on the circles and on the line. -/
lemma odd_min_large {p : ℕ} (hp : 0 < p) (K : ℕ) : ∃ N, ∀ n ≥ N, ∀ (c : Fin p → ℕ) (m : ℕ),
    ∑ i, c i + m = n →
    (∀ (c' : Fin p → ℕ) (m' : ℕ), ∑ i, c' i + m' = n → oddLoss c m ≤ oddLoss c' m') →
    K ≤ ∑ i, c i ∧ K ≤ m := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hal := alpha_bounds hp
  set β : ℝ := 1 / (4 * (p : ℝ) ^ 2 + 2) with hβ
  have hβ0 : 0 < β := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (7 / β ^ 2)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (K / β)
  refine ⟨max (3 * p ^ 2 + 14) (max N₁ N₂), fun n hn c m hsum hmin => ?_⟩
  have hn1 : 3 * p ^ 2 + 14 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : (N₁ : ℝ) ≤ n := by
    exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn3 : (N₂ : ℝ) ≤ n := by
    exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have h1 := odd_min_balance hp hn1 hsum hmin
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2 : 7 * (n : ℝ) ≤ (β * n) ^ 2 := by
    have : 7 < β ^ 2 * n := by
      have := hN₁.trans_le hn2; rw [div_lt_iff₀ (by positivity)] at this; linarith
    nlinarith
  have h3 := abs_le_of_sq_le_sq' (h1.trans h2) (by positivity)
  have h4 : (K : ℝ) ≤ β * n := by
    have := hN₂.trans_le hn3; rw [div_lt_iff₀ hβ0] at this; linarith
  have hsumR : ∑ i, (c i : ℝ) + m = n := by exact_mod_cast hsum
  have h5 : β ≤ 1 / 6 := by
    rw [hβ]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  constructor
  · have : (K : ℝ) ≤ ∑ i, (c i : ℝ) := by nlinarith
    exact_mod_cast this
  · have : (K : ℝ) ≤ m := by nlinarith
    exact_mod_cast this

/-- The bounded search region in odd dimension. -/
theorem odd_min_shape {p : ℕ} (hp : 0 < p) (K : ℕ) : ∃ N, ∀ n ≥ N, ∀ (c : Fin p → ℕ) (m : ℕ),
    ∑ i, c i + m = n →
    (∀ (c' : Fin p → ℕ) (m' : ℕ), ∑ i, c' i + m' = n → oddLoss c m ≤ oddLoss c' m') →
    K ≤ m ∧ (∀ i j, c i ≤ c j + 2) ∧
      ∀ i, (c i : ℤ) ≤ 2 * p * m + 9 ∧ 2 * p * (m : ℤ) ≤ c i + 6 * p + 5 := by
  obtain ⟨N, hN⟩ := odd_min_large hp (p * (36 * p + 40) + K)
  refine ⟨N, fun n hn c m hsum hmin => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn c m hsum hmin
  obtain ⟨i₀, hi₀, hle⟩ := exists_large hp c
  have hlarge : 36 * p + 40 ≤ c i₀ := by
    by_contra hlt
    push Not at hlt
    have := Nat.mul_le_mul_left p hlt.le
    have h3 : p * c i₀ < p * (36 * p + 40) := Nat.mul_lt_mul_of_pos_left hlt hp
    omega
  have hmin' : ∀ (c' : Fin p → ℕ) (m' : ℕ), ∑ i, c' i + m' = ∑ i, c i + m →
      oddLoss c m ≤ oddLoss c' m' := fun c' m' h => hmin c' m' (h.trans hsum)
  have hspread : ∀ j, c i₀ ≤ c j + 2 := by
    intro j
    refine spread_of_min True (fun c' hc' => ?_) (by omega)
    have h3 := hmin' c' m (by rw [hc'])
    have h4 : (∑ i, (c' i : ℤ)) = ∑ i, (c i : ℤ) := by exact_mod_cast hc'
    unfold oddLoss at h3
    rw [h4] at h3
    simp only [BB, ite_true]
    linarith
  have hs1 : (∑ k, (c k : ℤ)) ≤ p * c i₀ := by exact_mod_cast hle
  have hs2 : (p : ℤ) * (c i₀ - 2) ≤ ∑ k, (c k : ℤ) := by
    have := card_nsmul_le_sum univ (fun k => (c k : ℤ)) ((c i₀ : ℤ) - 2) fun k _ => by
      have := hspread k; omega
    simpa using this
  have hmpos : 1 ≤ m := by
    have : 0 < p * (36 * p + 40) := by positivity
    omega
  have hA := line_to_circle hmpos hmin' i₀
  have hBx := circle_to_line hmin' (i := i₀) (by omega)
  set a : ℤ := (c i₀ : ℤ) with ha
  set s : ℤ := ∑ k, (c k : ℤ) with hs
  have ha0 : 36 * (p : ℤ) + 40 ≤ a := by rw [ha]; exact_mod_cast hlarge
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hp
  have hm0 : (1 : ℤ) ≤ m := by exact_mod_cast hmpos
  have hup : a ≤ 2 * p * m + 7 := by
    by_contra hlt
    push Not at hlt
    have h3 : s * m ≤ p * a * m := mul_le_mul_of_nonneg_right hs1 (by linarith)
    have h4 : (m : ℤ) ≤ a := by nlinarith
    have h5 : a * (2 * p * m + 8) ≤ a * a := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have hdown : 2 * p * (m : ℤ) ≤ a + 6 * p + 3 := by
    by_contra hlt
    push Not at hlt
    have h3 : (p : ℤ) * (a - 2) * m ≤ s * m := mul_le_mul_of_nonneg_right hs2 (by linarith)
    have h5 : (a - 2) * (a + 6 * p + 4) ≤ (a - 2) * (2 * p * m) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have hall : ∀ k, (c k : ℤ) ≤ a ∧ a ≤ c k + 2 := fun k =>
    ⟨by rw [ha]; exact_mod_cast hi₀ k, by rw [ha]; exact_mod_cast hspread k⟩
  refine ⟨by omega, fun i j => ?_, fun i => ⟨?_, ?_⟩⟩
  · have := (hall i).1; have := (hall j).2; omega
  · have := (hall i).1; linarith
  · have := (hall i).2; linarith

/-- The bounded search region in even dimension. -/
theorem even_min_shape (b : Prop) {p : ℕ} (hp : 0 < p) (K : ℕ) : ∃ N, ∀ n ≥ N, ∀ c : Fin p → ℕ,
    ∑ i, c i = n →
    (∀ c' : Fin p → ℕ, ∑ i, c' i = n → ∑ i, BB b (c i) ≤ ∑ i, BB b (c' i)) →
    (∀ i, K ≤ c i) ∧ ∀ i j, c i ≤ c j + 2 := by
  refine ⟨p * (K + 21), fun n hn c hsum hmin => ?_⟩
  obtain ⟨i₀, hi₀, hle⟩ := exists_large hp c
  have hlarge : K + 21 ≤ c i₀ := by
    refine Nat.le_of_mul_le_mul_left ?_ hp
    omega
  have hspread : ∀ j, c i₀ ≤ c j + 2 := fun j =>
    spread_of_min b (fun c' hc' => hmin c' (hc'.trans hsum)) (by omega)
  exact ⟨fun i => by have := hspread i; omega, fun i j => by
    have := hi₀ i; have := hspread j; omega⟩

end ErdosPurdyIsoscelesTriangles
