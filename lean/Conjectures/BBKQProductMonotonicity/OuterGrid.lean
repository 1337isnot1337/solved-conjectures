import Conjectures.BBKQProductMonotonicity.OuterLeft

/-!
# The outer arc for small angles

As long as `r θ ≤ π`, `ell σ θ r` decreases in `r`. For `θ` of the order `1 / n` the sum over the
factors is therefore bounded below by a step function with `m` steps.
-/

namespace BBKQProductMonotonicity

open Real Finset

/-- A sum of a decreasing function over the factors, bounded below by `m` equal steps. -/
theorem steps_le_sum {f : ℝ → ℝ} {h : ℝ} {n m : ℕ} (h4 : 2.5 ≤ h) (hm : 1 ≤ m) (hn : m * h ≤ n)
    (hf : ∀ x y, 0 < x → x ≤ y → y ≤ m * h → f y ≤ f x) (hf0 : ∀ x, 0 ≤ f x) :
    h * ∑ j ∈ range m, f ((j + 1) * h) - 2.5 * f h ≤ ∑ i ∈ range n, f (zz i) := by
  have hh : 0 < h := by linarith
  set N : ℕ → ℕ := fun j => ⌊j * h - 1.5⌋₊ with hN
  have hN1 : ∀ j : ℕ, 1 ≤ j → (N j : ℝ) ≤ j * h - 1.5 := fun j hj => by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact Nat.floor_le (by nlinarith)
  have hN2 : ∀ j : ℕ, j * h - 2.5 ≤ N j := fun j => by
    have := (Nat.lt_floor_add_one ((j : ℝ) * h - 1.5)).le
    simp only [hN]; linarith
  have hNm : N m ≤ n := by
    have h1 := hN1 m hm
    have h2 : (N m : ℝ) ≤ n := by linarith
    exact_mod_cast h2
  have hz : ∀ j i : ℕ, 1 ≤ j → i < N j → zz i ≤ j * h := fun j i hj hi => by
    have h1 : (i : ℝ) + 1 ≤ N j := by exact_mod_cast hi
    have h2 := hN1 j hj
    rw [zz]; linarith
  have key : ∀ k : ℕ, k + 1 ≤ m → h * ∑ j ∈ range (k + 1), f ((j + 1) * h) - 2.5 * f h +
      (N (k + 1) - ((k + 1) * h - 2.5)) * f ((k + 1) * h) ≤ ∑ i ∈ range (N (k + 1)), f (zz i) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h1 : ∀ i ∈ range (N 1), f h ≤ f (zz i) := fun i hi => by
        have h2 := hz 1 i le_rfl (mem_range.1 hi)
        rw [Nat.cast_one, one_mul] at h2
        have h3 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        exact hf _ _ (zz_pos i) h2 (by nlinarith)
      have h4 := sum_le_sum h1
      rw [sum_const, card_range, nsmul_eq_mul] at h4
      simp only [zero_add, range_one, sum_singleton, Nat.cast_zero, one_mul]
      linarith
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      have hk' : ((k : ℝ) + 1 + 1) ≤ m := by exact_mod_cast hk
      have hNN : N (k + 1) ≤ N (k + 1 + 1) := by
        refine Nat.floor_le_floor ?_
        push_cast; nlinarith
      have h1 : ∀ i ∈ Ico (N (k + 1)) (N (k + 1 + 1)), f ((k + 1 + 1) * h) ≤ f (zz i) := fun i hi => by
        have h2 := hz (k + 1 + 1) i (by omega) (mem_Ico.1 hi).2
        push_cast at h2
        exact hf _ _ (zz_pos i) h2 (mul_le_mul_of_nonneg_right hk' hh.le)
      have h2 := sum_le_sum h1
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hNN] at h2
      rw [← sum_range_add_sum_Ico _ hNN, sum_range_succ]
      have h3 : f ((k + 1 + 1) * h) ≤ f ((k + 1) * h) :=
        hf _ _ (by positivity) (by nlinarith) (mul_le_mul_of_nonneg_right hk' hh.le)
      have h5 := hN2 (k + 1)
      push_cast at h5 ⊢
      have h6 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h5)
      linarith
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h1 := key k le_rfl
  have h2 := hN2 (k + 1)
  push_cast at h2
  have h3 := mul_nonneg (sub_nonneg.2 h2) (hf0 ((k + 1) * h))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hNm) fun i _ _ => hf0 _)
  linarith

theorem sinh_scale {l v : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) (hv : 0 ≤ v) : sinh (l * v) ≤ l * sinh v := by
  have h1 : ConvexOn ℝ (Set.Ici 0) sinh := by
    refine convexOn_of_deriv2_nonneg (convex_Ici 0) continuous_sinh.continuousOn
      differentiable_sinh.differentiableOn ?_ ?_
    · rw [Real.deriv_sinh]; exact differentiable_cosh.differentiableOn
    · intro x hx
      rw [interior_Ici] at hx
      simpa using (sinh_nonneg_iff.2 (le_of_lt hx))
  have h2 := h1.2 (x := v) (y := 0) hv (Set.mem_Ici.2 le_rfl) hl (sub_nonneg.2 hl') (by ring)
  simpa using h2

/-- The value at one grid point. -/
theorem grid_value {P s θ n x t1 t2 m S q : ℝ} (hn : 0 < n) (hP : 0 < P) (hs : 0 < s)
    (hs' : n * s ≤ P) (ht1 : t1 ≤ n * θ) (ht2 : n * θ ≤ t2) (ht0 : 0 ≤ t1) (hx : 0 < x)
    (hxt : x * t2 ≤ π) (hm : 0 ≤ m) (hm1 : m ≤ sin (x * t1)) (hm2 : m ≤ sin (x * t2))
    (hS : sinh (x * P) ^ 2 ≤ S) (hq : q * S ≤ m ^ 2) (hq0 : 0 ≤ q) :
    1 / 2 * log (1 + q) ≤ ell s θ (x * n) ∧
      (1 ≤ q → 1 / 2 * log (1 + q) + 1 / 2 * log (P / (n * s)) ≤ ell s θ (x * n)) := by
  set l := n * s / P with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 := by rw [hl, div_le_one hP]; exact hs'
  have hsin : m ≤ sin (x * n * θ) := by
    have h1 := strictConcaveOn_sin_Icc.concaveOn.min_le_of_mem_Icc (x := x * t1) (y := x * t2)
      (z := x * (n * θ)) ⟨by positivity, (mul_le_mul_of_nonneg_left (ht1.trans ht2) hx.le).trans hxt⟩
      ⟨mul_nonneg hx.le (ht0.trans (ht1.trans ht2)), hxt⟩
      ⟨mul_le_mul_of_nonneg_left ht1 hx.le, mul_le_mul_of_nonneg_left ht2 hx.le⟩
    rw [mul_assoc]
    exact (le_min hm1 hm2).trans h1
  have hv : x * n * s = l * (x * P) := by rw [hl]; field_simp
  have hS0 : 0 < sinh (x * n * s) := sinh_pos_iff.2 (by positivity)
  have hSP : 0 < sinh (x * P) := sinh_pos_iff.2 (by positivity)
  have h2 : sinh (x * n * s) ^ 2 ≤ l ^ 2 * S := by
    rw [hv]
    refine (pow_le_pow_left₀ ?_ (sinh_scale hl0.le hl1 (by positivity)) 2).trans ?_
    · rw [← hv]; exact hS0.le
    · rw [mul_pow]; exact mul_le_mul_of_nonneg_left hS (sq_nonneg l)
  have h3 : q / l ^ 2 ≤ sin (x * n * θ) ^ 2 / sinh (x * n * s) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc q * sinh (x * n * s) ^ 2 ≤ q * (l ^ 2 * S) := mul_le_mul_of_nonneg_left h2 hq0
      _ = l ^ 2 * (q * S) := by ring
      _ ≤ l ^ 2 * m ^ 2 := mul_le_mul_of_nonneg_left hq (sq_nonneg l)
      _ ≤ l ^ 2 * sin (x * n * θ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm hsin 2) (sq_nonneg l)
      _ = _ := by ring
  have h4 : q ≤ q / l ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : l ^ 2 ≤ 1 := pow_le_one₀ hl0.le hl1
    nlinarith
  constructor
  · rw [ell]
    have := log_le_log (by linarith) (add_le_add_right (h4.trans h3) 1)
    linarith
  · intro hq1
    have h5 : (1 + q) * l⁻¹ ≤ 1 + q / l ^ 2 := by
      have h6 : 1 ≤ l⁻¹ := (one_le_inv₀ hl0).2 hl1
      have h7 : q / l ^ 2 = q * l⁻¹ ^ 2 := by field_simp
      rw [h7]
      nlinarith [mul_nonneg (sub_nonneg.2 h6) (sub_nonneg.2 (one_le_mul_of_one_le_of_one_le hq1 h6))]
    have h8 := log_le_log (by positivity) (h5.trans (add_le_add_right h3 1))
    rw [log_mul (by positivity) (by positivity)] at h8
    have h9 : l⁻¹ = P / (n * s) := by rw [hl, inv_div]
    rw [h9] at h8
    rw [ell]; linarith

/-- **The outer arc for `t1 ≤ n θ ≤ t2`.** The grid has the points `x, 2 x, …, m x`. -/
theorem outer_grid {n m : ℕ} {n0 P c e s θ d x t1 t2 A : ℝ} {mm S q : ℕ → ℝ} (h36 : 36 ≤ n0)
    (hn : n0 ≤ n) (hP : 0 < P) (hx : 2.5 ≤ x * n0) (hx0 : 0 < x) (hm : 3 ≤ m) (hxm : m * x ≤ 1)
    (ht0 : 0 ≤ t1) (hxt : m * x * t2 ≤ 3.1415)
    (hq : ∀ j ∈ range m, 0 ≤ mm j ∧ mm j ≤ sin ((j + 1) * x * t1) ∧ mm j ≤ sin ((j + 1) * x * t2) ∧
      sinh ((j + 1) * x * P) ^ 2 ≤ S j ∧ q j * S j ≤ mm j ^ 2 ∧ 0 ≤ q j)
    (hq1 : 1 ≤ q 1) (hq2 : 1 ≤ q 2)
    (hA : A ≤ log (∏ j ∈ range m, (1 + q j)))
    (hd : d ≤ x / 2 * A - c) (hd1 : 1 / 2 ≤ d * n0)
    (hd2 : 1 / 2 * log n0 + e + 2 * log (0.6 * t2 / P) + 1.25 * log (1 + q 0) ≤ d * n0)
    (hs : 0 < s) (hs' : n * s ≤ P) (hθ0 : 0 < θ) (hθ : t1 ≤ n * θ) (hθ' : n * θ ≤ t2) :
    c * n + 1 / 2 * log n + e + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  have hn36' : (36 : ℝ) ≤ n := h36.trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlam : 0 ≤ log (P / (n * s)) := log_nonneg (by rw [one_le_div (by positivity)]; exact hs')
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have ht2 : 0 < t2 := lt_of_lt_of_le (by positivity) hθ'
  have hmx : 0 < m * x := by positivity
  have hstep := steps_le_sum (f := fun r => |ell s θ r|) (h := x * n) (n := n) (m := m)
    (hx.trans (mul_le_mul_of_nonneg_left hn hx0.le)) (by omega) (by
      rw [← mul_assoc]; nlinarith) (fun a b ha hab hb => by
      have h1 : b * θ ≤ π := by
        have h2 : b * θ ≤ m * (x * n) * θ := mul_le_mul_of_nonneg_right hb hθ0.le
        have h3 : m * (x * n) * θ ≤ m * x * t2 := by
          calc _ = m * x * (n * θ) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hθ' hmx.le
        linarith [pi_gt_d4]
      rw [abs_of_nonneg (ell_nonneg _ _ _), abs_of_nonneg (ell_nonneg _ _ _)]
      exact ell_anti hs hθ0.le ha hab h1) (fun _ => abs_nonneg _)
  simp only [abs_of_nonneg (ell_nonneg _ _ _)] at hstep
  have hval : ∀ j ∈ range m, 1 / 2 * log (1 + q j) ≤ ell s θ ((j + 1) * (x * n)) ∧
      (1 ≤ q j → 1 / 2 * log (1 + q j) + 1 / 2 * log (P / (n * s)) ≤
        ell s θ ((j + 1) * (x * n))) := by
    intro j hj
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hq j hj
    have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast mem_range.1 hj
    have := grid_value (x := (j + 1) * x) hn0 hP hs hs' hθ hθ' ht0 (by positivity) (by
      have : (j + 1) * x * t2 ≤ m * x * t2 := by gcongr
      linarith [pi_gt_d4]) a1 a2 a3 a4 a5 a6
    rwa [mul_assoc] at this
  have hprod : log (∏ j ∈ range m, (1 + q j)) = ∑ j ∈ range m, log (1 + q j) :=
    log_prod fun j hj => by have := (hq j hj).2.2.2.2.2; positivity
  have hsum : 1 / 2 * ∑ j ∈ range m, log (1 + q j) - 1 / 2 * log (1 + q 0) + ell s θ (x * n) +
      log (P / (n * s)) ≤
      ∑ j ∈ range m, ell s θ ((j + 1) * (x * n)) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    have h1 : ∀ j ∈ range k, 1 / 2 * log (1 + q (j + 3)) ≤
        ell s θ (((j + 3 : ℕ) + 1) * (x * n)) := fun j hj =>
      (hval (j + 3) (mem_range.2 (by have := mem_range.1 hj; omega))).1
    have h2 := sum_le_sum h1
    rw [← mul_sum] at h2
    have h3 := (hval 1 (mem_range.2 (by omega))).2 hq1
    have h4 := (hval 2 (mem_range.2 (by omega))).2 hq2
    have e1 : ∀ g : ℕ → ℝ, ∑ j ∈ range (k + 3), g j =
        g 0 + g 1 + g 2 + ∑ j ∈ range k, g (j + 3) := fun g => by
      rw [add_comm k 3, sum_range_add]
      simp only [sum_range_succ, sum_range_zero, zero_add]
      congr 1
      exact sum_congr rfl fun j _ => by rw [add_comm]
    rw [e1, e1]
    have e2 : ((0 : ℕ) + 1 : ℝ) * (x * n) = x * n := by push_cast; ring
    rw [e2]
    linarith
  have h0 := (hval 0 (mem_range.2 (by omega))).1
  rw [Nat.cast_zero, zero_add, one_mul] at h0
  have hxn : 2.5 ≤ x * n := hx.trans (mul_le_mul_of_nonneg_left hn hx0.le)
  have h6 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ x * n by positivity)
  have h7 := mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hxn)
  have h8 : 2 * log (P / (n * s)) ≤ x * n * log (P / (n * s)) :=
    mul_le_mul_of_nonneg_right (by linarith) hlam
  have hsplit : log (0.6 * θ / s) ≤ log (0.6 * t2 / P) + log (P / (n * s)) := by
    rw [← log_mul (by positivity) (by positivity)]
    refine log_le_log (by positivity) ?_
    have e1 : 0.6 * t2 / P * (P / (n * s)) = 0.6 * (t2 / n) / s := by field_simp
    rw [e1]
    have : θ ≤ t2 / n := by rw [le_div_iff₀ hn0]; linarith
    gcongr
  have h12 := linear_ge_log (by linarith : 0 < n0) hn (show (0 : ℝ) ≤ 1 / 2 by norm_num) le_rfl hd1
  have h13 := mul_le_mul_of_nonneg_right hd hn0.le
  have h14 := mul_le_mul_of_nonneg_left hA (show 0 ≤ x / 2 * n by positivity)
  rw [hprod] at h14
  linarith

end BBKQProductMonotonicity
