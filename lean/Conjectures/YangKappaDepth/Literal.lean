import Conjectures.YangKappaDepth.Estimates

/-!
# The printed form of equation (2.7)

The printed right side of (2.7) uses the greedy `κ₂₁` sequence `t`.  Here `V` is the resulting
reference sequence.  The same `A` has depth 26 relative to `V`, the operation takes it out of the
class `κ₂₂`, and no positive formal iterate improves its reciprocal sum.
-/

namespace YangKappaDepth

/-- The greedy `κ₂₁` sequence, equation (2.6). -/
abbrev t : ℕ → ℤ := greedy kappa21

/-- The sequence defined by the printed equation (2.7). -/
abbrev V : ℕ → ℤ := fromLines kappa22 t

/-! ## The sequence `t` -/

theorem two_Q21 (k : ℤ) : 2 * kappa21.Q k = 3 * k ^ 2 - 21 * k + 28 := by
  apply Int.mul_ediv_cancel'
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · exact ⟨6 * m ^ 2 - 21 * m + 14, by ring⟩
  · exact ⟨6 * m ^ 2 - 15 * m + 5, by ring⟩

theorem line21 (r : ℕ → ℤ) (k n : ℕ) :
    line kappa21 r k n = ((k : ℤ) + 1) * n - ((k : ℤ) - 2) * r k + kappa21.Q k := rfl

theorem t_eq {n : ℕ} (hn : 3 ≤ n) : t n =
    (Finset.Ioo 2 n).fold max (4 * (n : ℤ) - 7) (fun k => line kappa21 t k n) := by
  refine (greedy_eq kappa21 n).trans ?_
  rw [fromLines, ite_eq_right (by change ¬ n ≤ 2; omega)]
  rfl

theorem t_ge {n : ℕ} (hn : 3 ≤ n) : 4 * (n : ℤ) - 7 ≤ t n := by
  rw [t_eq hn]; exact (Finset.le_fold_max _).2 (Or.inl le_rfl)

theorem t_attained {n : ℕ} (hn : 3 ≤ n) : t n = 4 * n - 7 ∨
    ∃ k, 3 ≤ k ∧ k < n ∧ 2 * t n ≤ 2 * ((k : ℤ) + 1) * n - (5 * k ^ 2 - 9 * k) := by
  rcases (Finset.le_fold_max _).1 (t_eq hn).le with h | ⟨k, hk, h⟩
  · exact Or.inl (le_antisymm h (t_ge hn))
  · rw [Finset.mem_Ioo] at hk
    refine Or.inr ⟨k, hk.1, hk.2, ?_⟩
    have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk.1
    have h1 := mul_le_mul_of_nonneg_left (t_ge hk.1) (by linarith : (0 : ℤ) ≤ k - 2)
    have h2 := two_Q21 k
    rw [line21] at h
    linarith

theorem t_upper {n : ℕ} (hn : 3 ≤ n) :
    t n = 4 * n - 7 ∨ 40 * t n ≤ 40 * n + (2 * (n : ℤ) + 9) ^ 2 := by
  rcases t_attained hn with h | ⟨k, -, -, h⟩
  · exact Or.inl h
  · right; nlinarith [sq_nonneg (10 * (k : ℤ) - (2 * n + 9))]

theorem t_le {n : ℕ} (hn : 3 ≤ n) : 10 * t n ≤ (n : ℤ) ^ 2 + 20 * n + 40 := by
  rcases t_upper hn with h | h
  · rw [h]; nlinarith [sq_nonneg ((n : ℤ) - 10)]
  · linarith

theorem t_15 : t 15 = 53 := by
  apply le_antisymm
  · rcases t_attained (n := 15) (by norm_num) with h | ⟨k, hk, hk', h⟩
    · rw [h]; norm_num
    · have : 2 * ((k : ℤ) + 1) * (15 : ℕ) - (5 * k ^ 2 - 9 * k) ≤ 106 := by
        clear h; interval_cases k <;> norm_num
      linarith
  · have := t_ge (n := 15) (by norm_num)
    push_cast at this; linarith

theorem t_21 : t 21 ≤ 86 := by
  rcases t_upper (n := 21) (by norm_num) with h | h
  · rw [h]; norm_num
  · push_cast at h; omega

/-! ## The sequence `V` -/

theorem V_small {n : ℕ} (hn : n ≤ 3) : V n = init n := fromLines22_small _ hn

theorem V_ge_base {n : ℕ} (hn : 4 ≤ n) : 8 * (n : ℤ) - 24 ≤ V n := by
  rw [V, fromLines22 _ hn]; exact (Finset.le_fold_max _).2 (Or.inl le_rfl)

theorem line_le_V {k n : ℕ} (hk : 4 ≤ k) (hn : k < n) : line kappa22 t k n ≤ V n := by
  rw [V, fromLines22 _ (by omega)]
  exact (Finset.le_fold_max _).2 (Or.inr ⟨k, Finset.mem_Ioo.2 ⟨hk, hn⟩, le_rfl⟩)

theorem lit_bound {k : ℕ} (hk : 4 ≤ k) (n : ℕ) : 2 * (line kappa22 t k n - (8 * n - 24)) ≤
    2 * ((k : ℤ) - 7) * n - k ^ 2 - 19 * k + 102 := by
  have hk' : (4 : ℤ) ≤ k := by exact_mod_cast hk
  have h1 := mul_le_mul_of_nonneg_left (t_ge (n := k) (by omega)) (by linarith : (0 : ℤ) ≤ k - 3)
  have h2 := two_P k
  rw [line22]
  linarith

theorem V_base {n : ℕ} (hn : 4 ≤ n) (h25 : n ≤ 25) : V n = 8 * n - 24 := by
  apply le_antisymm _ (V_ge_base hn)
  rw [V, fromLines22 _ hn, Finset.fold_max_le]
  refine ⟨le_rfl, fun k hk => ?_⟩
  rw [Finset.mem_Ioo] at hk
  have hb := lit_bound (k := k) hk.1 n
  have hn4 : (4 : ℤ) ≤ n := by exact_mod_cast hn
  have hn' : (n : ℤ) ≤ 25 := by exact_mod_cast h25
  by_cases h7 : k ≤ 7
  · obtain ⟨hk4, -⟩ := hk
    interval_cases k <;> push_cast at hb <;> linarith
  · have h8 : (8 : ℤ) ≤ k := by exact_mod_cast (by omega : 8 ≤ k)
    have := mul_le_mul_of_nonneg_left hn' (by linarith : (0 : ℤ) ≤ k - 7)
    nlinarith [sq_nonneg (2 * (k : ℤ) - 31)]

/-- Equation (6), first bound. -/
theorem V_ge_16 {n : ℕ} (hn : 16 ≤ n) : 16 * (n : ℤ) - 228 ≤ V n := by
  have h := line_le_V (k := 15) (n := n) (by norm_num) (by omega)
  have h2 := two_P 15
  rw [line22, t_15] at h
  push_cast at h; linarith

/-- Equation (6), second bound. -/
theorem V_ge_22 {n : ℕ} (hn : 22 ≤ n) : 22 * (n : ℤ) - 555 ≤ V n := by
  have h := line_le_V (k := 21) (n := n) (by norm_num) (by omega)
  have h2 := two_P 21
  have h3 := t_21
  rw [line22] at h
  push_cast at h; linarith

/-- Equation (7): `V n ≥ (6/5) n^{3/2}` from index 36 on. -/
theorem V_ge_sqrt {n : ℕ} (hn : 36 ≤ n) : 6 / 5 * √(n : ℝ) ^ 3 ≤ (V n : ℝ) := by
  set s := √(n : ℝ) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hs6 : 6 ≤ s := by
    apply Real.le_sqrt_of_sq_le
    have : (36 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set k := ⌊2 * s⌋₊
  have hk1 : (k : ℝ) ≤ 2 * s := Nat.floor_le (by positivity)
  have hk2 : 2 * s < k + 1 := Nat.lt_floor_add_one _
  have hk12 : 12 ≤ k := Nat.le_floor (by push_cast; linarith)
  have hkn : k < n := by
    have : (k : ℝ) < n := by nlinarith
    exact_mod_cast this
  have h1 := line_le_V (k := k) (by omega) hkn
  have hk' : (12 : ℤ) ≤ k := by exact_mod_cast hk12
  have h2 := mul_le_mul_of_nonneg_left (t_le (n := k) (by omega)) (by linarith : (0 : ℤ) ≤ k - 3)
  have h3 : 10 * (((k : ℤ) + 1) * n) - (k : ℤ) ^ 3 ≤ 10 * V n := by
    have h4 := two_P k
    rw [line22] at h1
    nlinarith
  have h3' : 10 * (((k : ℝ) + 1) * n) - (k : ℝ) ^ 3 ≤ 10 * (V n : ℝ) := by exact_mod_cast h3
  have h5 : (k : ℝ) ^ 3 ≤ (2 * s) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg k) hk1 3
  have h6 : 2 * s * s ^ 2 ≤ ((k : ℝ) + 1) * n := by
    rw [← hsq]; exact mul_le_mul_of_nonneg_right hk2.le (by positivity)
  nlinarith

theorem V_summable : Summable fun n : ℕ => (V n : ℝ)⁻¹ :=
  summable_of_sqrt (by norm_num) fun _ => V_ge_sqrt

theorem V_pos {n : ℕ} (hn : 1 ≤ n) : 0 < V n := by
  by_cases h : n ≤ 3
  · rw [V_small h, init]; split_ifs
    · omega
    · positivity
  · have := V_ge_base (n := n) (by omega)
    omega

/-! ## The first transformation -/

theorem V_eq_A {n : ℕ} (hn : n ≤ 25) : A n = V n := by
  by_cases h : n ≤ 3
  · rw [A_small h, V_small h]
  · rw [A_before (by omega), W_base (by omega) (by omega), V_base (by omega) hn]

theorem A_26 : A 26 = 184 := by rw [A_before, W_base] <;> norm_num
theorem A_27 : A 27 = 192 := by rw [A_before, W_base] <;> norm_num

theorem V_26 : 188 ≤ V 26 := by
  have := V_ge_16 (n := 26) (by norm_num)
  push_cast at this; linarith

theorem A_ne_V : A 26 ≠ V 26 := by
  have := V_26
  rw [A_26]; omega

theorem A_depth_V : depth V A = 26 := by
  have := depth_eq (r := V) (a := A) (h := 26) (by norm_num) A_ne_V
    fun n _ hn => V_eq_A (by omega)
  exact_mod_cast this

theorem T_V_A : T kappa22 V A =
    fun n => if n ≤ 26 then V n else max (A n) (line kappa22 V 26 n) :=
  T_eq kappa22 (by norm_num) A_ne_V fun n _ hn => V_eq_A (by omega)

theorem T_V_A_26 : 188 ≤ T kappa22 V A 26 := by
  have h : T kappa22 V A 26 = V 26 := by rw [T_V_A]; exact ite_eq_left le_rfl
  rw [h]; exact V_26

theorem T_V_A_27 : T kappa22 V A 27 = 192 := by
  have h1 := V_26
  have h2 := two_P 26
  have h : T kappa22 V A 27 = max (A 27) (line kappa22 V 26 27) := by
    rw [T_V_A]; exact ite_eq_right (by norm_num)
  rw [h, A_27, max_eq_left]
  rw [line22]; push_cast; linarith

/-- Under the printed formula the operation leaves the class in one step. -/
theorem T_V_A_not_isKappa : ¬ IsKappa kappa22 (T kappa22 V A) := by
  intro h
  have h1 : T kappa22 V A 26 + 8 ≤ T kappa22 V A 27 := h.gap 27 (by decide)
  have := T_V_A_26
  rw [T_V_A_27] at h1
  linarith

/-! ## Comparison of partial sums -/

/-- The difference of reciprocals at `n`. -/
noncomputable def dV (n : ℕ) : ℝ := (A n : ℝ)⁻¹ - (V n : ℝ)⁻¹

theorem A_pos {n : ℕ} (hn : 1 ≤ n) : 0 < A n := A_isKappa.pos n hn

theorem dV_first {n : ℕ} (h1 : 26 ≤ n) (h2 : n ≤ 81) :
    (8 * (n : ℝ) - 24)⁻¹ - (16 * (n : ℝ) - 228)⁻¹ ≤ dV n := by
  have hA : (A n : ℝ) = 8 * n - 24 := by
    have : A n = 8 * n - 24 := by rw [A_before (by omega), W_base (by omega) (by omega)]
    exact_mod_cast this
  have hV : 16 * (n : ℝ) - 228 ≤ V n := by exact_mod_cast V_ge_16 (by omega : 16 ≤ n)
  have hn : (26 : ℝ) ≤ n := by exact_mod_cast h1
  rw [dV, hA]
  linarith [inv_anti₀ (by linarith) hV]

theorem W_real_upper {n : ℕ} (hn : 83 ≤ n) :
    (W n : ℝ) ≤ (2 * (n : ℝ) + 39) ^ 2 / 72 + n - 24 := by
  have h : 72 * W n ≤ (2 * (n : ℤ) + 39) ^ 2 + 72 * n - 1728 := by
    rcases W_upper (n := n) (by omega) with h | h
    · have hn' : (83 : ℤ) ≤ n := by exact_mod_cast hn
      have := mul_nonneg (sub_nonneg.2 hn') (by linarith : (0 : ℤ) ≤ 4 * n - 16)
      rw [h]; linarith
    · exact h
  have h' : 72 * (W n : ℝ) ≤ (2 * (n : ℝ) + 39) ^ 2 + 72 * n - 1728 := by exact_mod_cast h
  linarith

theorem dV_nonneg {n : ℕ} (h1 : 26 ≤ n) (h2 : n ≤ 324) : 0 ≤ dV n := by
  have hA0 : (0 : ℝ) < A n := by exact_mod_cast A_pos (by omega : 1 ≤ n)
  refine sub_nonneg.2 (inv_anti₀ hA0 ?_)
  by_cases h82 : n ≤ 82
  · have h3 : A n ≤ V n := by
      by_cases h : n = 82
      · subst h
        have := V_ge_22 (n := 82) (by norm_num)
        push_cast at this; rw [A_82]; linarith
      · rw [A_before (by omega), W_base (by omega) h82]
        have := V_ge_16 (n := n) (by omega)
        omega
    exact_mod_cast h3
  · rw [A_eq_W (by omega)]
    refine le_trans ?_ (V_ge_sqrt (by omega))
    have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have hs9 : 9 ≤ √(n : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      have : (83 : ℝ) ≤ n := by exact_mod_cast (by omega : 83 ≤ n)
      linarith
    have hs18 : √(n : ℝ) ≤ 18 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : (n : ℝ) ≤ 324 := by exact_mod_cast h2
      linarith
    have hW := W_real_upper (n := n) (by omega)
    set s := √(n : ℝ)
    rw [← hsq] at hW
    have h3 : 0 ≤ s ^ 2 * ((s - 9) * (18 - s)) :=
      mul_nonneg (sq_nonneg s) (mul_nonneg (by linarith) (by linarith))
    nlinarith [mul_nonneg (sq_nonneg s) (by linarith : 0 ≤ s - 9)]

theorem dV_second {n : ℕ} (h1 : 83 ≤ n) (h2 : n ≤ 123) : (30 * (n : ℝ))⁻¹ ≤ dV n := by
  have h1' : (83 : ℝ) ≤ n := by exact_mod_cast h1
  have h2' : (n : ℝ) ≤ 123 := by exact_mod_cast h2
  have hA0 : (0 : ℝ) < A n := by exact_mod_cast A_pos (by omega : 1 ≤ n)
  have hA : (A n : ℝ) ≤ 10 * n := by
    rw [A_eq_W (by omega)]
    have := W_real_upper (n := n) (by omega)
    nlinarith
  have hV : 15 * (n : ℝ) ≤ V n := by
    have : 22 * (n : ℝ) - 555 ≤ V n := by exact_mod_cast V_ge_22 (by omega : 22 ≤ n)
    linarith
  have e1 := inv_anti₀ hA0 hA
  have e2 := inv_anti₀ (by linarith) hV
  have e3 : (30 * (n : ℝ))⁻¹ = (10 * (n : ℝ))⁻¹ - (15 * (n : ℝ))⁻¹ := by
    have : (n : ℝ) ≠ 0 := by linarith
    field_simp; norm_num
  rw [dV, e3]; linarith

/-- The telescoping majorant of the tail. -/
noncomputable def phi (n : ℕ) : ℝ := 5 / 3 * (√(n : ℝ))⁻¹ - 15 * ((n : ℝ) + 1)⁻¹

theorem phi_nonneg {n : ℕ} (hn : 81 ≤ n) : 0 ≤ phi n := by
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hs9 : 9 ≤ √(n : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have : (81 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [phi, sub_nonneg]
  have : ((n : ℝ) + 1)⁻¹ ≤ (9 * √(n : ℝ))⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  rw [mul_inv] at this
  linarith

theorem dV_tail {n : ℕ} (hn : 324 ≤ n) :
    phi (n + 1) - phi n - cost (n + 1) ≤ dV (n + 1) := by
  have hn' : (324 : ℝ) ≤ n := by exact_mod_cast hn
  have hloss := loss_le (n := n + 1) (by omega)
  have hW0 : (0 : ℝ) < W (n + 1) := by exact_mod_cast W_isKappa.pos (n + 1) (by omega)
  have hW : (W (n + 1) : ℝ) ≤ ((n : ℝ) + 1) ^ 2 / 15 := by
    have := W_real_upper (n := n + 1) (by omega)
    push_cast at this
    nlinarith
  have hV := V_ge_sqrt (n := n + 1) (by omega)
  have hsq1 : √((n + 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) + 1 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
  have hsq0 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hx0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hle : √(n : ℝ) ≤ √((n + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
  have e1 := inv_anti₀ hW0 hW
  have hy0 : 0 < √((n + 1 : ℕ) : ℝ) := hx0.trans_le hle
  have e2 := inv_anti₀ (by positivity) hV
  -- the two telescoping inequalities
  have e3 : 15 * (((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 1 + 1)⁻¹) ≤ (((n : ℝ) + 1) ^ 2 / 15)⁻¹ := by
    rw [inv_sub_inv (by positivity) (by positivity), inv_div, ← mul_div_assoc]
    apply div_le_div₀ (by norm_num) (by linarith) (by positivity)
    nlinarith
  have e4 : (6 / 5 * √((n + 1 : ℕ) : ℝ) ^ 3)⁻¹ ≤
      5 / 3 * ((√(n : ℝ))⁻¹ - (√((n + 1 : ℕ) : ℝ))⁻¹) := by
    set x := √(n : ℝ)
    set y := √((n + 1 : ℕ) : ℝ)
    have hxy : (y - x) * (y + x) = 1 := by ring_nf; linarith
    rw [inv_sub_inv hx0.ne' hy0.ne', ← mul_div_assoc, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : 1 ≤ (y - x) * (2 * y) := by
      rw [← hxy]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : x * y ≤ y ^ 2 := by nlinarith
    have h4 : y ^ 2 * 1 ≤ y ^ 2 * ((y - x) * (2 * y)) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg y)
    nlinarith
  rw [dV, phi, phi]
  push_cast at e4 e2 ⊢
  linarith

theorem sum_first : (0.038 : ℚ) ≤
    ∑ n ∈ Finset.Icc (26 : ℕ) 81, ((8 * (n : ℚ) - 24)⁻¹ - (16 * (n : ℚ) - 228)⁻¹) := by
  decide +kernel

theorem sum_second : (0.013 : ℚ) ≤ ∑ n ∈ Finset.Icc (83 : ℕ) 123, (30 * (n : ℚ))⁻¹ := by
  decide +kernel

theorem partial_324 : (0.051 : ℝ) ≤ ∑ n ∈ Finset.Icc 26 324, dV n := by
  have h1 : (0.038 : ℝ) ≤ ∑ n ∈ Finset.Icc 26 81, dV n := by
    refine le_trans ?_ (Finset.sum_le_sum fun n hn =>
      dV_first (Finset.mem_Icc.1 hn).1 (Finset.mem_Icc.1 hn).2)
    have := (Rat.cast_le (K := ℝ)).2 sum_first
    push_cast at this
    exact this
  have h2 : (0.013 : ℝ) ≤ ∑ n ∈ Finset.Icc 83 123, dV n := by
    refine le_trans ?_ (Finset.sum_le_sum fun n hn =>
      dV_second (Finset.mem_Icc.1 hn).1 (Finset.mem_Icc.1 hn).2)
    have := (Rat.cast_le (K := ℝ)).2 sum_second
    push_cast at this
    exact this
  have hd : Disjoint (Finset.Icc 26 81) (Finset.Icc 83 123) := by
    rw [Finset.disjoint_left]; intro n hn hn'
    rw [Finset.mem_Icc] at hn hn'; omega
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg (f := dV)
    (s := Finset.Icc 26 81 ∪ Finset.Icc 83 123) (t := Finset.Icc 26 324)
    (fun n hn => by
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at hn
      rw [Finset.mem_Icc]; omega)
    (fun n hn _ => dV_nonneg (Finset.mem_Icc.1 hn).1 (Finset.mem_Icc.1 hn).2)
  rw [Finset.sum_union hd] at h3
  norm_num at h1 h2 h3 ⊢
  linarith

theorem partial_tail {h : ℕ} (hh : 324 ≤ h) :
    0.051 + phi h - phi 324 - ∑ n ∈ Finset.Icc 26 h, cost n ≤ ∑ n ∈ Finset.Icc 26 h, dV n := by
  induction h, hh using Nat.le_induction with
  | base =>
    have := partial_324
    have := Finset.sum_nonneg fun n (_ : n ∈ Finset.Icc 26 324) => cost_nonneg n
    linarith
  | succ h hh ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    linarith [dV_tail hh]

/-- Equation (8), with a uniform positive lower bound. -/
theorem partial_pos {h : ℕ} (hh : 26 ≤ h) : (1e-4 : ℝ) ≤ ∑ n ∈ Finset.Icc 26 h, dV n := by
  rcases le_total h 324 with h2 | h2
  · have h1 := Finset.single_le_sum (f := dV) (s := Finset.Icc 26 h) (a := 26)
      (fun n hn => dV_nonneg (Finset.mem_Icc.1 hn).1 ((Finset.mem_Icc.1 hn).2.trans h2))
      (Finset.mem_Icc.2 ⟨le_rfl, hh⟩)
    refine le_trans ?_ h1
    refine le_trans ?_ (dV_first le_rfl (by norm_num))
    norm_num
  · have h1 := partial_tail h2
    have h3 := cost_sum (Finset.Icc 26 h)
    have h4 := phi_nonneg (n := h) (by omega)
    have h5 : phi 324 = 5 / 54 - 15 / 325 := by
      have : √((324 : ℕ) : ℝ) = 18 := by
        rw [show ((324 : ℕ) : ℝ) = 18 ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num)
      rw [phi, this]; norm_num
    rw [h5] at h1
    norm_num at h1 h3 ⊢
    linarith

/-! ## Formal iteration -/

/-- Reciprocals of `V` up to `h` and of `A` afterwards. -/
noncomputable def mixed (h n : ℕ) : ℝ := if n ≤ h then (V n : ℝ)⁻¹ else (A n : ℝ)⁻¹

theorem mixed_sub (h n : ℕ) : (A n : ℝ)⁻¹ - mixed h n =
    if n ∈ Finset.Icc 26 h then dV n else 0 := by
  have hI := Finset.mem_Icc (a := 26) (b := h) (x := n)
  rw [mixed]
  by_cases h1 : n ≤ h
  · by_cases h2 : 26 ≤ n
    · rw [ite_eq_left h1, ite_eq_left (hI.2 ⟨h2, h1⟩), dV]
    · rw [ite_eq_left h1, ite_eq_right fun hn => h2 (hI.1 hn).1, V_eq_A (by omega), sub_self]
  · rw [ite_eq_right h1, ite_eq_right fun hn => h1 (hI.1 hn).2, sub_self]

theorem diff_hasSum (h : ℕ) : HasSum (fun n => (A n : ℝ)⁻¹ - mixed h n)
    (∑ n ∈ Finset.Icc 26 h, dV n) := by
  have h1 : HasSum (fun n => (A n : ℝ)⁻¹ - mixed h n)
      (∑ n ∈ Finset.Icc 26 h, ((A n : ℝ)⁻¹ - mixed h n)) :=
    hasSum_sum_of_ne_finset_zero fun n hn => by rw [mixed_sub, ite_eq_right hn]
  rwa [Finset.sum_congr rfl fun n hn => by rw [mixed_sub, ite_eq_left hn]] at h1

theorem mixed_summable (h : ℕ) : Summable (mixed h) := by
  have := A_summable.sub (diff_hasSum h).summable
  simpa using this

theorem mixed_tsum {h : ℕ} (hh : 26 ≤ h) : ∑' n, mixed h n + 1e-4 ≤ rhoReal A := by
  have h1 := (A_summable.tsum_sub (mixed_summable h)).symm.trans (diff_hasSum h).tsum_eq
  rw [← rhoReal_eq (A_small (by norm_num)) A_summable] at h1
  linarith [partial_pos hh]

theorem mixed_shift (h : ℕ) : ∑' n, mixed h (n + 1) = ∑' n, mixed h n := by
  rw [(mixed_summable h).tsum_eq_zero_add]
  have : mixed h 0 = 0 := by
    rw [mixed, ite_eq_left (by omega), V_small (by norm_num)]; simp [init]
  rw [this, zero_add]

theorem mixed_nonneg (h n : ℕ) : 0 ≤ mixed h n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [mixed, ite_eq_left (by omega), V_small (by norm_num)]; simp [init]
  · have h1 : (0 : ℝ) < V n := by exact_mod_cast V_pos hn
    have h2 : (0 : ℝ) < A n := by exact_mod_cast A_pos hn
    unfold mixed; split_ifs <;> positivity

/-- The printed reference sequence itself has a smaller reciprocal sum than `A`. -/
theorem rhoReal_V : rhoReal V + 1e-4 ≤ rhoReal A := by
  rw [rhoReal_eq (V_small (by norm_num)) V_summable]
  have h : ∑' n, (V n : ℝ)⁻¹ ≤ rhoReal A - 1e-4 := by
    refine V_summable.tsum_le_of_sum_range_le fun N => ?_
    have h1 := (mixed_summable (N + 26)).sum_le_tsum (Finset.range N)
      fun n _ => mixed_nonneg _ n
    have h2 := mixed_tsum (h := N + 26) (by omega)
    have h3 : ∑ n ∈ Finset.range N, mixed (N + 26) n = ∑ n ∈ Finset.range N, (V n : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun n hn => by
        rw [Finset.mem_range] at hn
        rw [mixed, ite_eq_left (by omega)]
    linarith
  linarith

/-- The form of every positive formal iterate: a prefix of `V` of length at least 26, followed by
entries at least those of `A`; or all of `V`. -/
def Prefixed (a : ℕ → ℤ) : Prop := (∀ n, 1 ≤ n → a n = V n) ∨
  ∃ h, 26 ≤ h ∧ (∀ n, 1 ≤ n → n ≤ h → a n = V n) ∧ ∀ n, h < n → A n ≤ a n

theorem Prefixed.T {a : ℕ → ℤ} (ha : Prefixed a) : Prefixed (T kappa22 V a) := by
  rcases first_or V a with h | ⟨h, h1, hne, hlt⟩
  · rwa [T_id kappa22 h]
  · rcases ha with ha | ⟨m, hm, hp, hge⟩
    · exact absurd (ha h h1) hne
    · have hmh : m < h := by
        by_contra hh; exact hne (hp h h1 (by omega))
      right
      rw [T_eq kappa22 h1 hne hlt]
      exact ⟨h, by omega, fun n _ hn => ite_eq_left hn, fun n hn => by
        change A n ≤ if n ≤ h then V n else _
        rw [ite_eq_right (by omega)]
        exact (hge n (by omega)).trans (le_max_left _ _)⟩

theorem iterate_prefixed {m : ℕ} (hm : 1 ≤ m) : Prefixed ((T kappa22 V)^[m] A) := by
  induction m, hm using Nat.le_induction with
  | base =>
    right
    refine ⟨26, le_rfl, fun n _ hn => ?_, fun n hn => ?_⟩
    · rw [Function.iterate_one, T_V_A]; exact ite_eq_left hn
    · rw [Function.iterate_one, T_V_A]
      change A n ≤ if n ≤ 26 then V n else _
      rw [ite_eq_right (by omega)]; exact le_max_left _ _
  | succ m _ ih => rw [Function.iterate_succ_apply']; exact ih.T

theorem Prefixed.pos {a : ℕ → ℤ} (ha : Prefixed a) {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  rcases ha with ha | ⟨h, -, hp, hge⟩
  · rw [ha n hn]; exact V_pos hn
  · by_cases h1 : n ≤ h
    · rw [hp n hn h1]; exact V_pos hn
    · exact (A_pos hn).trans_le (hge n (by omega))

theorem Prefixed.bound {a : ℕ → ℤ} (ha : Prefixed a) :
    Summable (fun n : ℕ => (a (n + 1) : ℝ)⁻¹) ∧ rhoReal a + 1e-4 ≤ rhoReal A := by
  rcases id ha with h | ⟨h, hh, hp, hge⟩
  · have h1 : (fun n : ℕ => (a (n + 1) : ℝ)⁻¹) = fun n : ℕ => (V (n + 1) : ℝ)⁻¹ :=
      funext fun n => by rw [h (n + 1) (by omega)]
    have h2 : rhoReal a = rhoReal V := by rw [rhoReal, h1, rhoReal]
    rw [h1, h2]
    exact ⟨summable_shift V_summable, rhoReal_V⟩
  · have hle : ∀ n : ℕ, (a (n + 1) : ℝ)⁻¹ ≤ mixed h (n + 1) := by
      intro n
      unfold mixed; split_ifs with h1
      · rw [hp (n + 1) (by omega) h1]
      · exact inv_anti₀ (by exact_mod_cast A_pos (by omega : 1 ≤ n + 1))
          (by exact_mod_cast hge (n + 1) (by omega))
    have hs := (summable_nat_add_iff 1).2 (mixed_summable h)
    have h0 : ∀ n : ℕ, 0 ≤ (a (n + 1) : ℝ)⁻¹ := fun n =>
      inv_nonneg.2 (by exact_mod_cast (ha.pos (by omega : 1 ≤ n + 1)).le)
    have hsa := Summable.of_nonneg_of_le h0 hle hs
    refine ⟨hsa, ?_⟩
    have h1 := hsa.tsum_le_tsum hle hs
    rw [mixed_shift] at h1
    have h2 := mixed_tsum hh
    rw [rhoReal]; linarith

end YangKappaDepth
