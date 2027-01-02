import Conjectures.Erdos77RamseyLimit.Limits
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# One row of the common estimate

`Row` records the facts that the cochromatic and the chromatic covering problems share.
From these facts alone the file proves the logarithmic upper bound for the averaged obstruction,
the tail estimate, both endpoint identities, and smallness in logarithmic density of the
difference between the normalized cover and the normalized inverse threshold.
-/

set_option linter.unusedSectionVars false

namespace Erdos77RamseyLimit

open Filter Topology Finset

/-- The running average of a function on positive orders. -/
noncomputable def avg (u : ℕ → ℝ) (n : ℕ) : ℝ := (∑ j ∈ Icc 1 n, u j) / n

/-- The data common to the two covering problems: `H` is the obstruction, `T` its threshold
function, and `F` the largest cover. -/
structure Row where
  /-- the exponent, one or two -/
  d : ℕ
  /-- the least obstruction at a given order -/
  H : ℕ → ℝ
  /-- the largest order with obstruction at most `k` -/
  T : ℕ → ℕ
  /-- the largest cover at a given order -/
  F : ℕ → ℝ
  hd : d = 1 ∨ d = 2
  one_le : ∀ {n}, 1 ≤ n → 1 ≤ H n
  mono : ∀ {m n}, 1 ≤ m → m ≤ n → H m ≤ H n
  thr : ∀ {n k : ℕ}, 1 ≤ n → 1 ≤ k → (H n ≤ k ↔ n ≤ T k)
  low : ∀ {n}, 1 ≤ n → (H n ^ d)⁻¹ ≤ F n / n
  up : ∀ {n}, 1 ≤ n → F n / n ≤ avg (fun j => (H j ^ d)⁻¹) n
  T_pos : ∀ {k}, 1 ≤ k → 1 ≤ T k
  T_le : ∀ {k : ℕ}, 1 ≤ k → lg (T k) ≤ 3 * k
  T_ge : ∀ {k : ℕ}, 3 ≤ k → (k : ℝ) / 5 ≤ lg (T k)

namespace Row

variable (X : Row)

/-- `u(n) = H(n)^{-d}`. -/
noncomputable def u (n : ℕ) : ℝ := (X.H n ^ X.d)⁻¹
/-- `v(n)`, the average of `u` over orders up to `n`. -/
noncomputable def v (n : ℕ) : ℝ := avg X.u n
/-- The `d`-th root. -/
noncomputable def rt (x : ℝ) : ℝ := x ^ ((1 : ℝ) / X.d)
/-- The normalized cover. -/
noncomputable def D (n : ℕ) : ℝ := lg n * X.rt (X.F n / n)
/-- The normalized inverse threshold. -/
noncomputable def W (n : ℕ) : ℝ := lg n / X.H n
/-- The exponent of the threshold. -/
noncomputable def e (k : ℕ) : ℝ := lg (X.T k) / k

theorem d_pos : 0 < X.d := by rcases X.hd with h | h <;> omega

theorem rt_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : X.rt x ≤ X.rt y :=
  Real.rpow_le_rpow hx h (by positivity)

theorem rt_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ X.rt x := Real.rpow_nonneg hx _

theorem rt_pow {x : ℝ} (hx : 0 ≤ x) : X.rt (x ^ X.d) = x := by
  rw [rt, one_div, Real.pow_rpow_inv_natCast hx X.d_pos.ne']

theorem rt_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : X.rt (x + y) ≤ X.rt x + X.rt y := by
  refine Real.rpow_add_le_add_rpow hx hy (by positivity) ?_
  have : (1 : ℝ) ≤ X.d := by exact_mod_cast X.d_pos
  exact (div_le_one (by linarith)).2 this

theorem H_pos {n : ℕ} (hn : 1 ≤ n) : 0 < X.H n := zero_lt_one.trans_le (X.one_le hn)

theorem u_pos {n : ℕ} (hn : 1 ≤ n) : 0 < X.u n := by have := X.H_pos hn; unfold u; positivity

theorem u_le_one {n : ℕ} (hn : 1 ≤ n) : X.u n ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (X.one_le hn))

theorem u_anti {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) : X.u n ≤ X.u m := by
  have := X.H_pos hm
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ this.le (X.mono hm h) _)

theorem rt_u {n : ℕ} (hn : 1 ≤ n) : X.rt (X.u n) = (X.H n)⁻¹ := by
  rw [u, ← inv_pow, X.rt_pow (inv_nonneg.2 (X.H_pos hn).le)]

theorem v_nonneg (n : ℕ) : 0 ≤ X.v n :=
  div_nonneg (sum_nonneg fun j hj => (X.u_pos (mem_Icc.1 hj).1).le) (by positivity)

theorem F_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ X.F n / n := (X.u_pos hn).le.trans (X.low hn)

theorem u_le_v {n : ℕ} (hn : 1 ≤ n) : X.u n ≤ X.v n := (X.low hn).trans (X.up hn)

theorem v_pos {n : ℕ} (hn : 1 ≤ n) : 0 < X.v n := (X.u_pos hn).trans_le (X.u_le_v hn)

theorem v_mul {n : ℕ} (hn : 1 ≤ n) : X.v n * n = ∑ j ∈ Icc 1 n, X.u j := by
  have : (n : ℝ) ≠ 0 := by positivity
  rw [v, avg, div_mul_cancel₀ _ this]

theorem v_succ {n : ℕ} (hn : 1 ≤ n) :
    X.v (n + 1) - X.u (n + 1) = n * (X.v n - X.v (n + 1)) := by
  have h1 := X.v_mul hn
  have h2 := X.v_mul (n := n + 1) (by omega)
  rw [← insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp)] at h2
  push_cast at h2
  linarith

theorem v_anti {n : ℕ} (hn : 1 ≤ n) : X.v (n + 1) ≤ X.v n := by
  have h1 := X.v_succ hn
  have h2 := X.u_le_v (n := n + 1) (by omega)
  have h3 : (0 : ℝ) < n := by positivity
  by_contra h
  nlinarith [not_le.1 h]

/-- The telescoping majorant of one tail term. -/
theorem term_le {n : ℕ} (hn : 1 ≤ n) :
    (X.rt (X.v (n + 1)) - X.rt (X.u (n + 1))) / (n + 1 : ℕ)
      ≤ 3 * (X.rt (X.v n) - X.rt (X.v (n + 1))) := by
  have h1 := X.v_succ hn
  have h2 := X.v_anti hn
  have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 := X.u_le_v (n := n + 1) (by omega)
  have h5 := X.v_pos (n := n + 1) (by omega)
  have h6 := X.u_pos (n := n + 1) (by omega)
  push_cast
  rw [div_le_iff₀ (by linarith)]
  rcases X.hd with h | h
  · have e : ∀ x, X.rt x = x := fun x => by simp [rt, h]
    simp only [e]
    nlinarith
  · have e : ∀ x, X.rt x = √x := fun x => by rw [rt, h, Real.sqrt_eq_rpow]; norm_num
    simp only [e]
    set a := √(X.v n); set b := √(X.v (n + 1)); set c := √(X.u (n + 1))
    have ha : a ^ 2 = X.v n := Real.sq_sqrt (by linarith)
    have hb : b ^ 2 = X.v (n + 1) := Real.sq_sqrt (by linarith)
    have hc : c ^ 2 = X.u (n + 1) := Real.sq_sqrt (by linarith)
    have hb0 : 0 < b := Real.sqrt_pos.2 h5
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    have hab : b ≤ a := Real.sqrt_le_sqrt h2
    have hcb : c ≤ b := Real.sqrt_le_sqrt h4
    rw [← ha, ← hb, ← hc] at h1
    have h7 : a ≤ 2 * b := by
      have : n * a ^ 2 ≤ (n + 1) * b ^ 2 := by nlinarith
      have : a ^ 2 ≤ (2 * b) ^ 2 := by nlinarith
      exact le_of_sq_le_sq this (by linarith)
    have h8 : (b - c) * b ≤ n * (a - b) * (3 * b) := by
      have : (b - c) * b ≤ b ^ 2 - c ^ 2 := by nlinarith
      have h9 : n * (a ^ 2 - b ^ 2) ≤ n * ((a - b) * (3 * b)) := by
        gcongr; nlinarith
      linarith
    have h9 : b - c ≤ 3 * (n * (a - b)) := by
      refine le_of_mul_le_mul_right (a := b) ?_ hb0; linarith
    nlinarith

theorem rt_diff_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ X.rt (X.F n / n) - (X.H n)⁻¹ := by
  rw [← X.rt_u hn]; exact sub_nonneg.2 (X.rt_mono (X.u_pos hn).le (X.low hn))

theorem rt_diff_le {n : ℕ} (hn : 1 ≤ n) :
    X.rt (X.F n / n) - (X.H n)⁻¹ ≤ X.rt (X.v n) - X.rt (X.u n) := by
  rw [← X.rt_u hn]; exact sub_le_sub_right (X.rt_mono (X.F_nonneg hn) (X.up hn)) _

/-- Finite form of the tail estimate. -/
theorem tail_finite {N M : ℕ} (hN : 1 ≤ N) (hM : N ≤ M) :
    ∑ n ∈ Ioc N M, (X.rt (X.F n / n) - (X.H n)⁻¹) / n ≤ 3 * X.rt (X.v N) := by
  have key : ∑ n ∈ Ioc N M, (X.rt (X.F n / n) - (X.H n)⁻¹) / n
      ≤ 3 * (X.rt (X.v N) - X.rt (X.v M)) := by
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      rw [← insert_Ioc_right_eq_Ioc_add_one (by omega), sum_insert (by simp)]
      have h1 := X.term_le (n := M) (by omega)
      have h2 := div_le_div_of_nonneg_right (X.rt_diff_le (n := M + 1) (by omega))
        (by positivity : (0 : ℝ) ≤ (M + 1 : ℕ))
      linarith
  have := X.rt_nonneg (X.v_nonneg M)
  linarith

/-- The tail estimate: the full tail is nonnegative, summable and at most `3 v(N)^{1/d}`. -/
theorem tail {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun n : ℕ => if N < n then (X.rt (X.F n / n) - (X.H n)⁻¹) / n else 0) ∧
    0 ≤ ∑' n : ℕ, (if N < n then (X.rt (X.F n / n) - (X.H n)⁻¹) / n else 0) ∧
    ∑' n : ℕ, (if N < n then (X.rt (X.F n / n) - (X.H n)⁻¹) / n else 0) ≤ 3 * X.rt (X.v N) := by
  have h0 : ∀ n : ℕ, 0 ≤ (if N < n then (X.rt (X.F n / n) - (X.H n)⁻¹) / n else 0) := by
    intro n; split_ifs with h
    · exact div_nonneg (X.rt_diff_nonneg (by omega)) (by positivity)
    · exact le_rfl
  have h1 : ∀ m, ∑ n ∈ range m, (if N < n then (X.rt (X.F n / n) - (X.H n)⁻¹) / n else 0)
      ≤ 3 * X.rt (X.v N) := by
    intro m
    refine le_trans ?_ (X.tail_finite hN (le_max_left N m))
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun n hn _ => ?_
    · intro n; simp; omega
    · exact div_nonneg (X.rt_diff_nonneg (by simp at hn; omega)) (by positivity)
  exact ⟨summable_of_sum_range_le h0 h1, tsum_nonneg h0, Real.tsum_le_of_sum_range_le h0 h1⟩

/-! ### Size of the obstruction -/

theorem ceil_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ ⌈X.H n⌉₊ := Nat.one_le_ceil_iff.2 (X.H_pos hn)

theorem le_T_ceil {n : ℕ} (hn : 1 ≤ n) : n ≤ X.T ⌈X.H n⌉₊ :=
  (X.thr hn (X.ceil_pos hn)).1 (Nat.le_ceil _)

theorem T_lt {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (h : (k : ℝ) < X.H n) : X.T k < n := by
  by_contra hc; exact absurd ((X.thr hn hk).2 (not_lt.1 hc)) (not_le.2 h)

theorem lg_le_H {n : ℕ} (hn : 1 ≤ n) : lg n ≤ 6 * X.H n := by
  have h1 := lg_mono (by exact_mod_cast hn) (show (n : ℝ) ≤ X.T ⌈X.H n⌉₊ by exact_mod_cast X.le_T_ceil hn)
  have h2 := X.T_le (X.ceil_pos hn)
  have h3 := Nat.ceil_lt_add_one (X.H_pos hn).le
  have h4 := X.one_le hn
  linarith

theorem H_le_lg {n : ℕ} (hn : 2 ≤ n) : X.H n ≤ 5 * lg n + 4 := by
  by_contra h
  have h := not_le.1 h
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 < lg n := lg_pos (by linarith)
  obtain ⟨k, hk⟩ : ∃ k, k = ⌈X.H n⌉₊ - 1 := ⟨_, rfl⟩
  have h1 : 5 ≤ ⌈X.H n⌉₊ := by
    have : (4 : ℝ) < ⌈X.H n⌉₊ := by linarith [Nat.le_ceil (X.H n)]
    exact_mod_cast this
  have h2 : (k : ℝ) + 1 = ⌈X.H n⌉₊ := by
    have : k + 1 = ⌈X.H n⌉₊ := by omega
    exact_mod_cast this
  have h3 := Nat.ceil_lt_add_one (X.H_pos (show 1 ≤ n by omega)).le
  have h4 := X.T_lt (n := n) (k := k) (by omega) (by omega) (by linarith)
  have h5 := X.T_ge (k := k) (by omega)
  have h6 := lg_mono (by exact_mod_cast X.T_pos (k := k) (by omega))
    (show (X.T k : ℝ) ≤ n by exact_mod_cast h4.le)
  linarith [Nat.le_ceil (X.H n)]

theorem H_tendsto : Tendsto X.H atTop atTop := by
  have := tendsto_lg_nat.const_mul_atTop (show (0 : ℝ) < 1 / 6 by norm_num)
  refine tendsto_atTop_mono' _ ?_ this
  filter_upwards [eventually_ge_atTop 1] with n hn
  linarith [X.lg_le_H hn]

theorem T_tendsto : Tendsto X.T atTop atTop := by
  have h : Tendsto (fun k => lg (X.T k)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop (R := ℝ) |>.atTop_div_const
      (show (0 : ℝ) < 5 by norm_num))
    filter_upwards [eventually_ge_atTop 3] with k hk using X.T_ge hk
  rw [tendsto_atTop]
  intro b
  filter_upwards [h.eventually_gt_atTop (lg b), eventually_ge_atTop 1] with k h1 h2
  by_contra hc
  exact absurd (lg_mono (by exact_mod_cast X.T_pos h2)
    (show (X.T k : ℝ) ≤ b by exact_mod_cast (not_le.1 hc).le)) (not_le.2 h1)

/-- `v(n)^{1/d} = O(1 / log n)`. -/
theorem rt_v_le {n : ℕ} (hn : 2 ≤ n) : X.rt (X.v n) ≤ 18 / lg n := by
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < lg n := lg_pos (by linarith)
  have hv : X.v n ≤ 1 / √n + (12 / lg n) ^ X.d := by
    have h1 : X.v n * n ≤ √n + n * (12 / lg n) ^ X.d := by
      rw [X.v_mul (by omega), ← sum_filter_add_sum_filter_not (Icc 1 n) (fun j => j ≤ n.sqrt)]
      apply add_le_add
      · calc _ ≤ ∑ j ∈ (Icc 1 n).filter (fun j => j ≤ n.sqrt), (1 : ℝ) :=
              sum_le_sum fun j hj => X.u_le_one (by simp at hj; omega)
          _ ≤ ∑ j ∈ Icc 1 n.sqrt, (1 : ℝ) := by
              refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by norm_num
              intro j; simp; omega
          _ = n.sqrt := by simp
          _ ≤ √n := Real.nat_sqrt_le_real_sqrt
      · calc _ ≤ ∑ j ∈ (Icc 1 n).filter (fun j => ¬ j ≤ n.sqrt), (12 / lg n) ^ X.d := by
              refine sum_le_sum fun j hj => ?_
              simp only [mem_filter, mem_Icc] at hj
              have h2 := X.lg_le_H hj.1.1
              have h3 : (n : ℝ) ≤ (j : ℝ) ^ 2 := by
                have := Nat.sqrt_lt.1 (not_le.1 hj.2)
                rw [sq]; exact_mod_cast this.le
              have h4 := lg_mono (by linarith) h3
              rw [lg_pow] at h4; push_cast at h4
              rw [u, ← inv_pow]
              have h5 := X.H_pos hj.1.1
              refine pow_le_pow_left₀ (by positivity) ?_ _
              rw [inv_le_comm₀ h5 (by positivity), inv_div, div_le_iff₀ (by norm_num)]
              linarith
          _ ≤ ∑ j ∈ Icc 1 n, (12 / lg n) ^ X.d :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
          _ = _ := by simp
    have h2 : √(n : ℝ) * √n = n := Real.mul_self_sqrt (by linarith)
    have h3 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
    refine le_of_mul_le_mul_right (a := (n : ℝ)) ?_ (by linarith)
    refine h1.trans (le_of_eq ?_)
    rw [add_mul, mul_comm (n : ℝ)]
    congr 1
    rw [div_mul_eq_mul_div, one_mul, eq_div_iff h3.ne', h2]
  have h6 : X.rt (1 / √n) ≤ 6 / lg n := by
    have h1 : X.rt (1 / √n) ≤ (1 / √(n : ℝ)) ^ ((1 : ℝ) / 2) := by
      apply Real.rpow_le_rpow_of_exponent_ge (by positivity)
      · rw [div_le_one (by positivity)]; exact Real.one_le_sqrt.2 (by linarith)
      · rcases X.hd with h | h <;> rw [h] <;> norm_num
    refine h1.trans ?_
    have h2 : (1 / √(n : ℝ)) ^ ((1 : ℝ) / 2) = ((n : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
      rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow (by positivity), ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h2]
    have h3 := lg_le_log (x := n) (by linarith)
    have h4 := Real.log_le_rpow_div (x := n) (by linarith) (show (0 : ℝ) < 1 / 4 by norm_num)
    have h5 : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := by positivity
    rw [inv_le_comm₀ h5 (by positivity), inv_div, div_le_iff₀ (by norm_num)]
    linarith
  calc X.rt (X.v n) ≤ X.rt (1 / √n + (12 / lg n) ^ X.d) := X.rt_mono (X.v_nonneg n) hv
    _ ≤ X.rt (1 / √n) + X.rt ((12 / lg n) ^ X.d) := X.rt_add (by positivity) (by positivity)
    _ ≤ 6 / lg n + 12 / lg n := by rw [X.rt_pow (by positivity)]; gcongr
    _ = _ := by ring

theorem D_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ X.D n :=
  mul_nonneg (lg_nonneg (by exact_mod_cast hn)) (X.rt_nonneg (X.F_nonneg hn))

theorem D_le_v {n : ℕ} (hn : 1 ≤ n) : X.D n ≤ lg n * X.rt (X.v n) :=
  mul_le_mul_of_nonneg_left (X.rt_mono (X.F_nonneg hn) (X.up hn))
    (lg_nonneg (by exact_mod_cast hn))

theorem D_le {n : ℕ} (hn : 1 ≤ n) : X.D n ≤ 18 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    simp [D, lg]
  · have h1 := X.D_le_v hn
    have h2 := X.rt_v_le h
    have h3 : 0 < lg n := lg_pos (by exact_mod_cast h)
    calc _ ≤ _ := h1
      _ ≤ lg n * (18 / lg n) := by gcongr
      _ = 18 := by field_simp

theorem W_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ X.W n :=
  div_nonneg (lg_nonneg (by exact_mod_cast hn)) (X.H_pos hn).le

theorem W_le_D {n : ℕ} (hn : 1 ≤ n) : X.W n ≤ X.D n := by
  have h := X.rt_diff_nonneg hn
  rw [W, D, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by linarith) (lg_nonneg (by exact_mod_cast hn))

theorem W_ge {n : ℕ} (hn : 2 ≤ n) : 1 / 9 ≤ X.W n := by
  have h1 := X.H_le_lg hn
  have h2 : 1 ≤ lg n := by
    rw [← lg_two]; exact lg_mono (by norm_num) (by exact_mod_cast hn)
  rw [W, le_div_iff₀ (X.H_pos (by omega))]
  linarith

theorem e_le {k : ℕ} (hk : 1 ≤ k) : X.e k ≤ 3 := by
  rw [e, div_le_iff₀ (by exact_mod_cast hk)]; exact X.T_le hk

theorem e_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ X.e k :=
  div_nonneg (lg_nonneg (by exact_mod_cast X.T_pos hk)) (by positivity)

theorem bd_D : Bd atTop X.D := ⟨18, (eventually_ge_atTop 1).mono fun n hn => by
  rw [abs_of_nonneg (X.D_nonneg hn)]; exact X.D_le hn⟩

theorem bd_W : Bd atTop X.W := ⟨18, (eventually_ge_atTop 1).mono fun n hn => by
  rw [abs_of_nonneg (X.W_nonneg hn)]; exact (X.W_le_D hn).trans (X.D_le hn)⟩

theorem bd_e : Bd atTop X.e := ⟨3, (eventually_ge_atTop 1).mono fun n hn => by
  rw [abs_of_nonneg (X.e_nonneg hn)]; exact X.e_le hn⟩

/-! ### The endpoint identities -/

theorem ceil_tendsto : Tendsto (fun n => ⌈X.H n⌉₊) atTop atTop :=
  tendsto_nat_ceil_atTop.comp X.H_tendsto

theorem limsup_W_le_e : limsup X.W atTop ≤ limsup X.e atTop := by
  refine limsup_le_limsup_of X.bd_W X.bd_e fun c hc ε hε => ?_
  have h1 : Tendsto (fun n => (⌈X.H n⌉₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp X.ceil_tendsto
  filter_upwards [X.ceil_tendsto.eventually hc, h1.eventually_gt_atTop (1 + 3 / ε),
    eventually_ge_atTop 1] with n h2 h3 hn
  have h4 := X.ceil_pos hn
  set j := ⌈X.H n⌉₊ with hj
  have h5 : (j : ℝ) - 1 < X.H n := by linarith [Nat.ceil_lt_add_one (X.H_pos hn).le]
  have h6 := lg_mono (by exact_mod_cast hn) (show (n : ℝ) ≤ X.T j by exact_mod_cast X.le_T_ceil hn)
  have h7 : lg (X.T j) = X.e j * j := by rw [e, div_mul_cancel₀]; positivity
  have h8 := X.e_le h4
  have h9 := X.e_nonneg h4
  have h10 : 3 / ε < j - 1 := by linarith
  rw [div_lt_iff₀ hε] at h10
  have hj1 : 0 < (j : ℝ) - 1 := by have : 0 < 3 / ε := by positivity
                                   linarith
  rw [W, div_le_iff₀ (X.H_pos hn)]
  have hc0 : 0 < c + ε := by linarith
  calc lg n ≤ X.e j * (j - 1) + X.e j := by linarith
    _ ≤ c * (j - 1) + ε * (j - 1) := by nlinarith
    _ = (c + ε) * (j - 1) := by ring
    _ ≤ _ := by gcongr

theorem limsup_e_le_W : limsup X.e atTop ≤ limsup X.W atTop := by
  refine limsup_le_limsup_of X.bd_e X.bd_W fun c hc ε hε => ?_
  filter_upwards [X.T_tendsto.eventually hc, eventually_ge_atTop 1] with k h1 hk
  have h2 := X.T_pos hk
  have h3 := (X.thr h2 hk).2 le_rfl
  have h4 : X.e k ≤ X.W (X.T k) :=
    div_le_div_of_nonneg_left (lg_nonneg (by exact_mod_cast h2)) (X.H_pos h2) h3
  linarith

theorem liminf_e_le_W : liminf X.e atTop ≤ liminf X.W atTop := by
  refine liminf_le_liminf_of X.bd_e X.bd_W fun c hc ε hε => ?_
  have h1 : Tendsto (fun n => (⌈X.H n⌉₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp X.ceil_tendsto
  filter_upwards [(tendsto_sub_atTop_nat 1).comp X.ceil_tendsto |>.eventually hc,
    h1.eventually_gt_atTop (2 + 3 / ε), eventually_ge_atTop 1] with n h2 h3 hn
  simp only [Function.comp] at h2
  set j := ⌈X.H n⌉₊ with hj
  have h30 : 0 < 3 / ε := by positivity
  have h4 : 2 < j := by exact_mod_cast (show (2 : ℝ) < j by linarith)
  have e1 : ((j - 1 : ℕ) : ℝ) = j - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have h5 : ((j - 1 : ℕ) : ℝ) < X.H n := by
    rw [e1]; linarith [Nat.ceil_lt_add_one (X.H_pos hn).le]
  have h6 := X.T_lt hn (by omega) h5
  have h7 := lg_mono (by exact_mod_cast X.T_pos (k := j - 1) (by omega))
    (show (X.T (j - 1) : ℝ) ≤ n by exact_mod_cast h6.le)
  have h8 : lg (X.T (j - 1)) = X.e (j - 1) * (j - 1) := by
    rw [e, e1, div_mul_cancel₀]; have : (2 : ℝ) < j := by exact_mod_cast h4
    linarith
  have h9 := X.e_le (k := j - 1) (by omega)
  have h10 : 3 / ε < j := by linarith
  rw [div_lt_iff₀ hε] at h10
  have h11 := Nat.le_ceil (X.H n)
  rw [W, le_div_iff₀ (X.H_pos hn)]
  rcases le_or_gt (c - ε) 0 with h0 | h0
  · exact (mul_nonpos_of_nonpos_of_nonneg h0 (X.H_pos hn).le).trans
      (lg_nonneg (by exact_mod_cast hn))
  · have hj2 : (2 : ℝ) < j := by exact_mod_cast h4
    calc (c - ε) * X.H n ≤ (c - ε) * j := by gcongr
      _ ≤ X.e (j - 1) * (j - 1) := by nlinarith
      _ ≤ _ := by rw [← h8]; exact h7

/-- At orders well beyond a threshold the averaged obstruction is small. -/
theorem liminf_D_le_e : liminf X.D atTop ≤ liminf X.e atTop := by
  refine liminf_le_liminf_of X.bd_D X.bd_e fun c hc ε hε => ?_
  have ht : Tendsto (fun k => k ^ 4 * X.T k) atTop atTop :=
    tendsto_atTop_mono' _ ((eventually_ge_atTop 1).mono fun k hk =>
      Nat.le_mul_of_pos_left _ (by positivity)) X.T_tendsto
  have h0 : Tendsto (fun k : ℕ => (3 : ℝ) / k + 8 * (lg k / k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (3 : ℝ) / k) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 3
    have h2 : Tendsto (fun x : ℝ => lg x / x) atTop (𝓝 0) := by
      have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul (1 / Real.log 2)
      simp only [mul_zero] at this
      refine this.congr fun x => ?_
      simp only [lg_eq, id]; ring
    simpa using h1.add ((h2.comp tendsto_natCast_atTop_atTop).const_mul 8)
  filter_upwards [ht.eventually hc, h0.eventually (gt_mem_nhds hε), eventually_ge_atTop 1]
    with k h1 h2 hk
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hT := X.T_pos hk
  have hT0 : (1 : ℝ) ≤ X.T k := by exact_mod_cast hT
  set n := k ^ 4 * X.T k with hn
  have hTn : X.T k ≤ n := Nat.le_mul_of_pos_left _ (by positivity)
  have hn1 : 1 ≤ n := hT.trans hTn
  have hn0 : (n : ℝ) = k ^ 4 * X.T k := by rw [hn]; push_cast; ring
  have hv : X.v n ≤ (1 / (k : ℝ) ^ 4) + (1 / (k : ℝ)) ^ X.d := by
    refine le_of_mul_le_mul_right (a := (n : ℝ)) ?_ (by positivity)
    rw [X.v_mul hn1, ← sum_filter_add_sum_filter_not (Icc 1 n) (fun j => j ≤ X.T k), add_mul]
    apply add_le_add
    · calc _ ≤ ∑ j ∈ (Icc 1 n).filter (fun j => j ≤ X.T k), (1 : ℝ) :=
            sum_le_sum fun j hj => X.u_le_one (by simp at hj; omega)
        _ ≤ ∑ j ∈ Icc 1 (X.T k), (1 : ℝ) := by
            refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by norm_num
            intro j; simp; omega
        _ = X.T k := by simp
        _ = _ := by rw [hn0]; field_simp
    · calc _ ≤ ∑ j ∈ (Icc 1 n).filter (fun j => ¬ j ≤ X.T k), (1 / (k : ℝ)) ^ X.d := by
            refine sum_le_sum fun j hj => ?_
            simp only [mem_filter, mem_Icc] at hj
            have h3 : (k : ℝ) < X.H j := by
              by_contra hc; exact hj.2 ((X.thr hj.1.1 hk).1 (not_lt.1 hc))
            rw [u, ← inv_pow, one_div]
            exact pow_le_pow_left₀ (inv_nonneg.2 (X.H_pos hj.1.1).le)
              (inv_anti₀ (by positivity) h3.le) _
        _ ≤ ∑ j ∈ Icc 1 n, (1 / (k : ℝ)) ^ X.d :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = _ := by simp [mul_comm]
  have hrt : X.rt (X.v n) ≤ 1 / k ^ 2 + 1 / k := by
    refine (X.rt_mono (X.v_nonneg n) hv).trans ((X.rt_add (by positivity) (by positivity)).trans ?_)
    rw [X.rt_pow (by positivity)]
    gcongr
    rcases X.hd with h | h
    · rw [rt, h]; simp only [Nat.cast_one, div_one, Real.rpow_one]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hk0 (by norm_num))
    · have : (1 : ℝ) / k ^ 4 = (1 / k ^ 2) ^ X.d := by rw [h]; field_simp
      rw [this, X.rt_pow (by positivity)]
  have hD := X.D_le_v hn1
  have hlg : lg n = lg (X.T k) + 4 * lg k := by
    rw [hn0, lg_mul (by positivity) (by positivity), lg_pow]; push_cast; ring
  have hlk := lg_nonneg hk0
  have hTk := X.T_le hk
  have hTk0 := lg_nonneg hT0
  have h3 : X.D n ≤ X.e k + (3 / k + 8 * (lg k / k)) := by
    calc X.D n ≤ lg n * X.rt (X.v n) := hD
      _ ≤ (lg (X.T k) + 4 * lg k) * (1 / k ^ 2 + 1 / k) := by rw [hlg]; gcongr
      _ = X.e k + lg (X.T k) / k ^ 2 + 4 * (lg k / k) + 4 * (lg k / k) * (1 / k) := by
          rw [e]; field_simp; ring
      _ ≤ X.e k + (3 * k) / k ^ 2 + 4 * (lg k / k) + 4 * (lg k / k) * 1 := by
          gcongr; rw [div_le_one (by positivity)]; exact hk0
      _ = _ := by field_simp; ring
  linarith

theorem limsup_D_le_W : limsup X.D atTop ≤ limsup X.W atTop := by
  refine limsup_le_limsup_of X.bd_D X.bd_W fun c hc ε hε => ?_
  -- the running order `⌊n / (log n)^4⌋`
  have hsmall : Tendsto (fun x : ℝ => lg x ^ 4 / x ^ ((1 : ℝ) / 2)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
    have := h.const_mul (1 / Real.log 2 ^ 4)
    simp only [mul_zero] at this
    refine this.congr fun x => ?_
    simp only [lg_eq]
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have hsmall' : ∀ᶠ n : ℕ in atTop, lg n ^ 4 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) / 2 := by
    filter_upwards [(hsmall.comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)), eventually_ge_atTop 1] with n h1 h2
    simp only [Function.comp] at h1
    rw [div_lt_iff₀ (by positivity)] at h1; linarith
  let m : ℕ → ℕ := fun n => ⌊(n : ℝ) / lg n ^ 4⌋₊
  have hm1 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ((1 : ℝ) / 2) ≤ m n := by
    filter_upwards [hsmall', eventually_ge_atTop 2] with n h1 h2
    have hn : (2 : ℝ) ≤ n := by exact_mod_cast h2
    have hl : 0 < lg n := lg_pos (by linarith)
    have hs : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = n := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have hs1 : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
    have h3 : 2 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ n / lg n ^ 4 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have h4 := Nat.lt_floor_add_one ((n : ℝ) / lg n ^ 4)
    simp only [m]; linarith
  have hmt : Tendsto m atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    exact tendsto_atTop_mono' _ hm1 ((tendsto_rpow_atTop (by norm_num)).comp
      tendsto_natCast_atTop_atTop)
  have hll : Tendsto (fun n : ℕ => 1 / lg n + 36 * (8 * (Real.log (lg n) / lg n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => 1 / x + 36 * (8 * (Real.log x / x))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id |>.add
        ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 8).const_mul 36)
    exact h1.comp tendsto_lg_nat
  filter_upwards [hmt.eventually hc, hm1, hmt.eventually_ge_atTop 2, eventually_ge_atTop 4,
    hll.eventually (gt_mem_nhds hε), (Real.tendsto_log_atTop.comp tendsto_lg_nat).eventually_ge_atTop 1]
    with n h1 h2 h3 h4 h5 h6
  have hn : (4 : ℝ) ≤ n := by exact_mod_cast h4
  have hl : 1 ≤ lg n := by rw [← lg_two]; exact lg_mono (by norm_num) (by linarith)
  have hm0 : (2 : ℝ) ≤ m n := by exact_mod_cast h3
  have hmle : (m n : ℝ) ≤ n / lg n ^ 4 := Nat.floor_le (by positivity)
  have hmn : m n ≤ n := by
    have : (m n : ℝ) ≤ n := hmle.trans (div_le_self (by linarith) (one_le_pow₀ hl))
    exact_mod_cast this
  have hv : X.v n ≤ (1 / lg n ^ 2) ^ 2 + X.u (m n) := by
    refine le_of_mul_le_mul_right (a := (n : ℝ)) ?_ (by linarith)
    rw [X.v_mul (by omega), ← sum_filter_add_sum_filter_not (Icc 1 n) (fun j => j ≤ m n), add_mul]
    apply add_le_add
    · calc _ ≤ ∑ j ∈ (Icc 1 n).filter (fun j => j ≤ m n), (1 : ℝ) :=
            sum_le_sum fun j hj => X.u_le_one (by simp at hj; omega)
        _ ≤ ∑ j ∈ Icc 1 (m n), (1 : ℝ) := by
            refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by norm_num
            intro j; simp; omega
        _ = m n := by simp
        _ ≤ _ := hmle
        _ = _ := by ring
    · calc _ ≤ ∑ j ∈ (Icc 1 n).filter (fun j => ¬ j ≤ m n), X.u (m n) := by
            refine sum_le_sum fun j hj => ?_
            simp only [mem_filter, mem_Icc] at hj
            exact X.u_anti (by omega) (by omega)
        _ ≤ ∑ j ∈ Icc 1 n, X.u (m n) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (X.u_pos (by omega)).le
        _ = _ := by simp [mul_comm]
  have hrt : X.rt (X.v n) ≤ 1 / lg n ^ 2 + (X.H (m n))⁻¹ := by
    refine (X.rt_mono (X.v_nonneg n) hv).trans ((X.rt_add (by positivity)
      (X.u_pos (by omega)).le).trans ?_)
    rw [X.rt_u (by omega)]
    gcongr
    rcases X.hd with h | h
    · rw [rt, h]; simp only [Nat.cast_one, div_one, Real.rpow_one]
      have : 1 / lg n ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ hl
      have h0 : 0 ≤ 1 / lg n ^ 2 := by positivity
      nlinarith
    · have := X.rt_pow (x := 1 / lg n ^ 2) (by positivity)
      rw [h] at this; exact this.le
  have hmpos := X.H_pos (n := m n) (by omega)
  -- compare `log n` with `log m`
  have hlogm : lg n ≤ lg (m n) + 8 * Real.log (lg n) := by
    have h7 : (n : ℝ) / lg n ^ 4 ≤ 2 * m n := by
      have := Nat.lt_floor_add_one ((n : ℝ) / lg n ^ 4)
      simp only [m] at hm0 ⊢; linarith
    have h8 := lg_mono (by positivity) h7
    rw [lg_div (by linarith) (by positivity), lg_pow, lg_mul (by norm_num) (by linarith), lg_two] at h8
    have h9 := lg_le_log hl
    simp only [Function.comp] at h6
    push_cast at h8
    linarith
  have hW := X.W_le_D (n := m n) (by omega)
  have hW' := hW.trans (X.D_le (by omega))
  have hW0 := X.W_nonneg (n := m n) (by omega)
  have hWH : (X.H (m n))⁻¹ * lg (m n) = X.W (m n) := by rw [W]; ring
  have hlm : lg n / 2 ≤ lg (m n) := by
    have := lg_mono (by positivity) h2
    rw [lg_rpow (by linarith)] at this; linarith
  have hH : (X.H (m n))⁻¹ ≤ 36 / lg n := by
    have h10 : 0 < lg (m n) := lg_pos (by linarith)
    have : (X.H (m n))⁻¹ = X.W (m n) / lg (m n) := by rw [← hWH]; field_simp
    rw [this, div_le_div_iff₀ h10 (by linarith)]
    nlinarith
  have hll0 : 0 ≤ Real.log (lg n) := Real.log_nonneg hl
  have hHi : 0 < (X.H (m n))⁻¹ := inv_pos.2 hmpos
  calc X.D n ≤ lg n * X.rt (X.v n) := X.D_le_v (by omega)
    _ ≤ lg n * (1 / lg n ^ 2 + (X.H (m n))⁻¹) := by gcongr
    _ = 1 / lg n + (X.H (m n))⁻¹ * lg n := by field_simp
    _ ≤ 1 / lg n + (X.H (m n))⁻¹ * (lg (m n) + 8 * Real.log (lg n)) := by gcongr
    _ = 1 / lg n + X.W (m n) + (X.H (m n))⁻¹ * (8 * Real.log (lg n)) := by rw [← hWH]; ring
    _ ≤ 1 / lg n + X.W (m n) + 36 / lg n * (8 * Real.log (lg n)) := by gcongr
    _ = X.W (m n) + (1 / lg n + 36 * (8 * (Real.log (lg n) / lg n))) := by ring
    _ ≤ c + ε := by linarith

theorem limsup_W_le_D : limsup X.W atTop ≤ limsup X.D atTop :=
  limsup_le_limsup_of X.bd_W X.bd_D fun c hc ε hε => by
    filter_upwards [hc, eventually_ge_atTop 1] with n h hn; linarith [X.W_le_D hn]

theorem liminf_W_le_D : liminf X.W atTop ≤ liminf X.D atTop :=
  liminf_le_liminf_of X.bd_W X.bd_D fun c hc ε hε => by
    filter_upwards [hc, eventually_ge_atTop 1] with n h hn; linarith [X.W_le_D hn]

/-- The upper endpoint: cover, obstruction and threshold have the same upper exponent. -/
theorem limsup_D : limsup X.D atTop = limsup X.e atTop :=
  le_antisymm (X.limsup_D_le_W.trans X.limsup_W_le_e) (X.limsup_e_le_W.trans X.limsup_W_le_D)

/-- The lower endpoint. -/
theorem liminf_D : liminf X.D atTop = liminf X.e atTop :=
  le_antisymm X.liminf_D_le_e (X.liminf_e_le_W.trans X.liminf_W_le_D)

theorem liminf_W : liminf X.W atTop = liminf X.e atTop :=
  le_antisymm (X.liminf_W_le_D.trans X.liminf_D_le_e) X.liminf_e_le_W

theorem liminf_e_pos : 1 / 9 ≤ liminf X.e atTop := by
  rw [← X.liminf_W]
  exact X.bd_W.le_liminf ((eventually_ge_atTop 2).mono fun n hn => X.W_ge hn)

/-- The normalized cover and the normalized inverse threshold agree up to any fixed tolerance
outside a set of logarithmic density zero. -/
theorem density {δ : ℝ} (hδ : 0 < δ) : LogDensityZero {n | δ < |X.D n - X.W n|} := by
  refine logDensityZero_of fun ε hε => ?_
  -- choose a fixed cutoff `N` with small tail
  obtain ⟨N, hN, hN2⟩ := ((tendsto_lg_nat.eventually_gt_atTop (54 / (δ * ε))).and
    (eventually_ge_atTop 2)).exists
  refine ⟨∑ n ∈ Icc 1 N, (1 : ℝ) / n, ?_⟩
  filter_upwards [eventually_ge_atTop N] with M hM _
  have hlN : 0 < lg N := lg_pos (by exact_mod_cast (by omega : 1 < N))
  have hlM : 0 < lg M := lg_pos (by exact_mod_cast (by omega : 1 < M))
  rw [← sum_filter_add_sum_filter_not ((Icc 1 M).filter _) (fun j => j ≤ N)]
  apply add_le_add
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro n; simp; omega
  · calc _ ≤ ∑ n ∈ Ioc N M, lg M / δ * ((X.rt (X.F n / n) - (X.H n)⁻¹) / n) := by
          refine le_trans (sum_le_sum fun n hn => ?_) (sum_le_sum_of_subset_of_nonneg
            (s := ((Icc 1 M).filter (· ∈ {n | δ < |X.D n - X.W n|})).filter (fun j => ¬ j ≤ N))
            (by intro n; simp; omega) fun n hn _ => ?_)
          · simp only [mem_filter, mem_Icc] at hn
            have hn1 : 1 ≤ n := hn.1.1.1
            have h1 : X.D n - X.W n = lg n * (X.rt (X.F n / n) - (X.H n)⁻¹) := by
              rw [D, W]; ring
            have h2 := X.rt_diff_nonneg hn1
            have h3 := lg_mono (by exact_mod_cast hn1) (show (n : ℝ) ≤ M by exact_mod_cast hn.1.1.2)
            have h4 : 0 ≤ lg n := lg_nonneg (by exact_mod_cast hn1)
            have h5 := hn.1.2
            rw [h1, abs_of_nonneg (by positivity)] at h5
            rw [← mul_div_assoc]
            gcongr
            rw [div_mul_eq_mul_div, le_div_iff₀ hδ, one_mul]
            exact h5.le.trans (by gcongr)
          · have := X.rt_diff_nonneg (n := n) (by simp at hn; omega)
            positivity
      _ ≤ lg M / δ * (3 * X.rt (X.v N)) := by
          rw [← mul_sum]; gcongr; exact X.tail_finite (by omega) hM
      _ ≤ lg M / δ * (3 * (18 / lg N)) := by gcongr; exact X.rt_v_le hN2
      _ = (54 / (δ * lg N)) * lg M := by ring
      _ ≤ ε * lg M := by
          gcongr
          rw [div_lt_iff₀ (by positivity)] at hN
          rw [div_le_iff₀ (by positivity)]; linarith

end Row

end Erdos77RamseyLimit
