import Conjectures.BBKQProductMonotonicity.OuterRight
import Conjectures.BBKQProductMonotonicity.OuterGrid

/-!
# The outer arc for a range of `n s`

This module turns the bounds for the outer arc into inequalities between rational numbers. The data
are in the modules `OuterData`.
-/

namespace BBKQProductMonotonicity

open Real Finset

theorem log_le_of_sum {x r : ℝ} (hx : 0 < x) (hr : 0 ≤ r)
    (h : x ≤ ∑ k ∈ range 14, r ^ k / k.factorial) : log x ≤ r := by
  rw [log_le_iff_le_exp hx]
  exact h.trans (sum_le_exp_of_nonneg hr 14)

theorem le_log_of_sum {x r : ℝ} (hx : 0 < x) (hr : 0 ≤ r) (hr' : r ≤ 4)
    (h : ((∑ k ∈ range 10, (r / 4) ^ k / k.factorial) + (r / 4) ^ 10 * (10 + 1) /
      ((10 : ℕ).factorial * 10)) ^ 4 ≤ x) : r ≤ log x := by
  rw [le_log_iff_exp_le hx]
  refine le_trans ?_ h
  have e : exp r = exp (r / 4) ^ 4 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [e]
  refine pow_le_pow_left₀ (exp_pos _).le ?_ 4
  have := exp_bound' (show 0 ≤ r / 4 by positivity) (by linarith) (n := 10) (by norm_num)
  exact_mod_cast this

/-- `v Lc v` on an interval, by the tangent of `-v log v` at `a`. -/
theorem mul_Lc_le {v v1 v2 a k V : ℝ} (ha : 0 < a) (hk : -log a ≤ k) (hv1 : 0 < v1) (h1 : v1 ≤ v)
    (h2 : v ≤ v2) (hV1 : v1 * (k - 1) + a + v1 ^ 3 / 3 ≤ V)
    (hV2 : v2 * (k - 1) + a + v2 ^ 3 / 3 ≤ V) : v * Lc v ≤ V := by
  have hv : 0 < v := hv1.trans_le h1
  have h3 := mul_le_mul_of_nonneg_left (Lc_le hv) hv.le
  have h4 : -(v * log v) ≤ v * (k - 1) + a := by
    have h5 := log_le_sub_one_of_pos (show 0 < a / v by positivity)
    rw [log_div ha.ne' hv.ne'] at h5
    have h6 : v * (a / v) = a := by field_simp
    have h7 := mul_le_mul_of_nonneg_left h5 hv.le
    have h8 := mul_le_mul_of_nonneg_left hk hv.le
    linarith
  have h9 : v * (k - 1) + a + v ^ 3 / 3 ≤ V := by
    rcases (h1.trans h2).eq_or_lt with h | h
    · have : v = v1 := le_antisymm (h ▸ h2) h1
      rw [this]; exact hV1
    · have h10 : 0 ≤ (v - v1) * (v2 - v) * (v + v1 + v2) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have h11 := mul_le_mul_of_nonneg_left hV1 (sub_nonneg.2 h2)
      have h12 := mul_le_mul_of_nonneg_left hV2 (sub_nonneg.2 h1)
      refine le_of_mul_le_mul_left ?_ (sub_pos.2 h)
      nlinarith
  linarith

theorem log_constants : log 3 ≤ 1.0987 ∧ log 0.943 ≤ -0.0586 ∧ -log 2.5 ≤ -0.9162 ∧
    log 0.3142 ≤ -1.1576 ∧ log 0.0786 ≤ -2.5433 ∧ 2 * log (0.3142 / 0.25) ≤ 0.458 ∧
    2 * log (0.3142 / 0.12) ≤ 1.9256 ∧ log 2 ≤ 0.6932 ∧ log 4 ≤ 1.3864 ∧
    log (1 / 0.12) ≤ 2.1204 := by
  have inv : ∀ x : ℝ, log x = -log (1 / x) := fun x => by rw [one_div, log_inv, neg_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine log_le_of_sum (by norm_num) (by norm_num) ?_
    norm_num [sum_range_succ, Nat.factorial]
  · rw [inv, neg_le_neg_iff]
    refine le_log_of_sum (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [sum_range_succ, Nat.factorial]
  · rw [neg_le_neg_iff]
    refine le_log_of_sum (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [sum_range_succ, Nat.factorial]
  · rw [inv, neg_le_neg_iff]
    refine le_log_of_sum (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [sum_range_succ, Nat.factorial]
  · rw [inv, neg_le_neg_iff]
    refine le_log_of_sum (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [sum_range_succ, Nat.factorial]
  · have : log (0.3142 / 0.25) ≤ 0.229 := log_le_of_sum (by norm_num) (by norm_num) (by
      norm_num [sum_range_succ, Nat.factorial])
    linarith
  · have : log (0.3142 / 0.12) ≤ 0.9628 := log_le_of_sum (by norm_num) (by norm_num) (by
      norm_num [sum_range_succ, Nat.factorial])
    linarith
  · refine log_le_of_sum (by norm_num) (by norm_num) ?_
    norm_num [sum_range_succ, Nat.factorial]
  · refine log_le_of_sum (by norm_num) (by norm_num) ?_
    norm_num [sum_range_succ, Nat.factorial]
  · refine log_le_of_sum (by norm_num) (by norm_num) ?_
    norm_num [sum_range_succ, Nat.factorial]

/-- The bound for the outer arcs for `t ≤ n θ`, for a given `n` and `s`. -/
def OuterBound (n : ℕ) (P c e t s : ℝ) : Prop :=
  (∀ θ, t ≤ n * θ → θ ≤ π / 2 →
    c * n + 1 / 2 * log n + e + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i)) ∧
  ∀ δ, 0 < δ → δ ≤ π / 2 →
    c * n + 1 / 2 * log n + e + room n P s δ ≤ ∑ i ∈ range n, ell s (π - δ) (zz i)

theorem log_mul_const {x P : ℝ} (hx : 0 < x) (hP : 0 < P) :
    log (x * P) = -log (1 / x) + log P := by
  rw [log_mul hx.ne' hP.ne', one_div, log_inv, neg_neg]

/-- The left arc. -/
theorem cell_left {n0 P c e T k0 k1 k2 kT kT' D d1 : ℝ} (h36 : 36 ≤ n0)
    (hP : 0 < P) (hP' : P ≤ 1) (hT : 6 ≤ T) (hk0 : log n0 ≤ k0) (hk1 : k1 ≤ -log P)
    (hk2 : -log P ≤ k2)
    (hkT1 : 2.606 - k1 ≤ log (2 * T)) (hkT2 : log (2 * T) ≤ kT) (hkT' : log (0.6 * T) ≤ kT')
    (hd1 : d1 ≤ 1 / 2 * (1 + P ^ 2 / 12) + k1 * (1 / 2 - 1 / (4 * T)) - c - (1.006 + kT) / (4 * T))
    (hD : D ≤ 1 / 2 * (1 + k1 + P ^ 2 / 12) - c)
    (h1 : 1.5 ≤ d1 * n0) (h1' : 1.5 * k0 + 0.4 + e + 2 * (kT' + k2) ≤ d1 * n0)
    (h2 : 5 ≤ D * n0) (h2' : 4.5 * k0 + 0.41 + e + 2 * (-0.0586 + k2) - 0.9162 + k2 ≤ D * n0)
    {n : ℕ} {s θ : ℝ} (hn : n0 ≤ n) (hs : 0 < s) (hs' : n * s ≤ P) (h : T ≤ n * θ)
    (h' : θ ≤ π / 2) :
    c * n + 1 / 2 * log n + e + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  obtain ⟨l3, l943, l25, -⟩ := log_constants
  have hT0 : 0 < T := by linarith
  rcases le_total θ 0.325 with hθ | hθ
  · have e1 : log (2 * T / P) = log (2 * T) - log P := log_div (by positivity) hP.ne'
    have e2 : log (0.6 * T / P) = log (0.6 * T) - log P := log_div (by positivity) hP.ne'
    refine outer_left_small h36 hn hP hP' hT (by rw [e1]; linarith only [hkT1, hk1]) (d := d1) ?_ h1
      (by rw [e2]; linarith only [hk0, hkT', hk2, h1']) hs hs' h hθ
    have h8 : 0 ≤ 1 / 2 - 1 / (4 * T) := by
      have : 1 / (4 * T) ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hT])
      linarith only [this]
    have h9 := mul_le_mul_of_nonneg_right hk1 h8
    have h10 : (1.006 + log (2 * T / P)) / (4 * T) ≤
        (1.006 + kT) / (4 * T) + -log P * (1 / (4 * T)) := by
      rw [e1, ← mul_div_assoc, mul_one, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [hkT2]) (by positivity)
    linarith only [h9, h10, hd1]
  · have e3 : log (0.943 / P) = log 0.943 - log P := log_div (by positivity) hP.ne'
    have e4 : log (2.5 * P) = log 2.5 + log P := log_mul (by positivity) hP.ne'
    exact outer_left_big (d := D) h36 hn hP hP' (by linarith only [hD, hk1]) (by linarith only [h2])
      (by rw [e3, e4]; linarith only [h2', hk0, hk2, l943, l25]) hs hs' hθ h'

/-- The pieces for the right arc. -/
theorem cell_mid {n0 P c e k0 k1 k2 D V1 V2 V3 a1 k3 : ℝ}
    (hP : 0 < P) (hk0 : log n0 ≤ k0) (hk1 : k1 ≤ -log P) (hk2 : -log P ≤ k2)
    (hD : D ≤ 1 / 2 * (1 + k1 + P ^ 2 / 12) - c)
    (ha1 : 0 < a1) (ha1' : -log a1 ≤ k3)
    (hV1 : 0.5 * P * (k3 - 1) + a1 + (0.5 * P) ^ 3 / 3 ≤ V1)
    (hV1' : 1.0417 * P * (k3 - 1) + a1 + (1.0417 * P) ^ 3 / 3 ≤ V1)
    (hV2 : 0.25 * P * (k2 + 0.6932 - 1) + 0.5 * P + (0.25 * P) ^ 3 / 3 ≤ V2)
    (hV2' : 0.5 * P * (k2 + 0.6932) + (0.5 * P) ^ 3 / 3 ≤ V2)
    (hV3 : 0.12 * P * (k2 + 1.3864 - 1) + 0.25 * P + (0.12 * P) ^ 3 / 3 ≤ V3)
    (hV3' : 0.25 * P * (k2 + 1.3864) + (0.25 * P) ^ 3 / 3 ≤ V3)
    (h4 : 1.5 ≤ (D - 0.1628 * V1 / P) * n0)
    (h4' : 1.5 * k0 + 0.4 + e + (1.0987 + k2) + 1.907 * (k2 + 0.6932 + (0.5 * P) ^ 2 / 3) ≤
      (D - 0.1628 * V1 / P) * n0)
    (h5 : 1.5 ≤ (D - 0.1628 * V2 / P) * n0)
    (h5' : 1.5 * k0 + 0.4 + e + (1.0987 + k2) + 1.907 * (k2 + 1.3864 + (0.25 * P) ^ 2 / 3) + 0.458 ≤
      (D - 0.1628 * V2 / P) * n0)
    (h6 : 1.5 ≤ (D - 0.1628 * V3 / P) * n0)
    (h6' : 1.5 * k0 + 0.4 + e + (1.0987 + k2) + 1.907 * (k2 + 2.1204 + (0.12 * P) ^ 2 / 3) +
      1.9256 ≤ (D - 0.1628 * V3 / P) * n0)
    {v : ℝ} (hv : 0.12 * P ≤ v) (hv' : v ≤ 1.0417 * P) : RightPiece n0 P c e v := by
  obtain ⟨l3, l943, l25, l31, l07, r2, r3, l2, l4, l8⟩ := log_constants
  have e5 : log (3 / P) = log 3 - log P := log_div (by positivity) hP.ne'
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hLc : ∀ x : ℝ, 0 < x → x * P ≤ v → Lc v ≤ log (1 / x) - log P + (x * P) ^ 2 / 3 := by
    intro x hx hxv
    have h8 := (Lc_anti (by positivity) hxv).trans (Lc_le (by positivity))
    rw [log_mul_const hx hP] at h8
    linarith only [h8]
  have hlog : ∀ x : ℝ, 0 < x → x * P ≤ v → log (0.3142 * P / v) ≤ log (0.3142 / x) := by
    intro x hx hxv
    refine log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ hv0 hx]
    nlinarith only [hxv]
  have i2 : log (1 / 0.5) ≤ 0.6932 := by norm_num at l2 ⊢; exact l2
  have i4 : log (1 / 0.25) ≤ 1.3864 := by norm_num at l4 ⊢; exact l4
  rcases le_total (0.5 * P) v with g1 | g1
  · refine ⟨V1, k2 + 0.6932 + (0.5 * P) ^ 2 / 3, 0, D - 0.1628 * V1 / P,
      mul_Lc_le ha1 ha1' (by positivity) g1 hv' hV1 hV1', ?_, le_rfl, ?_,
      by linarith only [hD, hk1], h4, ?_⟩
    · linarith only [hLc 0.5 (by norm_num) g1, i2, hk2]
    · have g2 := hlog 0.5 (by norm_num) g1
      have g3 : log (0.3142 / 0.5) ≤ 0 := log_nonpos (by norm_num) (by norm_num)
      linarith only [g2, g3]
    · rw [e5]; linarith only [h4', hk0, l3, hk2]
  rcases le_total (0.25 * P) v with g2 | g2
  · refine ⟨V2, k2 + 1.3864 + (0.25 * P) ^ 2 / 3, 0.458, D - 0.1628 * V2 / P,
      mul_Lc_le (a := 0.5 * P) (k := k2 + 0.6932) (by positivity) ?_ (by positivity) g2 g1
        hV2 ?_, ?_, by norm_num, ?_, by linarith only [hD, hk1], h5, ?_⟩
    · rw [log_mul_const (by norm_num) hP]; linarith only [i2, hk2]
    · linarith only [hV2']
    · linarith only [hLc 0.25 (by norm_num) g2, i4, hk2]
    · linarith only [hlog 0.25 (by norm_num) g2, r2]
    · rw [e5]; linarith only [h5', hk0, l3, hk2]
  · refine ⟨V3, k2 + 2.1204 + (0.12 * P) ^ 2 / 3, 1.9256, D - 0.1628 * V3 / P,
      mul_Lc_le (a := 0.25 * P) (k := k2 + 1.3864) (by positivity) ?_ (by positivity) hv g2
        hV3 ?_, ?_, by norm_num, ?_, by linarith only [hD, hk1], h6, ?_⟩
    · rw [log_mul_const (by norm_num) hP]; linarith only [i4, hk2]
    · linarith only [hV3']
    · linarith only [hLc 0.12 (by norm_num) hv, l8, hk2]
    · linarith only [hlog 0.12 (by norm_num) hv, r3]
    · rw [e5]; linarith only [h6', hk0, l3, hk2]

/-- The right arc. -/
theorem cell_right {n0 P c e k0 k1 k2 D V0 : ℝ} (h36 : 36 ≤ n0)
    (hP : 0 < P) (hP' : P ≤ 1) (hk0 : log n0 ≤ k0) (hk1 : k1 ≤ -log P) (hk2 : -log P ≤ k2)
    (hD : D ≤ 1 / 2 * (1 + k1 + P ^ 2 / 12) - c) (h2 : 5 ≤ D * n0)
    (h3 : 5 * k0 + 0.41 + e + 1.0987 + k2 + 1.5 * (-0.9162 + k2) - 2.3152 ≤ D * n0)
    (hmid : ∀ v, 0.12 * P ≤ v → v ≤ 1.0417 * P → RightPiece n0 P c e v)
    (hk : 1 ≤ -log (0.12 * P))
    (hV0 : 0.12 * P * (k2 + 2.1204) + (0.12 * P) ^ 3 / 3 ≤ V0)
    (h7 : 5.407 ≤ (D - 0.1628 * V0 / P) * n0)
    (h7' : 5.407 * k0 + 0.404 + e + (1.0987 + k2) + 1.907 * (-0.9162 + k2) - 5.0866 ≤
      (D - 0.1628 * V0 / P) * n0)
    {n : ℕ} {s δ : ℝ} (hn : n0 ≤ n) (hs : 0 < s) (hs' : n * s ≤ P) (h : 0 < δ) (h' : δ ≤ π / 2) :
    c * n + 1 / 2 * log n + e + room n P s δ ≤ ∑ i ∈ range n, ell s (π - δ) (zz i) := by
  obtain ⟨l3, l943, l25, l31, l07, r2, r3, l2, l4, l8⟩ := log_constants
  have e4 : log (2.5 * P) = log 2.5 + log P := log_mul (by positivity) hP.ne'
  have e5 : log (3 / P) = log 3 - log P := log_div (by positivity) hP.ne'
  have hD' : D ≤ 1 / 2 * (1 - log P + P ^ 2 / 12) - c := by linarith only [hD, hk1]
  rcases le_total δ 0.36 with hδ | hδ
  · refine outer_right_small (v0 := 0.12 * P) (V0 := V0) h36 hn hP hP' hmid
      (fun v hv hv' => ?_) (d0 := D - 0.1628 * V0 / P) (by linarith only [hD']) h7
      (by rw [e4, e5]; linarith only [h7', hk0, hk2, l3, l25, l07]) hs hs' h hδ
    have h8 := mul_le_mul_of_nonneg_left (Lc_le hv) hv.le
    have h9 := log_le_sub_one_of_pos (show 0 < 0.12 * P / v by positivity)
    rw [log_div (by positivity) hv.ne'] at h9
    have h10 := mul_le_mul_of_nonneg_left h9 hv.le
    have h11 : v * (0.12 * P / v) = 0.12 * P := by field_simp
    have h12 := mul_le_mul_of_nonneg_right hv' (sub_nonneg.2 hk)
    have h13 : v ^ 3 ≤ (0.12 * P) ^ 3 := pow_le_pow_left₀ hv.le hv' 3
    have h14 : -log (0.12 * P) ≤ k2 + 2.1204 := by
      rw [log_mul_const (by norm_num) hP]; linarith only [l8, hk2]
    have h15 := mul_le_mul_of_nonneg_left h14 (show 0 ≤ 0.12 * P by positivity)
    linarith only [h8, h10, h11, h12, h13, h15, hV0]
  · exact outer_right_big h36 hn hP hP' hD' h2
      (by rw [e4, e5]; linarith only [h3, hk0, hk2, l3, l25, l31]) hs hs' hδ h'

/-- The grid bound with bounds for the logarithms. -/
theorem cell_grid {m : ℕ} {n0 P c e d x t1 t2 k0 k3 k4 : ℝ} {mm S q : ℕ → ℝ} {N : ℕ} (h36 : 36 ≤ n0)
    (hP : 0 < P) (hx : 2.5 ≤ x * n0) (hx0 : 0 < x) (hm : 3 ≤ m) (hxm : m * x ≤ 1)
    (ht0 : 0 ≤ t1) (hxt : m * x * t2 ≤ 3.1415)
    (hq : ∀ j ∈ range m, 0 ≤ mm j ∧ mm j ≤ sin ((j + 1) * x * t1) ∧ mm j ≤ sin ((j + 1) * x * t2) ∧
      sinh ((j + 1) * x * P) ^ 2 ≤ S j ∧ q j * S j ≤ mm j ^ 2 ∧ 0 ≤ q j)
    (hq1 : 1 ≤ q 1) (hq2 : 1 ≤ q 2)
    (hA : 2.7182818286 ^ N ≤ (∏ j ∈ range m, (1 + q j)) ^ 4)
    (hk0 : log n0 ≤ k0) (hk3 : log (0.6 * t2 / P) ≤ k3) (hk4 : log (1 + q 0) ≤ k4)
    (hd : d ≤ x / 2 * (N / 4) - c) (hd1 : 1 / 2 ≤ d * n0)
    (hd2 : 1 / 2 * k0 + e + 2 * k3 + 1.25 * k4 ≤ d * n0)
    {n : ℕ} {s θ : ℝ} (hn : n0 ≤ n) (hs : 0 < s) (hs' : n * s ≤ P) (hθ0 : 0 < θ)
    (hθ : t1 ≤ n * θ) (hθ' : n * θ ≤ t2) :
    c * n + 1 / 2 * log n + e + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine outer_grid h36 hn hP hx hx0 hm hxm ht0 hxt hq hq1 hq2 ?_ hd hd1
    (by linarith only [hk0, hk3, hk4, hd2]) hs hs' hθ0 hθ hθ'
  have h0 : 0 < ∏ j ∈ range m, (1 + q j) :=
    prod_pos fun j hj => by have := (hq j hj).2.2.2.2.2; positivity
  have h1 := log_le_log (exp_pos _) ((exp_pow_bounds N).2.trans hA)
  rw [log_exp, log_pow] at h1
  push_cast at h1
  linarith only [h1]

theorem OuterBound.extend {n : ℕ} {P c e t t' s : ℝ} (h : OuterBound n P c e t' s)
    (ht : 0 < t)
    (h1 : ∀ θ, 0 < θ → t ≤ n * θ → n * θ ≤ t' →
      c * n + 1 / 2 * log n + e + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i)) :
    OuterBound n P c e t s := by
  refine ⟨fun θ h2 h3 => ?_, h.2⟩
  rcases le_total t' (n * θ) with h4 | h4
  · exact h.1 θ h4 h3
  · refine h1 θ ?_ h2 h4
    by_contra h5
    nlinarith [not_lt.1 h5]

/-- `7`-th order lower bound for the sine, for the data. -/
theorem le_sin_of {x y m : ℝ} (e : y = x) (hx : 0 ≤ x)
    (h : m ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) : m ≤ sin y :=
  e ▸ h.trans (seven_le_sin hx)

theorem sinh_sq_of {x y S : ℝ} (e : y = x) (hx : 0 ≤ x) (hx' : x ≤ 2.1)
    (h : x ^ 2 * (1 + x ^ 2 / 3 + 4 * x ^ 4 / 45) ≤ S) : sinh y ^ 2 ≤ S :=
  e ▸ (sinh_sq_le hx hx').trans h

theorem neg_log_eq {P Q : ℝ} (h : P * Q = 1) : -log P = log Q := by
  rw [← log_inv, inv_eq_of_mul_eq_one_right h]

end BBKQProductMonotonicity
