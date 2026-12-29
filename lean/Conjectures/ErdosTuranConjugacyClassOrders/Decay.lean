import Conjectures.ErdosTuranConjugacyClassOrders.Sums
import Mathlib.Algebra.Field.GeomSum

/-!
# Decay of the characteristic function

If all but `1/(1000 t)` of the sizes in `[1, 2/t]` belong to `I`, the characteristic function of
`∑_{k ∈ I} k G_k` is small away from `0`.
-/

open Real Filter Topology

namespace ErdosTuranConjugacyClassOrders

/-- `I` consists of positive sizes and misses at most `1/(1000 t)` sizes of `[1, 2/t]`. -/
def Dense (t : ℝ) (I : Finset ℕ) : Prop :=
  0 ∉ I ∧ (((Finset.Icc 1 ⌊2 / t⌋₊).filter (· ∉ I)).card : ℝ) ≤ 1 / (1000 * t)

section
variable {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 1000) {I : Finset ℕ} (hI : Dense t I)
include ht hI

omit ht in
/-- The part of the missing sizes in a subinterval of `[1, 2/t]`. -/
lemma card_missing_le {a b : ℝ} (ha : 0 < a) (hb : b ≤ 2 / t) :
    (((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter (· ∉ I)).card : ℝ) ≤ 1 / (1000 * t) := by
  refine le_trans ?_ hI.2
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.Icc_subset_Icc (Nat.one_le_ceil_iff.2 ha) (Nat.floor_le_floor hb)))

omit ht hI in
lemma card_Icc_ge {a b : ℝ} (ha : 0 < a) :
    b - a - 1 ≤ ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) := by
  rw [Nat.card_Icc]
  have h1 := Nat.lt_floor_add_one b
  have h2 := Nat.ceil_lt_add_one ha.le
  have h3 : ((⌊b⌋₊ + 1 : ℕ) : ℝ) ≤ ((⌊b⌋₊ + 1 - ⌈a⌉₊ : ℕ) : ℝ) + ⌈a⌉₊ := by
    exact_mod_cast (by omega : ⌊b⌋₊ + 1 ≤ ⌊b⌋₊ + 1 - ⌈a⌉₊ + ⌈a⌉₊)
  push_cast at h3
  linarith

omit ht in
lemma card_present_ge {a b : ℝ} (ha : 0 < a) (hb : b ≤ 2 / t) :
    b - a - 1 - 1 / (1000 * t) ≤ (((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter (· ∈ I)).card : ℝ) := by
  have h1 := card_missing_le hI ha hb
  have h2 := card_Icc_ge (b := b) ha
  have h3 := Finset.card_filter_add_card_filter_not (s := Finset.Icc ⌈a⌉₊ ⌊b⌋₊) (· ∈ I)
  have h4 : (((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter (· ∈ I)).card : ℝ) +
    ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter (· ∉ I)).card = (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card := by
    exact_mod_cast h3
  linarith

omit ht hI in
lemma exp_neg_two_ge : (1 / 8 : ℝ) ≤ exp (-2) := by
  have h := Real.exp_one_lt_d9
  have h5 : exp (2 : ℝ) = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (exp_pos _) (by rw [h5]; nlinarith [exp_pos (1 : ℝ)])

include ht1 in
/-- The variance has order `t⁻³`. -/
lemma varS_ge : 1 / (16 * t ^ 3) ≤ varS t I := by
  have hc := card_present_ge hI (a := 1 / t) (b := 2 / t) (by positivity) le_rfl
  have hc2 : 1 / (2 * t) ≤ (((Finset.Icc ⌈1 / t⌉₊ ⌊2 / t⌋₊).filter (· ∈ I)).card : ℝ) := by
    refine le_trans ?_ hc
    have : (1000 : ℝ) ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
    have e1 : 1 / (2 * t) = 1 / t / 2 := by field_simp
    have e2 : 1 / (1000 * t) = 1 / t / 1000 := by field_simp
    have e3 : 2 / t = 2 * (1 / t) := by ring
    rw [e1, e2, e3]; linarith
  calc 1 / (16 * t ^ 3) = 1 / (2 * t) * (1 / t ^ 2 * (1 / 8)) := by field_simp; norm_num
    _ ≤ (((Finset.Icc ⌈1 / t⌉₊ ⌊2 / t⌋₊).filter (· ∈ I)).card : ℝ) * (1 / t ^ 2 * (1 / 8)) := by
        gcongr
    _ = ∑ k ∈ (Finset.Icc ⌈1 / t⌉₊ ⌊2 / t⌋₊).filter (· ∈ I), (1 / t ^ 2 * (1 / 8)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ (Finset.Icc ⌈1 / t⌉₊ ⌊2 / t⌋₊).filter (· ∈ I), varW t k := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by positivity)] at hk
        have hk0 : k ≠ 0 := fun h => hI.1 (h ▸ hk.2)
        have hx := exp_mem ht hk0
        have h1 : 1 / t ^ 2 ≤ (k : ℝ) ^ 2 := by
          rw [← one_div_pow]; gcongr; exact hk.1.1
        have h2 : (1 / 8 : ℝ) ≤ exp (-(t * k)) := by
          refine exp_neg_two_ge.trans (Real.exp_le_exp.2 ?_)
          have := hk.1.2
          rw [le_div_iff₀ ht] at this
          linarith
        have h3 : exp (-(t * k)) ≤ exp (-(t * k)) / (1 - exp (-(t * k))) ^ 2 := by
          rw [le_div_iff₀ (by have : 0 < 1 - exp (-(t * k)) := by linarith
                              positivity)]
          have : (1 - exp (-(t * k))) ^ 2 ≤ 1 := by nlinarith
          nlinarith
        rw [varW]
        exact mul_le_mul h1 (h2.trans h3) (by norm_num) (by positivity)
    _ ≤ varS t I := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => (Finset.mem_filter.1 hk).2)
          fun k _ _ => varW_nonneg k

omit ht hI in
lemma one_sub_cos_ge {u : ℝ} (hu : |u| ≤ 1) : u ^ 2 / 5 ≤ 1 - Real.cos u := by
  have h := Real.cos_le_one_sub_mul_cos_sq (x := u) (hu.trans (by linarith [Real.pi_gt_three]))
  have h2 : (1 / 5 : ℝ) ≤ 2 / π ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [Real.pi_lt_d2, Real.pi_gt_three]
  nlinarith [sq_nonneg u]

include ht1 in
/-- Decay for `|θ| ≤ 20 t`. -/
lemma re_near {θ : ℝ} (hθ : |θ| ≤ 20 * t) :
    (∑ k ∈ I, logFactor (exp (-(t * k))) (k * θ)).re ≤ -(θ ^ 2 / (1000000 * t ^ 3)) := by
  set K := (Finset.Icc ⌈1 / (40 * t)⌉₊ ⌊1 / (20 * t)⌋₊).filter (· ∈ I) with hK
  refine (re_sum_logFactor_le ht hI.1 (K := K) (fun k hk => (Finset.mem_filter.1 hk).2) θ).trans ?_
  rw [neg_le_neg_iff]
  have hT : (1000 : ℝ) ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hc := card_present_ge hI (a := 1 / (40 * t)) (b := 1 / (20 * t)) (by positivity)
    (by rw [div_le_div_iff₀ (by positivity) ht]; linarith)
  have hc2 : 1 / (50 * t) ≤ (K.card : ℝ) := by
    refine le_trans ?_ hc
    have e1 : 1 / (50 * t) = 1 / t / 50 := by field_simp
    have e2 : 1 / (1000 * t) = 1 / t / 1000 := by field_simp
    have e3 : 1 / (20 * t) = 1 / t / 20 := by field_simp
    have e4 : 1 / (40 * t) = 1 / t / 40 := by field_simp
    rw [e1, e2, e3, e4]; linarith
  calc θ ^ 2 / (1000000 * t ^ 3) ≤ 1 / (50 * t) * (1 / 2 * (θ ^ 2 / (8000 * t ^ 2))) := by
        rw [show 1 / (50 * t) * (1 / 2 * (θ ^ 2 / (8000 * t ^ 2))) = θ ^ 2 / (800000 * t ^ 3) by
          field_simp; ring]
        gcongr; norm_num
    _ ≤ (K.card : ℝ) * (1 / 2 * (θ ^ 2 / (8000 * t ^ 2))) := by gcongr
    _ = ∑ k ∈ K, (1 / 2 * (θ ^ 2 / (8000 * t ^ 2))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [hK, Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le,
          Nat.le_floor_iff (by positivity)] at hk
        have h1 := hk.1.1
        have h2 := hk.1.2
        rw [le_div_iff₀ (by positivity)] at h2
        rw [div_le_iff₀ (by positivity)] at h1
        have hx : (1 / 2 : ℝ) ≤ exp (-(t * k)) := by
          linarith [Real.add_one_le_exp (-(t * k))]
        have hkθ : |k * θ| ≤ 1 := by
          rw [abs_mul, Nat.abs_cast]
          calc (k : ℝ) * |θ| ≤ k * (20 * t) := by gcongr
            _ ≤ 1 := by linarith
        have hcos := one_sub_cos_ge hkθ
        have h3 : θ ^ 2 / (8000 * t ^ 2) ≤ (k * θ) ^ 2 / 5 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num), mul_pow]
          have h4 : 1 ≤ (k * (40 * t)) ^ 2 := one_le_pow₀ h1
          nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg θ)]
        exact mul_le_mul hx (h3.trans hcos) (by positivity) (exp_pos _).le

omit ht hI in
/-- Partial sums of `e^{ikθ}` over an interval have modulus at most `π / |θ|`. -/
lemma norm_sum_exp_le {θ : ℝ} (h0 : θ ≠ 0) (hθ : |θ| ≤ π) (p q : ℕ) :
    ‖∑ k ∈ Finset.Icc p q, Complex.exp (((k * θ : ℝ) : ℂ) * Complex.I)‖ ≤ π / |θ| := by
  have hpos : 0 < |θ| := abs_pos.2 h0
  rcases lt_or_ge q p with h | h
  · rw [Finset.Icc_eq_empty (by omega)]; simp; positivity
  set z := Complex.exp (Complex.I * θ) with hz
  have e : ∑ k ∈ Finset.Icc p q, Complex.exp (((k * θ : ℝ) : ℂ) * Complex.I) =
      ∑ k ∈ Finset.Ico p (q + 1), z ^ k := by
    rw [show Finset.Icc p q = Finset.Ico p (q + 1) by ext; simp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hz, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hsin : |θ| / π ≤ |Real.sin (θ / 2)| := by
    have h1 := Real.mul_le_sin (x := |θ| / 2) (by positivity) (by linarith)
    have h2 : |Real.sin (θ / 2)| = Real.sin (|θ| / 2) := by
      rcases le_total 0 θ with h | h
      · rw [abs_of_nonneg h] at h1 ⊢
        exact abs_of_nonneg (le_trans (by positivity) h1)
      · rw [abs_of_nonpos h] at h1 ⊢
        rw [neg_div, Real.sin_neg] at h1 ⊢
        exact abs_of_nonpos (by
          have : 0 ≤ 2 / π * -(θ / 2) := mul_nonneg (by positivity) (by linarith)
          linarith)
    rw [h2]; refine le_trans (le_of_eq ?_) h1; ring
  have hnorm : 2 * |θ| / π ≤ ‖z - 1‖ := by
    rw [hz, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
    rw [mul_div_assoc]; gcongr
  have hzpos : 0 < ‖z - 1‖ := lt_of_lt_of_le (by positivity) hnorm
  have hz1 : z ≠ 1 := fun h => by rw [h] at hzpos; simp at hzpos
  have hzn : ‖z‖ = 1 := by rw [hz, mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  rw [e, geom_sum_Ico hz1 (by omega), norm_div]
  calc _ ≤ 2 / ‖z - 1‖ := by
        gcongr
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, norm_pow, hzn]; norm_num
    _ ≤ 2 / (2 * |θ| / π) := by gcongr
    _ = _ := by field_simp

include ht1 in
/-- Decay for `20 t < |θ| ≤ π`. -/
lemma re_far {θ : ℝ} (hθ : 20 * t < |θ|) (hπ : |θ| ≤ π) :
    (∑ k ∈ I, logFactor (exp (-(t * k))) (k * θ)).re ≤ -(1 / (16 * t)) := by
  set J := Finset.Icc ⌈1 / t⌉₊ ⌊2 / t⌋₊ with hJ
  have hT : (1000 : ℝ) ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  refine (re_sum_logFactor_le ht hI.1 (K := J.filter (· ∈ I))
    (fun k hk => (Finset.mem_filter.1 hk).2) θ).trans ?_
  rw [neg_le_neg_iff]
  have h0 : θ ≠ 0 := by rintro rfl; simp at hθ; linarith
  have hfull : 1 / t - 1 - π / (20 * t) ≤ ∑ k ∈ J, (1 - Real.cos (k * θ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h1 := norm_sum_exp_le h0 hπ ⌈1 / t⌉₊ ⌊2 / t⌋₊
    have h2 : ∑ k ∈ J, Real.cos (k * θ) ≤ π / |θ| := by
      refine le_trans (le_of_eq ?_) ((Complex.re_le_norm _).trans h1)
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ => (Complex.exp_ofReal_mul_I_re _).symm
    have h3 : π / |θ| ≤ π / (20 * t) := by gcongr
    have h4 := card_Icc_ge (a := 1 / t) (b := 2 / t) (by positivity)
    have e3 : 2 / t = 2 * (1 / t) := by ring
    rw [e3] at h4
    have h5 : (J.card : ℝ) = ((Finset.Icc ⌈1 / t⌉₊ ⌊2 * (1 / t)⌋₊).card : ℝ) := by rw [hJ, e3]
    linarith
  have hmiss := card_missing_le hI (a := 1 / t) (b := 2 / t) (by positivity) le_rfl
  have hsplit := Finset.sum_filter_add_sum_filter_not J (· ∈ I) (fun k => 1 - Real.cos (k * θ))
  have hbad : ∑ k ∈ J.filter (· ∉ I), (1 - Real.cos (k * θ)) ≤ 2 * (1 / (1000 * t)) := by
    calc _ ≤ ∑ k ∈ J.filter (· ∉ I), (2 : ℝ) :=
          Finset.sum_le_sum fun k _ => by linarith [Real.neg_one_le_cos (k * θ)]
      _ = 2 * ((J.filter (· ∉ I)).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := by gcongr
  have hgood : 1 / (2 * t) ≤ ∑ k ∈ J.filter (· ∈ I), (1 - Real.cos (k * θ)) := by
    have e1 : 1 / (2 * t) = 1 / t / 2 := by field_simp
    have e2 : 1 / (1000 * t) = 1 / t / 1000 := by field_simp
    have e4 : π / (20 * t) = π * (1 / t / 20) := by field_simp
    rw [e2] at hbad
    rw [e4] at hfull
    rw [e1]
    nlinarith [Real.pi_lt_four]
  calc 1 / (16 * t) = 1 / 8 * (1 / (2 * t)) := by field_simp; norm_num
    _ ≤ 1 / 8 * ∑ k ∈ J.filter (· ∈ I), (1 - Real.cos (k * θ)) := by gcongr
    _ = ∑ k ∈ J.filter (· ∈ I), 1 / 8 * (1 - Real.cos (k * θ)) := Finset.mul_sum _ _ _
    _ ≤ _ := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_filter, hJ, Finset.mem_Icc, Nat.le_floor_iff (by positivity)] at hk
        have := hk.1.2
        rw [le_div_iff₀ ht] at this
        have hx : (1 / 8 : ℝ) ≤ exp (-(t * k)) :=
          exp_neg_two_ge.trans (Real.exp_le_exp.2 (by linarith))
        exact mul_le_mul_of_nonneg_right hx (by linarith [Real.cos_le_one (k * θ)])

end

end ErdosTuranConjugacyClassOrders
