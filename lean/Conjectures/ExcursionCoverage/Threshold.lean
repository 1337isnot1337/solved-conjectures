import Conjectures.ExcursionCoverage.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The second-order threshold -/

open MeasureTheory Set Filter
open scoped ENNReal

namespace ExcursionCoverage

/-- `log log n`. -/
noncomputable def ll (n : ℕ) : ℝ := Real.log (Real.log n)

lemma ll_tendsto : Tendsto ll atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma ll_data {n : ℕ} (h : 1 ≤ ll n) : 1 ≤ n ∧ 1 ≤ Real.log n ∧ Real.exp (ll n) = Real.log n := by
  have h0 : 1 < Real.log n := by
    by_contra hc
    have h1 : ll n ≤ 0 := Real.log_nonpos (Real.log_natCast_nonneg n) (not_lt.1 hc)
    linarith
  refine ⟨?_, h0.le, Real.exp_log (by linarith)⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at h0; linarith
  · exact hn

/-- Increments of `log log n`. -/
lemma ll_step {n : ℕ} (h : 1 ≤ ll n) :
    1 / ((n + 1 : ℕ) * Real.log (n + 1 : ℕ)) ≤ ll (n + 1) - ll n ∧
      ll (n + 1) - ll n ≤ 1 / (n * Real.log n) := by
  obtain ⟨hn, hl, -⟩ := ll_data h
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : Real.log n ≤ Real.log (n + 1 : ℕ) := Real.log_le_log hnp (by push_cast; linarith)
  have hl0 : 0 < Real.log n := by linarith
  have hl1 : 0 < Real.log (n + 1 : ℕ) := by linarith
  have a1 := le_log_step hn
  have a2 := log_step_le hn
  constructor
  · have h2 := Real.log_le_sub_one_of_pos (div_pos hl0 hl1)
    rw [Real.log_div hl0.ne' hl1.ne'] at h2
    have e : Real.log n / Real.log (n + 1 : ℕ) - 1 =
        -((Real.log (n + 1 : ℕ) - Real.log n) / Real.log (n + 1 : ℕ)) := by field_simp; ring
    have h3 : 1 / ((n + 1 : ℕ) * Real.log (n + 1 : ℕ)) ≤
        (Real.log (n + 1 : ℕ) - Real.log n) / Real.log (n + 1 : ℕ) := by
      rw [← div_div]; gcongr
    unfold ll; linarith
  · have h2 := Real.log_le_sub_one_of_pos (div_pos hl1 hl0)
    rw [Real.log_div hl1.ne' hl0.ne'] at h2
    have e : Real.log (n + 1 : ℕ) / Real.log n - 1 =
        (Real.log (n + 1 : ℕ) - Real.log n) / Real.log n := by field_simp
    have h3 : (Real.log (n + 1 : ℕ) - Real.log n) / Real.log n ≤ 1 / (n * Real.log n) := by
      rw [← div_div]; gcongr
    unfold ll; linarith

lemma ll_mono {m n : ℕ} (h : 1 ≤ ll m) (hmn : m ≤ n) : ll m ≤ ll n := by
  obtain ⟨hm, hl, -⟩ := ll_data h
  refine Real.log_le_log (by linarith) (Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn))

/-- The comparison series. -/
noncomputable def cs (a : ℝ) (n : ℕ) : ℝ := ll n ^ (-a) / (n * Real.log n)

lemma cs_summable {a : ℝ} (ha : 1 < a) : Summable (cs a) := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (ll_tendsto.eventually_ge_atTop 1)
  rw [← summable_nat_add_iff (M + 1)]
  have hp : 0 < a - 1 := by linarith
  set G : ℕ → ℝ := fun n => ll (n + M) ^ (-(a - 1)) with hG
  have hnn : ∀ n, 0 ≤ cs a (n + (M + 1)) := fun n => by
    obtain ⟨h1, h2, -⟩ := ll_data (hM (n + (M + 1)) (by omega))
    have := hM (n + (M + 1)) (by omega)
    unfold cs; positivity
  have hstep : ∀ n, cs a (n + (M + 1)) ≤ (a - 1)⁻¹ * (G n - G (n + 1)) := by
    intro n
    have hy := hM (n + M) (by omega)
    have hy' := hM (n + M + 1) (by omega)
    have hd := (ll_step hy).1
    obtain ⟨h1, h2, -⟩ := ll_data hy'
    have e1 : n + (M + 1) = n + M + 1 := rfl
    have e2 : G (n + 1) = ll (n + M + 1) ^ (-(a - 1)) := by
      simp only [hG]; rw [show n + 1 + M = n + M + 1 by omega]
    rw [e1, e2, cs, hG]
    dsimp only
    set y := ll (n + M)
    set y' := ll (n + M + 1)
    have hy0 : 0 < y := by linarith
    have hy0' : 0 < y' := by linarith
    have h3 : y' ^ (-(a - 1)) * (1 + (a - 1) * ((y' - y) / y')) ≤ y ^ (-(a - 1)) := by
      have h4 : 1 + (a - 1) * ((y' - y) / y') ≤ (y / y') ^ (-(a - 1)) := by
        rw [Real.rpow_def_of_pos (div_pos hy0 hy0')]
        have h5 := Real.log_le_sub_one_of_pos (div_pos hy0 hy0')
        have h6 := Real.add_one_le_exp (Real.log (y / y') * -(a - 1))
        have h7 : (y' - y) / y' = 1 - y / y' := by field_simp
        have h8 := mul_le_mul_of_nonneg_left h5 hp.le
        rw [h7]; linarith
      calc _ ≤ y' ^ (-(a - 1)) * (y / y') ^ (-(a - 1)) := by gcongr
        _ = _ := by rw [← Real.mul_rpow hy0'.le (by positivity), mul_div_cancel₀ _ hy0'.ne']
    have h9 : y' ^ (-a) = y' ^ (-(a - 1)) / y' := by
      rw [show -a = -(a - 1) - 1 by ring, Real.rpow_sub_one hy0'.ne']
    rw [inv_mul_eq_div, le_div_iff₀ hp]
    calc _ = (a - 1) * y' ^ (-a) * (1 / (((n + M + 1 : ℕ) : ℝ) * Real.log (n + M + 1 : ℕ))) := by ring
      _ ≤ (a - 1) * y' ^ (-a) * (y' - y) := by gcongr
      _ = y' ^ (-(a - 1)) * ((a - 1) * ((y' - y) / y')) := by rw [h9]; ring
      _ ≤ _ := by linarith
  refine summable_of_sum_range_le (c := (a - 1)⁻¹ * G 0) hnn fun n => ?_
  refine (Finset.sum_le_sum fun i _ => hstep i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub']
  have : 0 ≤ G n := by have := hM (n + M) (by omega); rw [hG]; positivity
  gcongr; linarith

lemma cs_not_summable {a : ℝ} (ha : a ≤ 1) : ¬ Summable (cs a) := by
  intro hs
  obtain ⟨M, hM⟩ := eventually_atTop.1 (ll_tendsto.eventually_ge_atTop 1)
  have hs' := (summable_nat_add_iff M).2 hs
  have hstep : ∀ n, Real.log (ll (n + 1 + M)) - Real.log (ll (n + M)) ≤ cs a (n + M) := by
    intro n
    have hy := hM (n + M) (by omega)
    have hy' := hM (n + M + 1) (by omega)
    have hd := (ll_step hy).2
    obtain ⟨h1, h2, -⟩ := ll_data hy
    rw [show n + 1 + M = n + M + 1 by omega, cs]
    set y := ll (n + M)
    set y' := ll (n + M + 1)
    have hy0 : 0 < y := by linarith
    have hy0' : 0 < y' := by linarith
    have h3 := Real.log_le_sub_one_of_pos (div_pos hy0' hy0)
    rw [Real.log_div hy0'.ne' hy0.ne'] at h3
    have h4 : y⁻¹ ≤ y ^ (-a) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hy (by linarith)
    calc _ ≤ y'/ y - 1 := h3
      _ = y⁻¹ * (y' - y) := by field_simp
      _ ≤ y ^ (-a) * (1 / (((n + M : ℕ) : ℝ) * Real.log (n + M : ℕ))) := by
          refine mul_le_mul h4 hd ?_ (by positivity)
          have := ll_mono hy (Nat.le_succ (n + M)); exact sub_nonneg.2 this
      _ = _ := by ring
  have hnn : ∀ n, 0 ≤ cs a (n + M) := fun n => by
    have hy := hM (n + M) (by omega)
    obtain ⟨h1, h2, -⟩ := ll_data hy
    unfold cs; positivity
  have hbd : ∀ n, Real.log (ll (n + M)) ≤ Real.log (ll (0 + M)) + ∑' n, cs a (n + M) := by
    intro n
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) => hstep i
    rw [Finset.sum_range_sub fun i => Real.log (ll (i + M))] at h1
    have h2 := hs'.sum_le_tsum (Finset.range n) fun i _ => hnn i
    linarith
  have ht : Tendsto (fun n => Real.log (ll (n + M))) atTop atTop :=
    Real.tendsto_log_atTop.comp (ll_tendsto.comp (tendsto_add_atTop_nat M))
  obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop (Real.log (ll (0 + M)) + ∑' n, cs a (n + M))).exists
  exact absurd (hbd n) (not_le.2 hn)

/-- The count is eventually nondecreasing, positive, and has the stated size. -/
lemma threshold_data {I : ℝ} (hI : 0 < I) (b : ℝ) : ∃ Y : ℝ, 1 ≤ Y ∧
    (∀ y y' : ℝ, Y ≤ y → y ≤ y' → y + b * Real.log y ≤ y' + b * Real.log y') ∧
    ∀ y, Y ≤ y → y / (4 * I) ≤ ⌊(y + b * Real.log y) / I⌋₊ ∧ (⌊(y + b * Real.log y) / I⌋₊ : ℝ) ≤ 2 * y / I ∧
      1 ≤ ⌊(y + b * Real.log y) / I⌋₊ ∧
      y + b * Real.log y - I ≤ I * ⌊(y + b * Real.log y) / I⌋₊ ∧
      I * ⌊(y + b * Real.log y) / I⌋₊ ≤ y + b * Real.log y := by
  have h1 := Real.isLittleO_log_id_atTop.def (c := 1 / (2 * (|b| + 1))) (by positivity)
  obtain ⟨Y0, hY0⟩ := eventually_atTop.1 h1
  refine ⟨max (max Y0 1) (max |b| (4 * I)), (le_max_right _ _).trans (le_max_left _ _), ?_, ?_⟩
  · intro y y' hy hyy
    have hy1 : 1 ≤ y := ((le_max_right _ _).trans (le_max_left _ _)).trans hy
    have hyb : |b| ≤ y := ((le_max_left _ _).trans (le_max_right _ _)).trans hy
    have hy0 : 0 < y := by linarith
    have h2 := Real.log_le_sub_one_of_pos (div_pos (hy0.trans_le hyy) hy0)
    rw [Real.log_div (by linarith) hy0.ne'] at h2
    have h3 : 0 ≤ Real.log y' - Real.log y := sub_nonneg.2 (Real.log_le_log hy0 hyy)
    have h4 : -b * (Real.log y' - Real.log y) ≤ y * (y' / y - 1) := by
      refine mul_le_mul ((neg_le_abs b).trans hyb) h2 h3 hy0.le
    have h5 : y * (y' / y - 1) = y' - y := by field_simp
    linarith
  · intro y hy
    have hyY : Y0 ≤ y := ((le_max_left _ _).trans (le_max_left _ _)).trans hy
    have hy1 : 1 ≤ y := ((le_max_right _ _).trans (le_max_left _ _)).trans hy
    have hyI : 4 * I ≤ y := ((le_max_right _ _).trans (le_max_right _ _)).trans hy
    have h2 := hY0 y hyY
    rw [id, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < y)] at h2
    have h3 : |b * Real.log y| ≤ y / 2 := by
      rw [abs_mul]
      calc _ ≤ (|b| + 1) * (1 / (2 * (|b| + 1)) * y) :=
            mul_le_mul (by linarith) h2 (abs_nonneg _) (by positivity)
        _ = _ := by field_simp
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    set u := y + b * Real.log y with hu
    have hu0 : y / 2 ≤ u := by linarith
    have hu1 : u ≤ 2 * y := by linarith
    have a1 := Nat.floor_le (show 0 ≤ u / I by have : 0 ≤ u := by linarith
                                               positivity)
    have a2 := Nat.lt_floor_add_one (u / I)
    rw [div_lt_iff₀ hI] at a2
    have a1' := (le_div_iff₀ hI).1 a1
    have h6 : y / (4 * I) ≤ ⌊u / I⌋₊ := by
      rw [div_le_iff₀ (by positivity)]; linarith
    refine ⟨h6, a1.trans (by gcongr), ?_, by linarith, by linarith⟩
    have h7 : 1 ≤ y / (4 * I) := (one_le_div (by positivity)).2 hyI
    exact_mod_cast h7.trans h6

lemma exp_neg_ll {n : ℕ} (b : ℝ) (h : 1 ≤ ll n) :
    Real.exp (-(ll n + b * Real.log (ll n))) = ll n ^ (-b) / Real.log n := by
  have h0 : 0 < ll n := by linarith
  rw [neg_add, Real.exp_add, Real.exp_neg, (ll_data h).2.2, Real.rpow_def_of_pos h0,
    show -(b * Real.log (ll n)) = Real.log (ll n) * -b by ring]
  ring

lemma sqrt_cs {n : ℕ} (b : ℝ) (h : 1 ≤ ll n) :
    √(ll n) / n * (ll n ^ (-b) / Real.log n) = cs (b - 1 / 2) n := by
  have h0 : 0 < ll n := by linarith
  rw [cs, show -(b - 1 / 2) = 1 / 2 + -b by ring, Real.rpow_add h0, ← Real.sqrt_eq_rpow]
  ring

/-- The series over times at the second-order scale. -/
lemma threshold_series {I : ℝ} (hI : 0 < I) (b : ℝ) {f : ℕ → ℕ}
    (hf : ∀ᶠ n : ℕ in atTop, f n = ⌊(ll n + b * Real.log (ll n)) / I⌋₊) :
    (∀ᶠ n in atTop, 1 ≤ f n) ∧ (∃ M, ∀ m n, M ≤ m → m ≤ n → f m ≤ f n) ∧
      ((Summable fun n : ℕ => √(f n : ℝ) / n * Real.exp (-(I * f n))) ↔ 3 / 2 < b) := by
  obtain ⟨Y, hY1, hmono, hY⟩ := threshold_data hI b
  have hev := hf.and (ll_tendsto.eventually_ge_atTop Y)
  refine ⟨hev.mono fun n hn => ?_, ?_, ?_⟩
  · rw [hn.1]; exact (hY _ hn.2).2.2.1
  · obtain ⟨M, hM⟩ := eventually_atTop.1 hev
    refine ⟨M, fun m n hm hmn => ?_⟩
    rw [(hM m hm).1, (hM n (hm.trans hmn)).1]
    exact Nat.floor_le_floor (div_le_div_of_nonneg_right
      (hmono _ _ (hM m hm).2 (ll_mono (hY1.trans (hM m hm).2) hmn)) hI.le)
  constructor
  · intro hs
    by_contra hb
    refine cs_not_summable (a := b - 1 / 2) (by linarith) ?_
    refine Summable.of_norm_bounded_eventually_nat (hs.mul_left √(4 * I)) ?_
    filter_upwards [hev] with n hn
    obtain ⟨h1, -, -, -, h2⟩ := hY _ hn.2
    rw [← hn.1] at h1 h2
    have hl := hY1.trans hn.2
    obtain ⟨h3, h4, -⟩ := ll_data hl
    have h5 : (0 : ℝ) < ll n := by linarith
    have h6 : √(ll n) ≤ √(4 * I) * √(f n : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_iff₀ (by positivity)] at h1; linarith
    rw [Real.norm_of_nonneg (by unfold cs; positivity), ← sqrt_cs b hl, ← exp_neg_ll b hl]
    calc _ ≤ √(4 * I) * √(f n : ℝ) / n * Real.exp (-(I * f n)) := by gcongr
      _ = _ := by ring
  · intro hb
    refine Summable.of_norm_bounded_eventually_nat
      ((cs_summable (a := b - 1 / 2) (by linarith)).mul_left (√(2 / I) * Real.exp I)) ?_
    filter_upwards [hev] with n hn
    obtain ⟨-, h1, -, h2, -⟩ := hY _ hn.2
    rw [← hn.1] at h1 h2
    have hl := hY1.trans hn.2
    have h6 : √(f n : ℝ) ≤ √(2 / I) * √(ll n) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by rw [div_mul_eq_mul_div]; exact h1)
    have h7 : Real.exp (-(I * f n)) ≤ Real.exp I * Real.exp (-(ll n + b * Real.log (ll n))) := by
      rw [← Real.exp_add]; gcongr; linarith
    rw [Real.norm_of_nonneg (by positivity), ← sqrt_cs b hl, ← exp_neg_ll b hl]
    calc _ ≤ √(2 / I) * √(ll n) / n * (Real.exp I * Real.exp (-(ll n + b * Real.log (ll n)))) := by gcongr
      _ = _ := by ring

end ExcursionCoverage
