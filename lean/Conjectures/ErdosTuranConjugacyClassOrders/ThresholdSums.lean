import Conjectures.ErdosTuranConjugacyClassOrders.Thresholds

/-!
# Convergence of the prime sums, with rates

Formulas (6) and (7) of the proof.
-/

open Real Filter Topology MeasureTheory

namespace ErdosTuranConjugacyClassOrders

/-- The rate `(log log n)^2 / log n`. -/
noncomputable def rateB (n : ℕ) : ℝ := log (log n) ^ 2 / log n

lemma cancel_const {M q X : ℝ} (hM : 0 < M) (h : X ≤ 1 / M * q) : M * X ≤ q := by
  calc _ ≤ M * (1 / M * q) := by gcongr
    _ = _ := by field_simp

lemma combine_errors {S H m M c k L w : ℝ} (hc : 0 ≤ c) (hL : 0 < L) (hH0 : 0 ≤ H)
    (h1 : |S - H| ≤ c * (1 + H) / L) (h2 : |H - m| ≤ m * k * w) (hM : H ≤ M) (hw : 1 / L ≤ w) :
    |S - m| ≤ (c * (1 + M) + m * k) * w := by
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hM0 : 0 ≤ M := hH0.trans hM
  have h3 : c * (1 + H) / L ≤ c * (1 + M) * w := by
    rw [div_eq_mul_one_div]; gcongr
  calc _ ≤ _ := abs_sub_le _ H _
    _ ≤ c * (1 + M) * w + m * k * w := add_le_add (h1.trans h3) h2
    _ = _ := by ring

/-- The tail beyond the upper cutoff is negligible. -/
lemma cutoff_tail {n : ℕ} (hn : 0 < n) {t R L : ℝ} (hR : t * R = 4 * L)
    (hen : exp (-(L / 2)) = 1 / √n) (hst : 1 / t ≤ √n) (hL0 : 0 < L) (hn2 : L ≤ √(n : ℝ)) :
    exp (-(t * R)) / t ≤ 1 / L := by
  have hn1 : 1 ≤ √(n : ℝ) := by rw [one_le_sqrt]; exact_mod_cast hn
  have hs0 : 0 < √(n : ℝ) := by linarith
  have e1 : exp (-(t * R)) = (1 / √n) ^ 8 := by
    rw [hR, ← hen, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc _ = (1 / √n) ^ 8 * (1 / t) := by rw [e1]; ring
    _ ≤ (1 / √n) ^ 8 * √n := by gcongr
    _ = 1 / √(n : ℝ) ^ 7 := by field_simp
    _ ≤ 1 / √n := by gcongr; exact le_self_pow₀ hn1 (by norm_num)
    _ ≤ _ := by gcongr

lemma scale_small : ∀ᶠ n : ℕ in atTop, √(scale n) ≤ 1 / log n ∧ scale n ≤ 1 := by
  filter_upwards [cut_eventually] with n h
  obtain ⟨hn, hL, -, -, -, h1, -⟩ := h
  have h2 : √(scale n) ≤ 1 / log n := by
    refine le_trans ?_ h1
    exact le_mul_of_one_le_left (sqrt_nonneg _) (by unfold condC; norm_num)
  refine ⟨h2, ?_⟩
  have h3 : √(scale n) ≤ 1 := h2.trans (by rw [div_le_one (by linarith)]; exact hL)
  exact sqrt_le_one.1 h3

/-- The location of the lower threshold. -/
lemma low_location {n : ℕ} (hn : 0 < n) {x k L l δ : ℝ} (hLdef : L = log n) (hl : l = log L)
    (hδdef : δ = (5 * l - x) / L) (hk : k = 5 + |x|) (hL8 : 8 ≤ L) (hl1 : 1 ≤ l)
    (hsm : (4 * k ^ 2 + 64) * l ^ 2 ≤ L) :
    |δ| ≤ k * l / L ∧ |δ| ≤ 1 / 2 ∧
    lowerThreshold n x = 2 * bc * √n / L * (1 + δ) ∧
    scale n * lowerThreshold n x = 2 * bc ^ 2 * (1 + δ) / L ∧
    |2 * log (lowerThreshold n x) - L| ≤ 8 * l ∧ L / 4 ≤ log (lowerThreshold n x) ∧
    16 * l ≤ L ∧ 1 ≤ 2 * bc * (1 + δ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < √(n : ℝ) := sqrt_pos.2 hn'
  have hb := bc_pos
  have hb1 := one_le_bc
  have hb2 := bc_le_two
  have hL0 : 0 < L := by linarith
  have hk5 : 5 ≤ k := by rw [hk]; linarith [abs_nonneg x]
  have hll : l ≤ l ^ 2 := le_self_pow₀ hl1 (by norm_num)
  have hkl : 2 * k * l ≤ L := by
    refine le_trans ?_ hsm
    have : 2 * k ≤ 4 * k ^ 2 + 64 := by nlinarith
    gcongr
  have h16 : 16 * l ≤ L := by
    refine le_trans ?_ hsm
    have : 16 ≤ 4 * k ^ 2 + 64 := by nlinarith [sq_nonneg k]
    gcongr
  have h1 : |δ| ≤ k * l / L := by
    rw [hδdef, abs_div, abs_of_pos hL0]
    gcongr
    have h2 := neg_abs_le x
    have h3 := le_abs_self x
    have h4 : |x| ≤ |x| * l := le_mul_of_one_le_right (abs_nonneg x) hl1
    rw [hk, abs_le]; constructor <;> nlinarith
  have h2 : |δ| ≤ 1 / 2 := by
    refine h1.trans ?_
    rw [div_le_iff₀ hL0]; linarith
  have h3 := abs_le.1 h2
  have h0 : 0 < 1 + δ := by linarith [h3.1]
  have hB : lowerThreshold n x = 2 * bc * √n / L * (1 + δ) := by rw [hδdef, hl, hLdef]; rfl
  have hlog : log (lowerThreshold n x) = log (2 * bc) + L / 2 - l + log (1 + δ) := by
    rw [hB, log_mul (by positivity) h0.ne', log_div (by positivity) hL0.ne',
      log_mul (by positivity) hs0.ne', log_sqrt hn'.le, ← hLdef, ← hl]
  have h5 : 0 ≤ log (2 * bc) := log_nonneg (by linarith)
  have h6 : log (2 * bc) ≤ 2 := by
    rw [log_le_iff_le_exp (by positivity)]
    have := add_one_le_exp (1 : ℝ)
    have e : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    rw [e]; nlinarith
  have h7 : log (1 + δ) ≤ 1 := by have := log_le_sub_one_of_pos h0; linarith [h3.2]
  have h8 : -1 ≤ log (1 + δ) := by
    have := one_sub_inv_le_log_of_pos h0
    have h9 : (1 + δ)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ h0 two_pos]; linarith [h3.1]
    linarith
  refine ⟨h1, h2, hB, ?_, ?_, ?_, h16, by nlinarith [h3.1]⟩
  · rw [hB]; unfold scale; field_simp
  · rw [hlog, abs_le]; constructor <;> linarith
  · rw [hlog]; linarith

/-- The approximate antiderivative at the lower threshold is close to `λ(x)`. -/
lemma low_main {n : ℕ} (hn : 0 < n) {x k k' L l : ℝ} (hLdef : L = log n) (hl : l = log L)
    (hk : k = 5 + |x|) (hk' : k' = 12 * k + 32 + k ^ 2) (hL8 : 8 ≤ L) (hl1 : 1 ≤ l)
    (hsm : (4 * k ^ 2 + 64) * l ^ 2 ≤ L) (hsm2 : k' * l ^ 2 ≤ L) :
    |lowH (scale n) (lowerThreshold n x) - lowMean x| ≤ lowMean x * k' * (l ^ 2 / L) ∧
    0 ≤ lowH (scale n) (lowerThreshold n x) ∧
    lowH (scale n) (lowerThreshold n x) ≤ lowMean x * (1 + k') := by
  have hlam := lowMean_pos x
  have hk5 : 5 ≤ k := by rw [hk]; linarith [abs_nonneg x]
  have hL0 : 0 < L := by linarith
  have hll : l ≤ l ^ 2 := le_self_pow₀ hl1 (by norm_num)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (5 * l - x) / L := ⟨_, rfl⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, h16', -⟩ := low_location hn hLdef hl hδ hk hL8 hl1 hsm
  have hd := abs_le.1 g2
  have h0 : 0 < 1 + δ := by linarith [hd.1]
  have hex := lowH_threshold hn x (by rw [← hLdef]; exact hL0) (δ := δ)
    (by rw [hδ, hl, hLdef]) h0
  rw [← hLdef] at hex
  generalize lowerThreshold n x = B at *
  generalize scale n = t at *
  -- closeness of the main term
  have hγ0 : 0 ≤ L * δ ^ 2 / (2 * (1 + δ)) := by positivity
  have hγ : L * δ ^ 2 / (2 * (1 + δ)) ≤ k ^ 2 * l ^ 2 / L := by
    have h1 : δ ^ 2 ≤ (k * l / L) ^ 2 := by rw [← sq_abs δ]; gcongr
    calc _ ≤ L * δ ^ 2 / 1 := by gcongr; linarith [hd.1]
      _ ≤ L * (k * l / L) ^ 2 / 1 := by gcongr
      _ = _ := by field_simp
  have hγ1 : k ^ 2 * l ^ 2 / L ≤ 1 := by
    rw [div_le_one hL0]; nlinarith [sq_nonneg l, mul_nonneg (sq_nonneg k) (sq_nonneg l)]
  have hE : |exp (-(L * δ ^ 2 / (2 * (1 + δ)))) - 1| ≤ k ^ 2 * l ^ 2 / L := by
    have h1 := add_one_le_exp (-(L * δ ^ 2 / (2 * (1 + δ))))
    have h2 : exp (-(L * δ ^ 2 / (2 * (1 + δ)))) ≤ 1 := by
      rw [exp_le_one_iff]; linarith
    rw [abs_le]; constructor <;> linarith
  have h16 : 16 * l / L ≤ 1 := by
    rw [div_le_one hL0]; exact h16'
  have hF := near_prod (near_pow g2) (near_log hL0 g5 g6) hE h16 hγ1
  have hF2 : 4 * (3 * |δ|) + 2 * (16 * l / L) + k ^ 2 * l ^ 2 / L ≤ k' * (l ^ 2 / L) := by
    calc _ ≤ 4 * (3 * (k * l / L)) + 2 * (16 * l / L) + k ^ 2 * l ^ 2 / L := by gcongr
      _ = (12 * k * l + 32 * l + k ^ 2 * l ^ 2) / L := by ring
      _ ≤ (12 * k * l ^ 2 + 32 * l ^ 2 + k ^ 2 * l ^ 2) / L := by gcongr
      _ = _ := by rw [hk']; ring
  have hF3 := hF.trans hF2
  have hwk : k' * (l ^ 2 / L) ≤ 1 := by rw [mul_div_assoc', div_le_one hL0]; exact hsm2
  generalize (1 + δ) * √(1 + δ) * (L / (2 * log B)) * exp (-(L * δ ^ 2 / (2 * (1 + δ)))) = F at *
  have hF4 := abs_le.1 hF3
  have hH1 : |lowH t B - lowMean x| ≤ lowMean x * k' * (l ^ 2 / L) := by
    rw [hex, show lowMean x * F - lowMean x = lowMean x * (F - 1) by ring, abs_mul,
      abs_of_pos hlam, mul_assoc]
    gcongr
  have hH2 : lowH t B ≤ lowMean x * (1 + k') := by
    rw [hex]; gcongr; nlinarith
  have hH0 : 0 ≤ lowH t B := by
    rw [hex]; exact mul_nonneg hlam.le (by linarith [hF4.1])
  exact ⟨hH1, hH0, hH2⟩

/-- `√B D(tB)` in terms of `lowH`. -/
lemma low_side {t B L q M : ℝ} (ht : 0 < t) (hB : 0 < B) (hL : 0 < L) (hq : 0 < q)
    (hM : lowH t B ≤ M) (hM0 : 0 ≤ lowH t B) (htB1 : 1 / L ≤ t * B) (htB2 : t * B ≤ 1)
    (hsBq : q / L ≤ √B) (hlB0 : 0 < log B) (hlB : log B ≤ L) (hqL : 4 * M * L ^ 4 ≤ q) :
    √B * eulerD (t * B) ≤ 1 / L := by
  have hDm := eulerD_le_mainD (z := t * B) (by positivity) htB2
  have hsB : 0 < √B := sqrt_pos.2 hB
  have hb2 := bc_sq_le_two
  have hb := bc_pos
  have hM' : 0 ≤ M := hM0.trans hM
  have hm : √B * mainD (t * B) = lowH t B * bc ^ 2 * log B / (t * B * √B) := by
    unfold lowH
    have : √B ^ 2 = B := sq_sqrt hB.le
    field_simp
    rw [this]
  have h1 : √B * mainD (t * B) ≤ 2 * M * L ^ 3 / q := by
    rw [hm]
    calc _ ≤ M * 2 * L / (1 / L * (q / L)) := by gcongr
      _ = _ := by field_simp
  calc √B * eulerD (t * B) ≤ √B * (2 * mainD (t * B)) := by gcongr
    _ = 2 * (√B * mainD (t * B)) := by ring
    _ ≤ 2 * (2 * M * L ^ 3 / q) := by gcongr
    _ ≤ 1 / L := by
      rw [mul_div_assoc', div_le_div_iff₀ hq hL]
      linarith

/-- The sum of `D(tp)` up to the lower threshold, with the side facts used later. -/
theorem low_sum (hP : PrimeCountingRemainder) (x : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    |∑ p ∈ primesR (lowerThreshold n x), eulerD (scale n * p) - lowMean x| ≤ C * rateB n ∧
    2 ≤ lowerThreshold n x ∧ lowerThreshold n x ≤ cutR n ∧ scale n * lowerThreshold n x ≤ 1 ∧
    √(lowerThreshold n x) * eulerD (scale n * lowerThreshold n x) ≤ 1 / log n := by
  obtain ⟨K, hK, hKb⟩ := pntErr_uniform hP
  obtain ⟨k, hk⟩ : ∃ k, k = 5 + |x| := ⟨_, rfl⟩
  have hk5 : 5 ≤ k := by rw [hk]; linarith [abs_nonneg x]
  obtain ⟨k', hk'⟩ : ∃ k', k' = 12 * k + 32 + k ^ 2 := ⟨_, rfl⟩
  have hk'0 : 0 < k' := by rw [hk']; positivity
  have hlam := lowMean_pos x
  refine ⟨(300 + 5000 * K) * (1 + lowMean x * (1 + k')) + lowMean x * k', by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, log_eventually 8, loglog_eventually 1, scale_small,
    loglog_sq_small (show 0 < 4 * k ^ 2 + 64 by positivity),
    log_pow_le 4 (show 0 < 1 / (4 * (lowMean x * (1 + k'))) by positivity),
    loglog_sq_small hk'0] with n hn hL8 hl1 hsc hsm hq hsm2
  have ht := scale_pos hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < √(n : ℝ) := sqrt_pos.2 hn'
  unfold rateB
  have hL0 : 0 < log (n : ℝ) := by linarith
  have hmain := low_main hn (x := x) rfl rfl hk hk' hL8 hl1 hsm hsm2
  have hR : cutR n = 4 * log n / scale n := rfl
  generalize hLdef : log (n : ℝ) = L at *
  replace hLdef := hLdef.symm
  generalize hl : log L = l at *
  replace hl := hl.symm
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (5 * l - x) / L := ⟨_, rfl⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, h16', h3⟩ := low_location hn hLdef hl hδ hk hL8 hl1 hsm
  have hd := abs_le.1 g2
  have h0 : 0 < 1 + δ := by linarith [hd.1]
  generalize hBdef : lowerThreshold n x = B at *
  replace hBdef := hBdef.symm
  generalize htdef : scale n = t at *
  replace htdef := htdef.symm
  have hb1 := one_le_bc_sq
  have hb2 := bc_sq_le_two
  have hb := bc_pos
  have hll : l ≤ l ^ 2 := le_self_pow₀ hl1 (by norm_num)
  have hw1 : 1 / L ≤ l ^ 2 / L := by gcongr; linarith
  have hw0 : 0 < l ^ 2 / L := by positivity
  have htB1 : 1 / L ≤ t * B := by rw [g4]; gcongr; nlinarith [hd.1]
  have htB2 : t * B ≤ 6 / L := by
    rw [g4]; gcongr
    calc 2 * bc ^ 2 * (1 + δ) ≤ 2 * 2 * (1 + 1 / 2) := by gcongr; exact hd.2
      _ = 6 := by norm_num
  have hB0 : 0 < B := by
    have : 0 < t * B := lt_of_lt_of_le (by positivity) htB1
    exact pos_of_mul_pos_right this ht.le
  have hB2 : 2 ≤ B := by
    have h1 : exp 2 ≤ B := by rw [← le_log_iff_exp_le hB0]; linarith
    linarith [add_one_le_exp (2 : ℝ)]
  obtain ⟨hH1, hH0, hH2⟩ := hmain
  have hlB0 : 0 < log B := by linarith
  refine ⟨?_, hB2, ?_, ?_, ?_⟩
  · have h1 := low_sum_compare ht hsc.2 hK.le hB2 hL8 (htB2.trans (by gcongr; norm_num)) htB1 g6
      hsc.1 (hKb B hB2)
    exact combine_errors (by positivity) hL0 hH0 h1 hH1 hH2 hw1
  · rw [hR, le_div_iff₀ ht, mul_comm]
    refine htB2.trans ?_
    rw [div_le_iff₀ hL0]; nlinarith
  · refine htB2.trans ?_
    rw [div_le_one hL0]; linarith
  · have hq0 : 0 < √√(n : ℝ) := sqrt_pos.2 hs0
    have hsBq : √√(n : ℝ) / L ≤ √B := by
      refine le_sqrt_of_sq_le ?_
      rw [div_pow, sq_sqrt hs0.le, g3]
      have h2 : √(n : ℝ) / L ^ 2 ≤ √n / L := by
        gcongr; exact le_self_pow₀ (by linarith) (by norm_num)
      refine h2.trans ?_
      calc √(n : ℝ) / L ≤ √n / L * (2 * bc * (1 + δ)) := le_mul_of_one_le_right (by positivity) h3
        _ = _ := by ring
    refine low_side ht hB0 hL0 hq0 hH2 hH0 htB1 (htB2.trans (by rw [div_le_one hL0]; linarith))
      hsBq hlB0 (by linarith [(abs_le.1 g5).2]) ?_
    exact cancel_const (by positivity) hq

/-- The location of the upper threshold. -/
lemma high_location {t A L l k y : ℝ} (ht : 0 < t) (hl : l = log L) (hk : k = 4 + 2 * |y|)
    (hL8 : 8 ≤ L) (hl1 : 1 ≤ l) (hsm : (k + 16) * l ^ 2 ≤ L) (hz : t * A = (L - 2 * l + y) / 2)
    (hlt : log t = log bc - L / 2) :
    L / 4 ≤ t * A ∧ t * A ≤ L ∧ 0 < A ∧ |2 * log A - L| ≤ 8 * l ∧ L / 4 ≤ log A ∧ 2 ≤ A ∧
      l ≤ l ^ 2 ∧ 16 * l ≤ L := by
  have hL0 : 0 < L := by linarith
  have hk4 : 4 ≤ k := by rw [hk]; linarith [abs_nonneg y]
  have hll : l ≤ l ^ 2 := le_self_pow₀ hl1 (by norm_num)
  have hkl : (k + 16) * l ≤ L := le_trans (by gcongr) hsm
  have hy1 := neg_abs_le y
  have hy2 := le_abs_self y
  have hyl : |y| ≤ |y| * l := le_mul_of_one_le_right (abs_nonneg y) hl1
  have hkl' : 4 * l + 2 * |y| + 16 * l ≤ L := by rw [hk] at hkl; nlinarith
  have htA1 : L / 4 ≤ t * A := by rw [hz]; linarith
  have htA2 : t * A ≤ L := by rw [hz]; linarith
  have hA0 : 0 < A := pos_of_mul_pos_right (by linarith : 0 < t * A) ht.le
  have hlogA : log A = log (t * A) - log t := by rw [log_mul ht.ne' hA0.ne']; ring
  have hb0 : 0 ≤ log bc := log_nonneg one_le_bc
  have hb1 : log bc ≤ 1 := by
    have := log_le_sub_one_of_pos bc_pos; linarith [bc_le_two]
  have h4 : log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    have := Real.log_two_lt_d9
    push_cast; linarith
  have hlz1 : l - 2 ≤ log (t * A) := by
    have := log_le_log (by positivity) htA1
    rw [log_div hL0.ne' (by norm_num), ← hl] at this; linarith
  have hlz2 : log (t * A) ≤ l := by
    rw [hl]; exact log_le_log (by linarith) htA2
  have h2log : |2 * log A - L| ≤ 8 * l := by
    rw [hlogA, hlt, abs_le]; constructor <;> linarith
  have hlogA4 : L / 4 ≤ log A := by have := (abs_le.1 h2log).1; linarith
  have hA2 : 2 ≤ A := by
    have h1 : exp 2 ≤ A := by rw [← le_log_iff_exp_le hA0]; linarith
    linarith [add_one_le_exp (2 : ℝ)]
  exact ⟨htA1, htA2, hA0, h2log, hlogA4, hA2, hll, by linarith [abs_nonneg y]⟩

/-- The sum of `1 - D(tp)` from the upper threshold on, with the side facts used later. -/
theorem high_sum (hP : PrimeCountingRemainder) (y : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    |∑ p ∈ (primesR (cutR n)).filter (fun p : ℕ => upperThreshold n y ≤ p),
      (1 - eulerD (scale n * p)) - highMean y| ≤ C * rateB n ∧
    2 ≤ upperThreshold n y ∧ upperThreshold n y ≤ cutR n ∧
    2 ≤ scale n * upperThreshold n y ∧
    √(cutR n) * (3 * exp (-(scale n * upperThreshold n y))) ≤ 1 / log n := by
  obtain ⟨K, hK, hKb⟩ := pntErr_uniform hP
  have hnu := highMean_pos y
  obtain ⟨k, hk⟩ : ∃ k, k = 4 + 2 * |y| := ⟨_, rfl⟩
  have hk4 : 4 ≤ k := by rw [hk]; linarith [abs_nonneg y]
  have hE0 : 0 < exp (-y / 2) := exp_pos _
  refine ⟨(10 + 400 * K) * (1 + highMean y * 2) + highMean y * 16, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, log_eventually 8, loglog_eventually 1,
    loglog_sq_small (show 0 < k + 16 by positivity),
    log_pow_le 3 (show 0 < 1 / (6 * exp (-y / 2)) by positivity), log_pow_le 1 one_pos]
    with n hn hL8 hl1 hsm hq hq1
  have ht := scale_pos hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < √(n : ℝ) := sqrt_pos.2 hn'
  have hq0 : 0 < √√(n : ℝ) := sqrt_pos.2 hs0
  have hqq : √√(n : ℝ) * √√(n : ℝ) = √n := mul_self_sqrt hs0.le
  unfold rateB
  have hL0 : 0 < log (n : ℝ) := by linarith
  obtain ⟨hex, hexp⟩ := highJ_threshold hn y hL0
  have hz : scale n * upperThreshold n y = (log n - 2 * log (log n) + y) / 2 := by
    unfold upperThreshold; field_simp
  have hR : scale n * cutR n = 4 * log n := by unfold cutR; field_simp
  have hR' := cutR_eq n
  have hlt : log (scale n) = log bc - log n / 2 := by
    unfold scale; rw [log_div bc_pos.ne' hs0.ne', log_sqrt hn'.le]
  have hen := exp_neg_log hn
  have hst : 1 / scale n ≤ √n := by
    unfold scale; rw [one_div_div]; exact div_le_self hs0.le one_le_bc
  generalize hLdef : log (n : ℝ) = L at *
  replace hLdef := hLdef.symm
  generalize hl : log L = l at *
  replace hl := hl.symm
  generalize hAdef : upperThreshold n y = A at *
  replace hAdef := hAdef.symm
  generalize hRdef : cutR n = R at *
  replace hRdef := hRdef.symm
  generalize htdef : scale n = t at *
  replace htdef := htdef.symm
  generalize hqdef : √√(n : ℝ) = q at *
  replace hqdef := hqdef.symm
  obtain ⟨htA1, htA2, hA0, h2log, hlogA4, hA2, hll, h16⟩ :=
    high_location ht hl hk hL8 hl1 hsm hz hlt
  have hAR : A ≤ R := by
    refine le_of_mul_le_mul_left ?_ ht
    rw [hR]; linarith
  have hqL : 6 * exp (-y / 2) * L ^ 3 ≤ q := cancel_const (by positivity) hq
  rw [pow_one, one_mul] at hq1
  have hF := near_log hL0 h2log hlogA4
  have hF1 : 16 * l / L ≤ 1 := by rw [div_le_one hL0]; linarith
  have hF2 := abs_le.1 (hF.trans hF1)
  have hJ1 : |highJ t A - highMean y| ≤ highMean y * 16 * (l ^ 2 / L) := by
    rw [hex, show highMean y * (L / (2 * log A)) - highMean y =
      highMean y * (L / (2 * log A) - 1) by ring, abs_mul, abs_of_pos hnu, mul_assoc]
    gcongr
    refine hF.trans ?_
    rw [mul_div_assoc]; gcongr
  have hJ2 : highJ t A ≤ highMean y * 2 := by rw [hex]; gcongr; linarith [hF2.2]
  have hw1 : 1 / L ≤ l ^ 2 / L := by gcongr; linarith
  have hsR : √R ≤ 2 * L * q := by
    rw [sqrt_le_left (by positivity), hR', mul_pow, mul_pow, sq q, hqq]
    calc 4 * L * √n / bc ≤ 4 * L * √n := div_le_self (by positivity) one_le_bc
      _ ≤ 4 * L ^ 2 * √n := by gcongr; exact le_self_pow₀ (by linarith) (by norm_num)
      _ = _ := by ring
  have hlast : √R * (3 * exp (-(t * A))) ≤ 1 / L := by
    rw [hexp, ← hqq]
    calc _ ≤ 2 * L * q * (3 * (L * exp (-y / 2) / (q * q))) := by gcongr
      _ = 6 * exp (-y / 2) * L ^ 2 / q := by field_simp; norm_num
      _ ≤ 1 / L := by rw [div_le_div_iff₀ hq0 hL0]; linarith
  refine ⟨?_, hA2, hAR, by linarith, hlast⟩
  have hsR1 : 1 ≤ √R := by rw [one_le_sqrt]; linarith
  have h3 : exp (-(t * A)) ≤ 1 / L := by
    refine le_trans ?_ hlast
    have := exp_pos (-(t * A))
    nlinarith
  have hq1L : 1 ≤ q := by linarith
  have h5 := cutoff_tail hn hR hen hst hL0
    (by rw [← hqq]; exact hq1.trans (le_mul_of_one_le_left hq0.le hq1L))
  have h1 := high_sum_compare ht hK.le hA2 hAR hL8 htA1 hlogA4 h3 hR h5
    (hKb R (hA2.trans hAR))
  exact combine_errors (by positivity) hL0 (by
    rw [hex]; exact mul_nonneg hnu.le (by linarith [hF2.1])) h1 hJ1 hJ2 hw1

end ErdosTuranConjugacyClassOrders
