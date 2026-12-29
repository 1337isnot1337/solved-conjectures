import Conjectures.ErdosTuranConjugacyClassOrders.Sparse

/-!
# The error terms at the chosen cutoffs
-/

open Real Filter Topology MeasureTheory ProbabilityTheory

namespace ErdosTuranConjugacyClassOrders

/-- The lower cutoff. -/
noncomputable def cutA (n : ℕ) : ℝ := bc ^ 2 / (2 * scale n * log n)
/-- The upper cutoff. -/
noncomputable def cutR (n : ℕ) : ℝ := 4 * log n / scale n

lemma one_le_bc_sq : 1 ≤ bc ^ 2 := by
  rw [bc_sq]; nlinarith [pi_gt_three]

lemma bc_sq_le_two : bc ^ 2 ≤ 2 := by
  rw [bc_sq]; nlinarith [pi_lt_d2, pi_pos]

/-- Powers of `log n` are small against `n ^ (1/4)`. -/
lemma log_pow_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, log n ^ k ≤ ε * √√(n : ℝ) := by
  have h := (isLittleO_pow_log_id_atTop (n := 4 * k)).bound (show 0 < ε ^ 4 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  have hL : 0 ≤ log (n : ℝ) := log_natCast_nonneg n
  rw [Real.norm_of_nonneg (by positivity), id, Real.norm_of_nonneg (by positivity)] at hn
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  have h4 : √√(n : ℝ) ^ 4 = n := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_sqrt (sqrt_nonneg _),
      sq_sqrt (Nat.cast_nonneg n)]
  rw [mul_pow, h4, ← pow_mul, mul_comm k 4]
  exact hn

lemma log_eventually (B : ℝ) : ∀ᶠ n : ℕ in atTop, B ≤ log n :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop B

lemma loglog_eventually (B : ℝ) : ∀ᶠ n : ℕ in atTop, B ≤ log (log n) :=
  (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop B

lemma excep_le {n : ℕ} (hn : 0 < n) (hL : 1 ≤ log n) :
    excep (scale n) (cutA n) (cutR n) ≤ 72 * log n / (n * √n) := by
  have ht := scale_pos hn
  have hsq := scale_sq hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set t := scale n with htdef
  set L := log (n : ℝ) with hLdef
  have hL0 : 0 < L := by linarith
  have h1t2 : 1 / t ^ 2 ≤ n := by
    rw [← hsq]; gcongr; exact one_le_bc_sq
  have h1t : 1 / t ≤ √n := by
    refine le_sqrt_of_sq_le ?_
    rw [div_pow, one_pow]; exact h1t2
  have hexpL : exp (-L) = 1 / n := by rw [exp_neg, hLdef, exp_log hn', one_div]
  have hb0 : (0 : ℝ) < bc ^ 2 := by linarith [one_le_bc_sq]
  have hbne := bc_pos.ne'
  -- the first term
  have hz : t * cutA n = bc ^ 2 / (2 * L) := by
    unfold cutA; rw [← htdef, ← hLdef]; field_simp
  have hz0 : 0 < bc ^ 2 / (2 * L) := by positivity
  have hz1 : bc ^ 2 / (2 * L) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [bc_sq_le_two]
  have h1 : cutA n * eulerD (t * cutA n) ≤ 8 * L / (n * √n) := by
    have hD : eulerD (t * cutA n) ≤ 8 * L * (1 / n) ^ 2 := by
      rw [hz]
      refine (eulerD_le_mainD hz0 hz1).trans ?_
      have e1 : exp (-(bc ^ 2 / (bc ^ 2 / (2 * L)))) = (1 / n) ^ 2 := by
        rw [← hexpL, ← Real.exp_nat_mul, div_div_cancel₀ hb0.ne']; congr 1; push_cast; ring
      have e2 : √(2 * π / (bc ^ 2 / (2 * L))) ≤ 4 * L := by
        rw [sqrt_le_left (by positivity), div_div_eq_mul_div, div_le_iff₀ hb0]
        have h3 : 2 * π * (2 * L) ≤ 16 * L := by nlinarith [pi_lt_d2]
        nlinarith [one_le_bc_sq, mul_le_mul_of_nonneg_left hL hL0.le,
          mul_le_mul_of_nonneg_left one_le_bc_sq (show 0 ≤ (4 * L) ^ 2 by positivity)]
      unfold mainD
      rw [e1]
      nlinarith [mul_le_mul_of_nonneg_right e2 (show 0 ≤ (1 / (n : ℝ)) ^ 2 by positivity)]
    have hA : cutA n ≤ √n := by
      refine le_trans ?_ h1t
      unfold cutA
      rw [← htdef, div_le_div_iff₀ (by positivity) ht]
      nlinarith [bc_sq_le_two, mul_pos ht hL0, mul_le_mul_of_nonneg_left hL ht.le]
    have hA0 : 0 ≤ cutA n := by unfold cutA; positivity
    calc _ ≤ √n * (8 * L * (1 / n) ^ 2) := mul_le_mul hA hD
          (eulerD_nonneg (by rw [hz]; exact hz0)) (sqrt_nonneg _)
      _ = 8 * L * √n / (n * (√n * √n)) := by rw [mul_self_sqrt hn'.le]; field_simp
      _ = _ := by have := sqrt_pos.2 hn'; field_simp
  -- the tail
  have h2 : ∑' k : ℕ, Set.indicator {k : ℕ | cutR n < (k : ℝ)} (fun k => k * exp (-(t * k))) k ≤
      64 / n ^ 2 := by
    have ht8 : 0 < t / 8 := by positivity
    have hs := summable_exp_mul ht8
    have hR0 : 0 < cutR n := by unfold cutR; positivity
    have hterm : ∀ k : ℕ, Set.indicator {k : ℕ | cutR n < (k : ℝ)}
        (fun k => k * exp (-(t * k))) (k + 1) ≤
          (1 / n) ^ 3 * (8 / t) * exp (-((k + 1 : ℕ) * (t / 8))) := by
      intro k
      by_cases hk : cutR n < ((k + 1 : ℕ) : ℝ)
      · rw [Set.indicator_of_mem (show k + 1 ∈ {k : ℕ | cutR n < (k : ℝ)} from hk)]
        set x : ℝ := ((k + 1 : ℕ) : ℝ) with hx
        have hx0 : 0 < x := by positivity
        have h3 : 4 * L ≤ t * x := by
          unfold cutR at hk; rw [← htdef, div_lt_iff₀ ht] at hk; linarith
        have h4 : x ≤ 8 / t * exp (x * (t / 8)) := by
          have := add_one_le_exp (x * (t / 8))
          have h5 : x = 8 / t * (x * (t / 8)) := by field_simp
          calc x = 8 / t * (x * (t / 8)) := h5
            _ ≤ _ := by gcongr; linarith
        calc x * exp (-(t * x)) ≤ 8 / t * exp (x * (t / 8)) * exp (-(t * x)) := by gcongr
          _ = 8 / t * (exp (-(3 / 4 * (t * x))) * exp (-(x * (t / 8)))) := by
              rw [mul_assoc, ← exp_add, ← exp_add]; congr 2; ring
          _ ≤ 8 / t * (exp (-(3 * L)) * exp (-(x * (t / 8)))) := by
              have : exp (-(3 / 4 * (t * x))) ≤ exp (-(3 * L)) := exp_le_exp.2 (by linarith)
              gcongr
          _ = _ := by
              rw [show exp (-(3 * L)) = (1 / (n : ℝ)) ^ 3 by
                rw [← hexpL, ← Real.exp_nat_mul]; congr 1; push_cast; ring]
              ring
      · rw [Set.indicator_of_notMem (show k + 1 ∉ {k : ℕ | cutR n < (k : ℝ)} from hk)]
        positivity
    rw [((summable_mul_exp ht).indicator _).tsum_eq_zero_add]
    rw [Set.indicator_of_notMem (by simp; exact hR0.le), zero_add]
    calc _ ≤ ∑' k : ℕ, (1 / n) ^ 3 * (8 / t) * exp (-((k + 1 : ℕ) * (t / 8))) :=
          (((summable_nat_add_iff 1).2 ((summable_mul_exp ht).indicator _))).tsum_le_tsum hterm
            (hs.mul_left _)
      _ = (1 / n) ^ 3 * (8 / t) * ∑' k : ℕ, exp (-((k + 1 : ℕ) * (t / 8))) := tsum_mul_left
      _ ≤ (1 / n) ^ 3 * (8 / t) * (1 / (t / 8)) := by
          gcongr
          refine hs.tsum_le_of_sum_range_le fun N => ?_
          have h := sum_exp_le ht8 (I := (Finset.range N).image (· + 1)) (by simp)
          rw [Finset.sum_image (by intro a _ b _ h; simpa using h)] at h
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) h
          rw [mul_comm]
      _ = 64 * (1 / n) ^ 3 * (1 / t ^ 2) := by field_simp; norm_num
      _ ≤ 64 * (1 / n) ^ 3 * n := by gcongr
      _ = _ := by field_simp
  have h3 : 64 / (n : ℝ) ^ 2 ≤ 64 * L / (n * √n) := by
    have h4 : √(n : ℝ) ≤ n := by rw [sqrt_le_left hn'.le]; nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (n : ℝ) * √n ≤ n * n := by gcongr
    nlinarith [sq_nonneg (n : ℝ), mul_le_mul_of_nonneg_right hL (sq_nonneg (n : ℝ))]
  unfold excep
  calc _ ≤ 8 * L / (n * √n) + 64 * L / (n * √n) := add_le_add h1 (h2.trans h3)
    _ = _ := by ring

lemma one_le_bc : 1 ≤ bc := by
  by_contra h; push Not at h; nlinarith [one_le_bc_sq, bc_pos]

lemma bc_le_two : bc ≤ 2 := by
  by_contra h; push Not at h; nlinarith [bc_sq_le_two, bc_pos]

lemma cutA_eq (n : ℕ) : cutA n = bc * √n / (2 * log n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cutA]
  have hs : 0 < √(n : ℝ) := sqrt_pos.2 (by exact_mod_cast hn)
  have hb := bc_pos
  unfold cutA scale
  rw [show 2 * (bc / √(n : ℝ)) * log n = 2 * log n * bc / √n by ring, div_div_eq_mul_div, sq,
    mul_assoc bc bc, mul_comm (2 * log (n : ℝ)) bc, mul_div_mul_left _ _ hb.ne']

lemma cutR_eq (n : ℕ) : cutR n = 4 * log n * √n / bc := by
  unfold cutR scale; rw [div_div_eq_mul_div]

/-- The cutoffs in terms of `q = n^(1/4)`. -/
lemma cut_sizes {n : ℕ} (hL1 : 1 ≤ log (n : ℝ)) (hqL : 16 * log (n : ℝ) ^ 3 ≤ √√(n : ℝ)) :
    √√(n : ℝ) ≤ cutA n ∧ 1 < cutA n ∧ cutR n < cutA n ^ 2 := by
  rw [cutA_eq, cutR_eq]
  have hqq : √√(n : ℝ) * √√(n : ℝ) = √n := mul_self_sqrt (sqrt_nonneg _)
  have hb1 := one_le_bc
  generalize √√(n : ℝ) = q at *
  rw [← hqq]
  generalize log (n : ℝ) = L at *
  have hL0 : 0 < L := by linarith
  have h6 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
  have h7 : L ≤ L ^ 3 := le_self_pow₀ hL1 (by norm_num)
  have hq0 : 0 < q := by linarith
  have h2 : q * q / (2 * L) ≤ bc * (q * q) / (2 * L) := by
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) hb1) (by positivity)
  have h3 : 8 * L ^ 2 * q ≤ q * q / (2 * L) := by
    rw [le_div_iff₀ (by positivity)]
    calc 8 * L ^ 2 * q * (2 * L) = 16 * L ^ 3 * q := by ring
      _ ≤ q * q := by gcongr
  have h4 := h3.trans h2
  have h8 : q ≤ 8 * L ^ 2 * q := by
    have : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    nlinarith
  refine ⟨h8.trans h4, by linarith, ?_⟩
  have h5 : 4 * L * (q * q) < (8 * L ^ 2 * q) ^ 2 := by
    have : (8 * L ^ 2 * q) ^ 2 = 4 * L * (q * q) * (16 * L ^ 3) := by ring
    rw [this]
    exact lt_mul_of_one_lt_right (by positivity) (by linarith)
  calc _ ≤ 4 * L * (q * q) := div_le_self (by positivity) hb1
    _ < _ := h5
    _ ≤ _ := by gcongr

/-- The number of dyadic blocks between the cutoffs. -/
lemma delta_cut {n : ℕ} (hn : 0 < n) (hL1 : 1 ≤ log (n : ℝ)) (hLL : 1 ≤ log (log (n : ℝ)))
    (hqL : 16 * log (n : ℝ) ^ 3 ≤ √√(n : ℝ)) :
    delta (scale n) (obsA (cutA n) (cutR n)) ≤ 12240 * log (log n) / log n := by
  obtain ⟨hAq, hA1, -⟩ := cut_sizes hL1 hqL
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < √(n : ℝ) := sqrt_pos.2 hn'
  refine (delta_obsA (scale_pos hn) _ _).trans ?_
  have hA := cutA_eq n
  have hR := cutR_eq n
  have hL0 : 0 < log (n : ℝ) := by linarith
  have hla : log (n : ℝ) / 4 ≤ log (cutA n) := by
    have : log √√(n : ℝ) = log (n : ℝ) / 4 := by
      rw [log_sqrt hs0.le, log_sqrt hn'.le]; ring
    rw [← this]; exact log_le_log (sqrt_pos.2 hs0) hAq
  set L := log (n : ℝ) with hLdef
  set l := log L with hl
  set j := ⌈2 * l / log 2⌉₊ + 3 with hj
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hj1 : (j : ℝ) ≤ 3 * l + 4 := by
    rw [hj]; push_cast
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ 2 * l / log 2 by positivity)).le
    have h2 : 2 * l / log 2 ≤ 3 * l := by
      rw [div_le_iff₀ hlog2]; nlinarith [log_two_gt_d9]
    linarith
  have hj2 : cutR n ≤ 2 ^ j * cutA n := by
    have h1 : L ^ 2 ≤ (2 : ℝ) ^ ⌈2 * l / log 2⌉₊ := by
      rw [← Real.rpow_natCast 2, ← Real.log_le_log_iff (by positivity) (by positivity),
        log_pow, log_rpow (by norm_num)]
      have := Nat.le_ceil (2 * l / log 2)
      rw [div_le_iff₀ hlog2] at this
      exact_mod_cast this
    rw [hj, pow_add, hR, hA, div_le_iff₀ bc_pos]
    have h3 : 4 * L * √n = L ^ 2 * 2 ^ 3 * (√n / (2 * L)) := by field_simp; norm_num
    rw [h3]
    calc _ ≤ 2 ^ ⌈2 * l / log 2⌉₊ * 2 ^ 3 * (√n / (2 * L)) := by gcongr
      _ ≤ 2 ^ ⌈2 * l / log 2⌉₊ * 2 ^ 3 * (√n / (2 * L)) * bc ^ 2 :=
          le_mul_of_one_le_right (by positivity) one_le_bc_sq
      _ = _ := by ring
  calc _ ≤ 34 * (10 * (j + 2) / log (cutA n)) := by gcongr; exact recipSum_le hA1 j hj2
    _ ≤ 34 * (10 * (9 * l) / (L / 4)) := by gcongr; linarith
    _ = _ := by field_simp; norm_num

/-- All the elementary size relations needed below hold for large `n`. -/
lemma cut_eventually : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 1 ≤ log n ∧ 1 ≤ log (log n) ∧
    1 < cutA n ∧ cutR n < cutA n ^ 2 ∧ condC * √(scale n) ≤ 1 / log n ∧
    excep (scale n) (cutA n) (cutR n) / (model (scale n)).real (sizeSet n) ≤ 1 / log n ∧
    excep (scale n) (cutA n) (cutR n) ≤ 1 / log n ∧
    delta (scale n) (obsA (cutA n) (cutR n)) ≤ 12240 * log (log n) / log n := by
  filter_upwards [eventually_gt_atTop 0, log_eventually 3, loglog_eventually 1,
    log_pow_le 3 (show (0 : ℝ) < 1 / 16 by norm_num),
    log_pow_le 1 (show (0 : ℝ) < 1 / (2 * condC) by unfold condC; norm_num),
    log_pow_le 2 (show (0 : ℝ) < 1 / 2160 by norm_num)] with n hn hL3 hLL hq3 hq1 hq2
  have ht := scale_pos hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hex := excep_le hn (by linarith)
  set t := scale n with htdef
  set L := log (n : ℝ) with hLdef
  set q := √√(n : ℝ) with hq
  have hL0 : 0 < L := by linarith
  have hs0 : 0 < √(n : ℝ) := sqrt_pos.2 hn'
  have hq0 : 0 < q := sqrt_pos.2 hs0
  have hqq : q * q = √n := mul_self_sqrt hs0.le
  have hqL : 16 * L ^ 3 ≤ q := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hqge : 2 ≤ q := by linarith [one_le_pow₀ (n := 3) hL1]
  have hbc2 := bc_le_two
  have hteq : t = bc / √n := by rw [htdef]; rfl
  have hsqrt : √t ≤ 2 / q := by
    rw [sqrt_le_left (by positivity), hteq, div_pow, sq q, hqq]
    gcongr; linarith
  have hcond : condC * √t ≤ 1 / L := by
    have hc : (0 : ℝ) < condC := by unfold condC; norm_num
    calc condC * √t ≤ condC * (2 / q) := by gcongr
      _ ≤ 1 / L := by
        rw [pow_one] at hq1
        rw [mul_div_assoc', div_le_div_iff₀ hq0 hL0]
        have : condC * 2 * (1 / (2 * condC) * q) = 1 * q := by field_simp
        rw [← this]; gcongr
  have hS := sizeSet_lower hn (hcond.trans (by rw [div_le_one hL0]; exact hL1))
  rw [← htdef] at hS
  obtain ⟨-, hA1, hRA⟩ := cut_sizes (n := n) hL1 hqL
  have hex2 : excep t (cutA n) (cutR n) / (model t).real (sizeSet n) ≤ 1 / L := by
    have ht1 : √t ≤ 1 := by
      refine hsqrt.trans ?_
      rw [div_le_one hq0]; linarith
    have h1 : t * t / 30 ≤ (model t).real (sizeSet n) := by
      refine le_trans ?_ hS
      have : t ≤ √t := by nlinarith [mul_self_sqrt ht.le, sqrt_nonneg t]
      gcongr
    have h2 : t * t = bc ^ 2 / n := by
      rw [hteq, div_mul_div_comm, mul_self_sqrt hn'.le, sq]
    have h3 : 1 / (30 * n) ≤ (model t).real (sizeSet n) := by
      refine le_trans ?_ h1
      rw [h2, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [one_le_bc_sq]
    calc _ ≤ 72 * L / (n * √n) / (1 / (30 * n)) := by gcongr
      _ = 2160 * L / √n := by field_simp; norm_num
      _ ≤ 1 / L := by
          rw [div_le_div_iff₀ hs0 hL0]
          rw [← hqq]
          have h4 : q ≤ q * q := le_mul_of_one_le_left hq0.le (by linarith)
          linarith [show 2160 * L * L = 2160 * L ^ 2 by ring]
  have hex0 := excep_nonneg (t := t) (R := cutR n) ht (by linarith : 0 < cutA n)
  have hpos := sizeSet_pos ht n
  refine ⟨hn, hL1, hLL, hA1, hRA, hcond, hex2, ?_, delta_cut hn hL1 hLL hqL⟩
  exact (le_div_self hex0 hpos measureReal_le_one).trans hex2

/-- A rate that holds eventually for a quantity at most one holds from `3` on. -/
lemma rate_all {F : ℕ → ℝ} {g : ℕ → ℝ} (hg : ∀ n, 3 ≤ n → 0 < g n) {K : ℝ}
    (h : ∀ᶠ n in atTop, F n ≤ K * g n) (h1 : ∀ n, 3 ≤ n → F n ≤ 1) :
    ∃ C, 0 < C ∧ ∀ n, 3 ≤ n → F n ≤ C * g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨max K 1 + ∑ n ∈ Finset.Icc 3 N, 1 / g n, ?_, fun n hn => ?_⟩
  · have : 0 ≤ ∑ n ∈ Finset.Icc 3 N, 1 / g n :=
      Finset.sum_nonneg fun n hn => (one_div_pos.2 (hg n (Finset.mem_Icc.1 hn).1)).le
    linarith [le_max_right K 1]
  · have hs : 0 ≤ ∑ n ∈ Finset.Icc 3 N, 1 / g n :=
      Finset.sum_nonneg fun n hn => (one_div_pos.2 (hg n (Finset.mem_Icc.1 hn).1)).le
    have hgn := hg n hn
    rcases le_total N n with h2 | h2
    · refine (hN n h2).trans ?_
      gcongr; linarith [le_max_left K 1]
    · have h3 : 1 / g n ≤ ∑ n ∈ Finset.Icc 3 N, 1 / g n :=
        Finset.single_le_sum (f := fun n => 1 / g n)
          (fun n hn => (one_div_pos.2 (hg n (Finset.mem_Icc.1 hn).1)).le)
          (Finset.mem_Icc.2 ⟨hn, h2⟩)
      calc F n ≤ 1 := h1 n hn
        _ = 1 / g n * g n := by field_simp
        _ ≤ _ := by gcongr; linarith [le_max_right K 1]

lemma one_lt_log {n : ℕ} (hn : 3 ≤ n) : 1 < log (n : ℝ) := by
  rw [lt_log_iff_exp_lt (by positivity)]
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [exp_one_lt_d9]

end ErdosTuranConjugacyClassOrders
