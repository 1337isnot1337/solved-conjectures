import Conjectures.NemethSeberryShuLogSeparation

/-! Quantitative amplitude separation and counting for the quadratic lower bound. -/

namespace NemethSeberryShu

private theorem logModeCorrection_sub_lower {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    x * (y - x) ≤ logModeCorrection y - logModeCorrection x := by
  have hx' : 0 < 1 - x := by linarith
  have hy' : 0 < 1 - y := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hy' hx')
  rw [Real.log_div hy'.ne' hx'.ne'] at h
  have hdiv : (1 - y) / (1 - x) - 1 = -(y - x) / (1 - x) := by
    field_simp
    ring
  rw [hdiv, neg_div] at h
  have hfrac : y - x ≤ (y - x) / (1 - x) := by
    apply (le_div_iff₀ hx').2
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hxy)]
  have hextra : x * (y - x) ≤ x * ((y - x) / (1 - x)) :=
    mul_le_mul_of_nonneg_left hfrac hx
  have hid : x * ((y - x) / (1 - x)) = (y - x) / (1 - x) - (y - x) := by
    field_simp
    ring
  rw [hid] at hextra
  unfold logModeCorrection
  linarith

/-- An explicit slope bound for the profile, uniform over the entire dense interval. -/
theorem permanentLogProfile_sub_lower {ρ a b : ℝ}
    (hρ : ρ ∈ Set.Icc (1 / 3 : ℝ) (2 / 3))
    (ha : a ∈ Set.Icc (1 / 24 : ℝ) (1 / 12))
    (hb : b ∈ Set.Icc (1 / 24 : ℝ) (1 / 12)) (hab : a ≤ b) :
    (b - a) / 4096 ≤ permanentLogProfile ρ b - permanentLogProfile ρ a := by
  obtain ⟨hlρ, huρ⟩ := hρ
  obtain ⟨hla, hua⟩ := ha
  obtain ⟨hlb, hub⟩ := hb
  have hρpos : 0 < ρ := by linarith
  have hdiva : (1 / 16 : ℝ) ≤ a / ρ := (le_div_iff₀ hρpos).2 (by linarith)
  have hdivb : b / ρ < 1 := (div_lt_one₀ hρpos).2 (by linarith)
  have hdiff : b - a ≤ (b - a) / ρ := by
    apply (le_div_iff₀ hρpos).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 1 - ρ by linarith)]
  have hsum : (1 / 12 : ℝ) ≤ (b + a) / ρ := (le_div_iff₀ hρpos).2 (by linarith)
  have hsqdiff : (b - a) / 12 ≤ (b / ρ) ^ 2 - (a / ρ) ^ 2 := by
    have hprod := mul_le_mul hdiff hsum (by norm_num : (0 : ℝ) ≤ 1 / 12)
      (by positivity : 0 ≤ (b - a) / ρ)
    rw [show (b - a) / ρ * ((b + a) / ρ) = (b / ρ) ^ 2 - (a / ρ) ^ 2 by
      ring] at hprod
    linarith
  have hgap : 0 ≤ (b / ρ) ^ 2 - (a / ρ) ^ 2 :=
    (div_nonneg (sub_nonneg.mpr hab) (by norm_num : (0 : ℝ) ≤ 12)).trans hsqdiff
  have hsqb : (b / ρ) ^ 2 < 1 := by
    have hpos : 0 < b / ρ := div_pos (by linarith) hρpos
    nlinarith [mul_pos (sub_pos.mpr hdivb) (show 0 < 1 + b / ρ by linarith)]
  have hsqa : (1 / 256 : ℝ) ≤ (a / ρ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hdiva) (show 0 ≤ a / ρ + 1 / 16 by linarith)]
  have hprod := mul_le_mul hsqa hsqdiff (by positivity : 0 ≤ (b - a) / 12)
    (sq_nonneg (a / ρ))
  have hmode := logModeCorrection_sub_lower (sq_nonneg (a / ρ)) (sub_nonneg.mp hgap) hsqb
  unfold permanentLogProfile
  linarith

/-- The rate required of the analytic and Fourier steps in the written refinement. -/
def QuantitativeLogProfileApproximation : Prop :=
  ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
    ∀ k : denseRowSums q.val, ∀ a ∈ Set.Icc (1 / 24 : ℝ) (1 / 12),
      ∃ S : Finset (ZMod q.val), S.card = k.val ∧
        |normalizedLogPermanent k.val S -
            permanentLogProfile ((k.val : ℝ) / q.val) a| ≤ C / q.val

/-- An error of order `1/p` permits a uniform grid with linearly many
distinct permanents at every dense row sum. -/
theorem dense_families_of_quantitative_log_profile (h : QuantitativeLogProfileApproximation) :
    ∃ W : ℕ, 0 < W ∧ ∃ N : ℕ, W ≤ N ∧ ∀ q : Nat.Primes, N ≤ q.val →
      HasDensePermanentFamilies q (q.val / W) := by
  obtain ⟨C, hC, N, hN⟩ := h
  obtain ⟨L, hL⟩ := exists_nat_gt (8192 * C)
  have hLpos : 0 < (L : ℝ) := by linarith
  let W := 24 * L
  have hWpos : 0 < W := by
    have : 0 < L := by exact_mod_cast hLpos
    exact Nat.mul_pos (by decide) this
  refine ⟨W, hWpos, max N W, le_max_right .., fun q hq => ?_⟩
  have hp : 0 < (q.val : ℝ) := by exact_mod_cast q.property.pos
  let a (j : Fin (q.val / W)) : ℝ := 1 / 24 + (j.val : ℝ) * L / q.val
  have ha (j : Fin (q.val / W)) : a j ∈ Set.Icc (1 / 24 : ℝ) (1 / 12) := by
    have hj : j.val * W ≤ q.val :=
      (Nat.mul_le_mul_right W j.isLt.le).trans (Nat.div_mul_le_self _ _)
    have hj' : (j.val : ℝ) * (24 * (L : ℝ)) ≤ q.val := by exact_mod_cast hj
    have hu : (j.val : ℝ) * L / q.val ≤ 1 / 24 := by
      apply (div_le_iff₀ hp).2
      linarith
    have hl : 0 ≤ (j.val : ℝ) * L / q.val := by positivity
    exact ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hex (k : denseRowSums q.val) (j : Fin (q.val / W)) :=
    hN q ((le_max_left N W).trans hq) k (a j) (ha j)
  choose S hcard herror using hex
  refine ⟨S, hcard, fun k => ?_⟩
  have hstrict : StrictMono fun j => normalizedLogPermanent k.val (S k j) := by
    intro i j hij
    have hij' : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast (Nat.succ_le_of_lt (show i.val < j.val from hij))
    have hstep : (L : ℝ) / q.val ≤ a j - a i := by
      have hmul := mul_le_mul_of_nonneg_right hij' hLpos.le
      dsimp [a]
      rw [add_sub_add_left_eq_sub, ← sub_div]
      apply (div_le_div_iff_of_pos_right hp).2
      linarith
    have hab := sub_nonneg.mp ((div_nonneg hLpos.le hp.le).trans hstep)
    have hgap := permanentLogProfile_sub_lower
      (density_mem_denseRowInterval q.property.pos k.property) (ha i) (ha j) hab
    have hrate : 2 * (C / q.val) < ((L : ℝ) / q.val) / 4096 := by
      have hcast : (8192 * C) / (q.val : ℝ) < (L : ℝ) / q.val :=
        (div_lt_div_iff_of_pos_right hp).2 hL
      rw [mul_div_assoc] at hcast
      linarith
    have hi := (abs_le.mp (herror k i)).2
    have hj := (abs_le.mp (herror k j)).1
    linarith
  intro i j hij
  exact hstrict.injective (congrArg (fun n : ℕ =>
    Real.log (((q.val : ℝ) ^ q.val * (n : ℝ)) /
      ((q.val.factorial : ℝ) * (k.val : ℝ) ^ q.val))) hij)

/-- The quadratic lower bound for the number of actual binary-circulant permanent
values, conditional only on the quantitative normalized-log approximation. -/
theorem quadratic_lower_bound_of_quantitative_log_profile
    (h : QuantitativeLogProfileApproximation) :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      c * (q.val : ℝ) ^ 2 ≤ (primePermanentCount q : ℝ) := by
  obtain ⟨W, hW, N, hNW, hN⟩ := dense_families_of_quantitative_log_profile h
  refine ⟨1 / (8 * (W : ℝ)), by positivity, N, fun q hq => ?_⟩
  have hmod := Nat.mod_lt q.val hW
  have heq := Nat.mod_add_div q.val W
  have hWle : W ≤ q.val := hNW.trans hq
  have hWmul : W ≤ W * (q.val / W) := by
    have hge := (Nat.le_div_iff_mul_le hW).2 (by simpa using hWle : 1 * W ≤ q.val)
    simpa using Nat.mul_le_mul_left W hge
  have hp : q.val ≤ 2 * (W * (q.val / W)) := by omega
  have hd := four_mul_denseRowSums_card q.property.two_le
  have hc := dense_family_count q (q.val / W) (hN q hq)
  rw [← denseRowSums_card] at hc
  have hmul := Nat.mul_le_mul hp hd
  have hqbound : q.val ^ 2 ≤ 8 * W * primePermanentCount q := by
    calc
      q.val ^ 2 = q.val * q.val := sq _
      _ ≤ (2 * (W * (q.val / W))) * (4 * (denseRowSums q.val).card) := hmul
      _ = (8 * W) * ((q.val / W) * (denseRowSums q.val).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hc
  have hreal : (q.val : ℝ) ^ 2 ≤ 8 * (W : ℝ) * (primePermanentCount q : ℝ) := by
    exact_mod_cast hqbound
  rw [div_mul_eq_mul_div, one_mul]
  exact (div_le_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hreal)

end NemethSeberryShu
