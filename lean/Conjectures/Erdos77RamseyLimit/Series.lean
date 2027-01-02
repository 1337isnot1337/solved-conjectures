import Conjectures.Erdos77RamseyLimit.Area

/-!
# Consequences of the area identity

The series test, and the implication from a subexponential threshold gap to closeness of `A` and
`B` outside sets of logarithmic density zero.
-/

set_option linter.unusedSectionVars false

namespace Erdos77RamseyLimit

open Filter Topology Finset MeasureTheory

theorem lg_ratio {k : ℕ} (hk : 1 ≤ k) : lg ((q k : ℝ) / r k) = lg (q k) - lg (r k) :=
  lg_div (by exact_mod_cast one_le_q hk) (by exact_mod_cast one_le_r hk)

theorem lg_ratio_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ lg ((q k : ℝ) / r k) := by
  rw [lg_ratio hk]; exact sub_nonneg.2 (lg_r_le_lg_q hk)

theorem lg_two_eq : lg ((2 : ℕ) : ℝ) = 1 := by simp [lg]

/-- **The series test.**  The terms `k = 0` and `n = 0, 1` vanish by the conventions for division
by zero, so these are the series over `k ≥ 1` and `n ≥ 2`. -/
theorem series_test :
    Summable (fun k : ℕ => lg ((q k : ℝ) / r k) / (k : ℝ) ^ 2) ↔
    Summable (fun n : ℕ => |B n - A n| / (n * lg n)) := by
  obtain ⟨C, hC⟩ := area_identity
  have harea : ∀ M : ℕ, 4 ≤ M → |(∑ n ∈ Ioc 2 M, |B n - A n| / lg n * (lg n - lg (n - 1 : ℕ)))
      - ∑' k, areaTerm 1 (lg M) k| ≤ C := by
    intro M hM
    have h1 : 1 < lg M := by
      rw [← lg_two]; exact lg_lt (by norm_num) (by exact_mod_cast (by omega : 2 < M))
    have h2 := (hC 1 (lg M) le_rfl h1).2.1
    have h3 := integral_sum (fun n => |B n - A n| / lg n) (N := 2) (M := M) (by omega) (by omega)
    rw [lg_two_eq] at h3
    rwa [h3, div_one] at h2
  have h0k : ∀ k : ℕ, 0 ≤ lg ((q k : ℝ) / r k) / (k : ℝ) ^ 2 := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have := lg_ratio_nonneg hk; positivity
  have h0n : ∀ n : ℕ, 0 ≤ |B n - A n| / lg n := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hk
    · simp
    · exact div_nonneg (abs_nonneg _) (lg_nonneg (by exact_mod_cast hk))
  have h0n' : ∀ n : ℕ, 0 ≤ |B n - A n| / (n * lg n) := fun n => by
    have := h0n n
    have e : |B n - A n| / (n * lg n) = |B n - A n| / lg n / n := by rw [div_div, mul_comm]
    rw [e]; positivity
  constructor
  · intro hs
    refine summable_of_sum_range_le (c := (∑ n ∈ Icc 0 2, |B n - A n| / (n * lg n))
      + (C + ∑' k : ℕ, lg ((q k : ℝ) / r k) / (k : ℝ) ^ 2)) h0n' fun m => ?_
    have hM : 4 ≤ m + 4 := by omega
    have h1 : ∑ n ∈ range m, |B n - A n| / (n * lg n)
        ≤ ∑ n ∈ Icc 0 2, |B n - A n| / (n * lg n) + ∑ n ∈ Ioc 2 (m + 4), |B n - A n| / (n * lg n) := by
      rw [← sum_union (disjoint_left.2 fun n => by simp; omega)]
      exact sum_le_sum_of_subset_of_nonneg (fun n => by simp; omega) fun _ _ _ => h0n' _
    have h2 : ∑ n ∈ Ioc 2 (m + 4), |B n - A n| / (n * lg n)
        ≤ ∑ n ∈ Ioc 2 (m + 4), |B n - A n| / lg n * (lg n - lg (n - 1 : ℕ)) := by
      refine sum_le_sum fun n hn => ?_
      have := (step_length (n := n) (by simp at hn; omega)).1
      calc _ = |B n - A n| / lg n * (1 / n) := by rw [mul_one_div, div_div, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left this (h0n n)
    have h3 := (abs_le.1 (harea (m + 4) hM)).2
    have h4 : ∑' k, areaTerm 1 (lg (m + 4 : ℕ)) k ≤ ∑' k : ℕ, lg ((q k : ℝ) / r k) / (k : ℝ) ^ 2 := by
      have hle : ∀ k, areaTerm 1 (lg (m + 4 : ℕ)) k ≤ lg ((q k : ℝ) / r k) / (k : ℝ) ^ 2 := by
        intro k
        refine (areaTerm_le _ _ k).trans ?_
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · rw [← lg_ratio hk]
          have := lg_ratio_nonneg hk
          have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
          gcongr; nlinarith
      exact Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (areaTerm_nonneg _ _) hle hs) hs
    linarith
  · intro hs
    refine summable_of_sum_range_le (c := 2 * ((C + 3 * ∑' n : ℕ, |B n - A n| / (n * lg n)) + 1))
      h0k fun m => ?_
    obtain ⟨M, hM⟩ : ∃ M, M = 4 + ∑ k ∈ range m, q k := ⟨_, rfl⟩
    have hM4 : 4 ≤ M := by omega
    have hqM : ∀ k ∈ range m, q k ≤ M := fun k hk => by
      have := single_le_sum (f := q) (fun _ _ => Nat.zero_le _) hk; omega
    have h1b : 1 < lg M := by
      rw [← lg_two]; exact lg_lt (by norm_num) (by exact_mod_cast (by omega : 2 < M))
    have hsum := (hC 1 (lg M) le_rfl h1b).1
    have h1 : ∀ k ∈ range m, lg ((q k : ℝ) / r k) / (k : ℝ) ^ 2
        ≤ 2 * (areaTerm 1 (lg M) k + 1 / ((k : ℝ) * (k + 1))) := by
      intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp [areaTerm]
      have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hq1 : (1 : ℝ) ≤ q k := by exact_mod_cast one_le_q hk1
      have hr1 : (1 : ℝ) ≤ r k := by exact_mod_cast one_le_r hk1
      have hqb : lg (q k) ≤ lg M := lg_mono (by linarith) (by exact_mod_cast hqM k hk)
      have c1 : lg (q k) ≤ clamp 1 (lg M) (lg (q k)) := le_min hqb (le_max_right _ _)
      have c2 : clamp 1 (lg M) (lg (r k)) ≤ lg (r k) + 1 := by
        refine (min_le_right _ _).trans (max_le ?_ ?_) <;> linarith [lg_nonneg hr1]
      have c3 := lg_ratio_nonneg hk1
      calc _ ≤ 2 * (lg ((q k : ℝ) / r k) / ((k : ℝ) * (k + 1))) := by
            rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
            have : (k : ℝ) * (k + 1) ≤ 2 * k ^ 2 := by nlinarith
            nlinarith
        _ ≤ 2 * ((clamp 1 (lg M) (lg (q k)) - clamp 1 (lg M) (lg (r k)) + 1)
            / ((k : ℝ) * (k + 1))) := by
            gcongr; rw [lg_ratio hk1]; linarith
        _ = _ := by rw [areaTerm]; ring
    have h2 := sum_le_sum h1
    rw [← mul_sum, sum_add_distrib] at h2
    have h3 := hsum.sum_le_tsum (range m) fun k _ => areaTerm_nonneg _ _ k
    have h4 := summable_coef.sum_le_tsum (range m) fun k _ => by positivity
    rw [tsum_coef] at h4
    have h5 := (abs_le.1 (harea M hM4)).1
    have h6 : ∑ n ∈ Ioc 2 M, |B n - A n| / lg n * (lg n - lg (n - 1 : ℕ))
        ≤ 3 * ∑' n : ℕ, |B n - A n| / (n * lg n) := by
      refine le_trans (sum_le_sum fun n hn => ?_)
        ((mul_sum (Ioc 2 M) (fun n : ℕ => |B n - A n| / (n * lg n)) 3).symm.le.trans ?_)
      · have := (step_length (n := n) (by simp at hn; omega)).2
        calc _ ≤ |B n - A n| / lg n * (3 / n) := mul_le_mul_of_nonneg_left this (h0n n)
          _ = _ := by rw [mul_comm (n : ℝ), ← div_div]; ring
      · gcongr; exact hs.sum_le_tsum _ fun n _ => h0n' n
    linarith

/-- The first of the three equivalent conditions: `log (q(k) / r(k)) = o(k)`. -/
def SubexponentialGap : Prop :=
  (fun k : ℕ => lg ((q k : ℝ) / r k)) =o[atTop] (fun k : ℕ => (k : ℝ))

/-- The second condition: for each `δ > 0`, the orders at which `|A(n) - B(n)| > δ` have
logarithmic density zero. -/
def CloseInDensity : Prop := ∀ δ > 0, LogDensityZero {n | δ < |A n - B n|}

theorem abs_BA_le (n : ℕ) : |B n - A n| ≤ 18 := by
  rw [abs_le]; constructor <;> linarith [A_nonneg n, B_nonneg n, A_le n, B_le n]

/-- Under a subexponential gap the plain integral of `|B - A|` up to `Y` is `o(Y)`. -/
theorem small_integral (hgap : SubexponentialGap) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ Y : ℝ in atTop, ∫ x in (1 : ℝ)..Y, |B (nx x) - A (nx x)| ≤ ε * Y := by
  obtain ⟨C, hC⟩ := area_identity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ε / 54 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = ε * κ / 162 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hη0 : 0 < η := by rw [hη]; positivity
  have hκ1 : κ < 1 := by rw [hκ]; linarith
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hgap.bound hη0)
  have t1 : ∀ c : ℝ, ∀ᶠ Y : ℝ in atTop, c ≤ Y := fun c => eventually_ge_atTop c
  filter_upwards [t1 1, t1 (1 / κ), t1 (3 * (K + 1) / κ), t1 (9 / κ), t1 (6 * |C| / (κ * ε))]
    with Y h1 h2 h3 h4 h5
  have e0 : 1 ≤ κ * Y := by rw [div_le_iff₀ hκ0] at h2; linarith
  have e1 : 3 * ((K : ℝ) + 1) ≤ κ * Y := by rw [div_le_iff₀ hκ0] at h3; linarith
  have e2 : 9 ≤ κ * Y := by rw [div_le_iff₀ hκ0] at h4; linarith
  have e3 : 6 * |C| ≤ κ * ε * Y := by rw [div_le_iff₀ (by positivity)] at h5; linarith
  have hab : κ * Y < Y := by nlinarith
  obtain ⟨hs, harea, -⟩ := hC (κ * Y) Y e0 hab
  have iφ := fun a b => int_nx (fun n => |B n - A n|) a b
  have iψ := fun a b => int_nx (fun n => |B n - A n| / lg n) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (iφ 1 (κ * Y)) (iφ (κ * Y) Y)]
  have p1 : ∫ x in (1 : ℝ)..(κ * Y), |B (nx x) - A (nx x)| ≤ 18 * (κ * Y) := by
    calc _ ≤ ∫ x in (1 : ℝ)..(κ * Y), (18 : ℝ) :=
          intervalIntegral.integral_mono_on e0 (iφ _ _) intervalIntegrable_const fun x _ => abs_BA_le _
      _ = (κ * Y - 1) * 18 := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ _ := by linarith
  have p2 : ∫ x in (κ * Y)..Y, |B (nx x) - A (nx x)|
      ≤ (Y + 1) * ∫ x in (κ * Y)..Y, |B (nx x) - A (nx x)| / lg (nx x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab.le (iφ _ _) ((iψ _ _).const_mul _) fun x hx => ?_
    have hx1 : 1 ≤ x := e0.trans hx.1
    have h6 := lg_nx_le hx1
    have h7 := le_lg_nx x
    have h8 : 0 < lg (nx x) := by linarith
    rw [mul_div_assoc', le_div_iff₀ h8, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [hx.2]) (abs_nonneg _)
  -- only the indices of order `Y` contribute to the truncated series
  have p3 : ∑' k, areaTerm (κ * Y) Y k ≤ 27 * η / κ := by
    have hterm : ∀ k, areaTerm (κ * Y) Y k
        ≤ if k ∈ range (⌊5 * Y + 3⌋₊ + 1) then 3 * η / (κ * Y) else 0 := by
      intro k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [areaTerm]; split_ifs <;> simp; positivity
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      by_cases hbig : 5 * Y + 3 < k
      · have h6 : 3 ≤ k := by
          have : (3 : ℝ) ≤ k := by linarith
          exact_mod_cast this
        have h7 := lg_r_ge h6
        have h8 := lg_r_le_lg_q hk
        have c : ∀ t, Y ≤ t → clamp (κ * Y) Y t = Y := fun t ht => min_eq_left (ht.trans (le_max_right _ _))
        rw [areaTerm, c _ (by linarith), c _ (by linarith)]
        simp only [sub_self, zero_div]; split_ifs <;> positivity
      rw [ite_eq_left (by rw [mem_range]; exact Nat.lt_succ_of_le (Nat.le_floor (not_lt.1 hbig)))]
      by_cases hsm : 3 * (k : ℝ) ≤ κ * Y
      · have h7 := lg_q_le k hk
        have h8 := lg_r_le_lg_q hk
        have c : ∀ t, t ≤ κ * Y → clamp (κ * Y) Y t = κ * Y := fun t ht => by
          rw [clamp, max_eq_left ht, min_eq_right hab.le]
        rw [areaTerm, c _ (by linarith), c _ (by linarith)]
        simp only [sub_self, zero_div]; positivity
      · have h6 := hK k (by
          have : (K : ℝ) ≤ k := by linarith
          exact_mod_cast this)
        rw [Real.norm_of_nonneg (lg_ratio_nonneg hk), Real.norm_of_nonneg hk0.le, lg_ratio hk] at h6
        refine (areaTerm_le _ _ k).trans ?_
        have hsm := not_le.1 hsm
        calc _ ≤ η * k / ((k : ℝ) * (k + 1)) := by gcongr
          _ = η / (k + 1) := by field_simp
          _ ≤ η / (κ * Y / 3) := by gcongr; linarith
          _ = _ := by field_simp
    have hfin : Summable (fun k => if k ∈ range (⌊5 * Y + 3⌋₊ + 1) then 3 * η / (κ * Y) else 0) :=
      summable_of_ne_finset_zero (s := range (⌊5 * Y + 3⌋₊ + 1)) fun k hk => ite_eq_right hk
    refine (Summable.tsum_le_tsum hterm hs hfin).trans ?_
    rw [tsum_eq_sum (s := range (⌊5 * Y + 3⌋₊ + 1)) fun k hk => ite_eq_right hk, sum_ite_mem,
      inter_self, sum_const, card_range, nsmul_eq_mul]
    have h6 : ((⌊5 * Y + 3⌋₊ + 1 : ℕ) : ℝ) ≤ 9 * Y := by
      have := Nat.floor_le (show 0 ≤ 5 * Y + 3 by linarith)
      push_cast; linarith
    calc _ ≤ 9 * Y * (3 * η / (κ * Y)) := by gcongr
      _ = _ := by field_simp; ring
  have p4 := (abs_le.1 harea).2
  have p5 : C / (κ * Y) ≤ |C| / (κ * Y) := by gcongr; exact le_abs_self C
  have p6 : (Y + 1) * (∫ x in (κ * Y)..Y, |B (nx x) - A (nx x)| / lg (nx x))
      ≤ (2 * Y) * (|C| / (κ * Y) + 27 * η / κ) := by
    have h0 : 0 ≤ |C| / (κ * Y) + 27 * η / κ := by positivity
    calc _ ≤ (Y + 1) * (|C| / (κ * Y) + 27 * η / κ) := by gcongr; linarith
      _ ≤ _ := by gcongr; linarith
  have p7 : (2 * Y) * (|C| / (κ * Y) + 27 * η / κ) = 2 * |C| / κ + 54 * η * Y / κ := by field_simp; ring
  have p8 : 54 * η * Y / κ = ε * Y / 3 := by rw [hη]; field_simp; ring
  have p9 : 2 * |C| / κ ≤ ε * Y / 3 := by rw [div_le_iff₀ hκ0]; nlinarith
  have p10 : 18 * (κ * Y) = ε * Y / 3 := by rw [hκ]; ring
  linarith

/-- A subexponential threshold gap makes the two statistics close in logarithmic density. -/
theorem close_of_gap (hgap : SubexponentialGap) : CloseInDensity := by
  intro δ hδ
  refine logDensityZero_of fun ε hε => ⟨2, ?_⟩
  have hη : 0 < min 1 (δ * ε) := lt_min one_pos (by positivity)
  filter_upwards [tendsto_lg_nat.eventually (small_integral hgap hη (min_le_left _ _)),
    eventually_ge_atTop 4] with M h1 hM _
  have h3 := integral_sum (fun n => |B n - A n|) (N := 2) (M := M) (by omega) (by omega)
  rw [lg_two_eq] at h3
  rw [h3] at h1
  have hlM : 0 ≤ lg M := lg_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have h4 : ∑ n ∈ (Icc 1 M).filter (· ∈ {n | δ < |A n - B n|}), (1 : ℝ) / n
      ≤ ∑ n ∈ Icc (1 : ℕ) 2, (1 : ℝ) / n
        + ∑ n ∈ (Ioc 2 M).filter (· ∈ {n | δ < |A n - B n|}), (1 : ℝ) / n := by
    rw [← sum_union (disjoint_left.2 fun n => by simp; omega)]
    refine sum_le_sum_of_subset_of_nonneg (fun n => ?_) fun _ _ _ => by positivity
    simp only [mem_filter, mem_union, mem_Icc, mem_Ioc]
    rintro ⟨h, h'⟩
    by_cases h2 : n ≤ 2
    · exact .inl ⟨h.1, h2⟩
    · exact .inr ⟨⟨by omega, h.2⟩, h'⟩
  have h5 : ∑ n ∈ Icc (1 : ℕ) 2, (1 : ℝ) / n ≤ 2 := by
    rw [show Icc (1 : ℕ) 2 = {1, 2} from rfl]; norm_num
  have h6 : ∑ n ∈ (Ioc 2 M).filter (· ∈ {n | δ < |A n - B n|}), (1 : ℝ) / n
      ≤ 1 / δ * ∑ n ∈ Ioc 2 M, |B n - A n| * (lg n - lg (n - 1 : ℕ)) := by
    rw [mul_sum]
    refine le_trans (sum_le_sum fun n hn => ?_) (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) fun n hn _ => ?_)
    · simp only [mem_filter, mem_Ioc, Set.mem_ofPred_eq] at hn
      have h7 := (step_length (n := n) (by omega)).1
      have h8 := hn.2
      rw [abs_sub_comm] at h8
      calc (1 : ℝ) / n ≤ lg n - lg (n - 1 : ℕ) := h7
        _ = 1 / δ * (δ * (lg n - lg (n - 1 : ℕ))) := by field_simp
        _ ≤ _ := by gcongr; exact le_trans (by positivity) h7
    · have h7 := (step_length (n := n) (by simp at hn; omega)).1
      have : 0 ≤ lg n - lg (n - 1 : ℕ) := le_trans (by positivity) h7
      positivity
  have h7 : 1 / δ * ∑ n ∈ Ioc 2 M, |B n - A n| * (lg n - lg (n - 1 : ℕ)) ≤ ε * lg M := by
    calc _ ≤ 1 / δ * (min 1 (δ * ε) * lg M) := by gcongr
      _ ≤ 1 / δ * (δ * ε * lg M) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  exact h4.trans (add_le_add h5 (h6.trans h7))

end Erdos77RamseyLimit
