import Conjectures.MubayiInitialInterval.Realize

/-!
# The values fill an interval starting at one

For a fixed cycle length the values of the words fill an interval. Consecutive cycle lengths give
overlapping intervals, and the intervals shrink to one.
-/

set_option linter.unusedSectionVars false

open Finset Filter Topology

namespace MubayiInitialInterval

/-! ## One cycle length -/

theorem eff_ok {p : List ℕ} (hp : Digits p) {e : ℝ} (he : ER e) : EOK fun s => eff p s e :=
  fun _ hs => eff_ER hs he hp

theorem digits_snoc {p : List ℕ} (hp : Digits p) {d : ℕ} (h1 : 10 ≤ d) (h2 : d ≤ 48) :
    Digits (p ++ [d]) := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact hp x h
  · rw [List.mem_singleton.1 h]; exact ⟨h1, h2⟩

theorem digits_one {d : ℕ} (h1 : 10 ≤ d) (h2 : d ≤ 48) : Digits [d] := by
  intro x hx; rw [List.mem_singleton.1 hx]; exact ⟨h1, h2⟩

/-- Greedy choice of leaf counts. -/
theorem words {m : ℕ} {t : ℝ} (h1 : VV m (fun _ => 8) ≤ t) (h2 : t ≤ VV m fun _ => 7 / 4) (k : ℕ) :
    ∃ p, Digits p ∧ p.length = k ∧ VV m (fun s => eff p s 8) ≤ t ∧
      t ≤ VV m fun s => eff p s (7 / 4) := by
  induction k with
  | zero => exact ⟨[], fun _ h => by simp at h, rfl, h1, h2⟩
  | succ k ih =>
    obtain ⟨p, hp, hl, h3, h4⟩ := ih
    have h48 : t ≤ VV m fun s => eff (p ++ [48]) s (7 / 4) := by
      refine h4.trans (VV_anti (eff_ok (digits_snoc hp (by norm_num) le_rfl) er_seven_fourths)
        fun s hs => ?_)
      rw [eff_append]
      exact eff_mono hs (eff_ER hs er_seven_fourths (digits_one (by norm_num) le_rfl))
        er_seven_fourths (last_child hs) hp
    have hex : ∃ d, 10 ≤ d ∧ t ≤ VV m fun s => eff (p ++ [d]) s (7 / 4) := ⟨48, by norm_num, h48⟩
    classical
    have hd := Nat.find_spec hex
    have hle : Nat.find hex ≤ 48 := Nat.find_min' hex ⟨by norm_num, h48⟩
    have hmin := fun n (hn : n < Nat.find hex) => Nat.find_min hex hn
    generalize Nat.find hex = d at hd hle hmin
    refine ⟨p ++ [d], digits_snoc hp hd.1 hle, by simp [hl], ?_, hd.2⟩
    rcases hd.1.eq_or_lt with h | h
    · subst h
      refine le_trans (VV_anti (eff_ok hp er_eight) fun s hs => ?_) h3
      rw [eff_append]
      exact eff_mono hs er_eight (eff_ER hs er_eight (digits_one le_rfl (by norm_num)))
        (first_child hs) hp
    · obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
      have hc : 10 ≤ c := by omega
      have h5 := hmin c (by omega)
      rw [not_and, not_le] at h5
      refine le_trans (VV_anti (eff_ok (digits_snoc hp hc (by omega)) er_seven_fourths)
        fun s hs => ?_) (h5 hc).le
      rw [eff_append, eff_append]
      exact eff_mono hs (eff_ER hs er_seven_fourths (digits_one hc (by omega)))
        (eff_ER hs er_eight (digits_one (by omega) hle)) (child_overlap hs c) hp

/-- The values at words are dense in the interval for a fixed cycle length. -/
theorem dense_words {m : ℕ} {x t : ℝ} (h1 : VV m (fun _ => 8) ≤ t)
    (h2 : t ≤ VV m fun _ => 7 / 4) (hx : x < t) :
    ∃ p, Digits p ∧ x < VV m (EW p) ∧ VV m (EW p) ≤ t := by
  have hq : Tendsto (fun k : ℕ => 2 ^ 17 * (((24 / 25 : ℝ) ^ 2) ^ k * 10)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (24 / 25 : ℝ) ^ 2) (by norm_num)
      (by norm_num)).mul_const 10).const_mul (2 ^ 17 : ℝ)
    simpa using this
  obtain ⟨k, hk⟩ := (hq.eventually_lt_const (sub_pos.2 hx)).exists
  obtain ⟨p, hp, hl, h3, h4⟩ := words h1 h2 k
  refine ⟨p, hp, ?_, ?_⟩
  · have := VV_lip (m := m) (eff_ok hp er_seven_fourths) (EW_ok hp)
      (δ := ((24 / 25 : ℝ) ^ 2) ^ k * 10)
      (fun s hs => eff_mono hs er_seven_fourths hs.er (by have := hs.1; linarith) hp)
      (fun s hs => hl ▸ eff_sub_le hs er_seven_fourths hs.er (by have := hs.1; linarith) hp)
    linarith
  · exact (VV_anti (eff_ok hp er_eight) fun s hs =>
      eff_mono hs er_eight hs.er (by have := hs.1; linarith) hp).trans h3

/-! ## Comparison of consecutive cycle lengths -/

/-- Scaling of the component bound near the all-one coefficients. -/
theorem Bf_scale {θ : JJ → ℝ} (hb : Box θ) {δ e : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (h : ∀ j, |θ j - 1| ≤ δ) (he : 0 < e) :
    Bf θ e ≤ (1 + δ) ^ 3 / (1 - δ) ^ 2 * Bf (fun _ => 1) e := by
  set K := (1 + δ) ^ 3 / (1 - δ) ^ 2 with hK
  have hd : 0 < 1 - δ := by linarith
  have hKd : 1 + δ ≤ K := by
    rw [hK, le_div_iff₀ (by positivity)]
    have a1 : (1 - δ) ^ 2 ≤ 1 := pow_le_one₀ hd.le (by linarith)
    have a2 : 1 ≤ (1 + δ) ^ 2 := one_le_pow₀ (by linarith)
    calc (1 + δ) * (1 - δ) ^ 2 ≤ (1 + δ) * (1 + δ) ^ 2 :=
          mul_le_mul_of_nonneg_left (a1.trans a2) (by linarith)
      _ = _ := by ring
  have hj : ∀ j, θ j ≤ K := fun j => by have := (abs_le.1 (h j)).2; linarith
  have hj2 : ∀ j, 1 - δ ≤ θ j := fun j => by have := (abs_le.1 (h j)).1; linarith
  have e1 : (∑ l, ∑ τ, muC θ l τ) ≤ K * ∑ l, ∑ τ, muC (fun _ => 1) l τ := by
    simp only [mul_sum, muC, mul_one]
    exact sum_le_sum fun l _ => sum_le_sum fun τ _ => sum_le_sum fun i _ => hj _
  have e2 : gaC θ ≤ K * gaC fun _ => 1 := by
    simp only [mul_sum, gaC, mul_one]
    exact sum_le_sum fun i _ => hj _
  have e3 : (1 - δ) * nuC (fun _ => 1) ≤ nuC θ := by
    simp only [mul_sum, nuC, mul_one]
    exact sum_le_sum fun i _ => hj2 _
  have e4 : rootT (nuC θ) (beC θ) e ≤ K * rootT (nuC fun _ => 1) (beC fun _ => 1) e := by
    have b1 : beC (fun _ => 1) = 1 := rfl
    have b2 : beC θ ≤ 1 + δ := by have := (abs_le.1 (h (.inr (.inr (.inr ()))))).2; unfold beC; linarith
    have b3 : 1 - δ ≤ beC θ := hj2 _
    obtain ⟨c1, c2, -⟩ := box_facts box_one
    have c3 := (box_facts hb).1
    rw [b1]
    unfold rootT
    have k1 : ((1 - δ) * (nuC (fun _ => 1) * e + 1)) ^ 2 ≤ (nuC θ * e + beC θ) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have := mul_le_mul_of_nonneg_right e3 he.le
      linarith
    have k2 : beC θ ^ 3 ≤ (1 + δ) ^ 3 := pow_le_pow_left₀ (by linarith) b2 3
    calc 4 * beC θ ^ 3 / (9 * (nuC θ * e + beC θ) ^ 2)
        ≤ 4 * (1 + δ) ^ 3 / (9 * ((1 - δ) * (nuC (fun _ => 1) * e + 1)) ^ 2) := by gcongr
      _ = _ := by rw [hK]; field_simp
  rw [Bf_eq, Bf_eq]
  linarith

theorem Bf_one_ge {e : ℝ} (he : 0 < e) : 1 ≤ Bf (fun _ => 1) e := by
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := box_facts box_one
  have h6 := rootT_pos b1 b2 he
  rw [Bf_eq]
  have b6 : 0 ≤ ∑ l, ∑ τ, muC (fun _ => 1) l τ := sum_nonneg fun l _ =>
    sum_nonneg fun τ _ => le_trans (by positivity) (b5 l τ)
  have b7 : gaC (fun _ => 1) = N2 := by simp [gaC]
  have b8 : (1:ℝ) ≤ N2 := by norm_num [N2]
  linarith

theorem Bf_gap : Bf (fun _ => 1) 8 < Bf (fun _ => 1) (7 / 4) := by
  obtain ⟨b1, b2, -⟩ := box_facts box_one
  have : rootT (nuC fun _ => 1) (beC fun _ => 1) 8 < rootT (nuC fun _ => 1) (beC fun _ => 1) (7 / 4) := by
    unfold rootT
    gcongr
    norm_num
  unfold Bf; linarith

/-- Near-optimal points are localized, and their gain factor is almost at most that of the test
point. -/
theorem localized {δ : ℝ} (hδ : 0 < δ) : ∃ M : ℕ, ∀ m ≥ M, ∀ E, EOK E → ∀ z ∈ Om m,
    Obj m E z ≤ 1 + g0 m ∨ (∀ j, |th z j - 1| ≤ δ) ∧ gf z ≤ (1 + δ) * g0 m := by
  obtain ⟨N, -, hN⟩ := Pt.localize (J := JJ) hδ
  refine ⟨N, fun m hm E hE z hz => ?_⟩
  rcases le_total (Obj m E z) (1 + g0 m) with h | h
  · exact Or.inl h
  · right
    obtain ⟨-, h2, h3⟩ := hN (QQ + m) (by omega) (iota m) (iota_inj m) z hz.1 _ (gain_le hE hz) h
    refine ⟨h2, ?_⟩
    have hQ := cardR
    have hn := nr_pos m
    change _ ≤ (1 + δ) / (4 * nr m ^ 3) at h3
    have e1 : gf z = z.v * z.U * z.D ^ 3 / (27 * Fintype.card JJ) := by unfold gf; field_simp; norm_num
    have e2 : (1 + δ) * g0 m = (1 + δ) / (4 * nr m ^ 3) / (27 * Fintype.card JJ) := by
      unfold g0; field_simp; norm_num
    rw [e1, e2]
    gcongr

theorem nr_succ (m : ℕ) : nr (m + 1) = nr m + 1 := by unfold nr; push_cast; ring

theorem nr_ge (m : ℕ) : (m:ℝ) ≤ nr m := by unfold nr; push_cast; linarith [(Nat.cast_nonneg QQ : (0:ℝ) ≤ QQ)]

theorem overlap : ∃ M : ℕ, ∀ m ≥ M, VV m (fun _ => 8) ≤ VV (m + 1) fun _ => 7 / 4 := by
  set b8 := Bf (fun _ => 1) 8 with hb8
  set b7 := Bf (fun _ => 1) (7 / 4) with hb7
  have hgap : b8 < b7 := Bf_gap
  have hb1 : 1 ≤ b8 := Bf_one_ge (by norm_num)
  obtain ⟨δ, hδ0, hδ1, hδ2, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      (1 + δ) * ((1 + δ) ^ 3 / (1 - δ) ^ 2 * b8) * (1 + δ) ^ 3 < b7 ∧ (1 + δ) ^ 3 < b7 := by
    have c1 : ContinuousAt (fun t : ℝ => (1 + t) * ((1 + t) ^ 3 / (1 - t) ^ 2 * b8) * (1 + t) ^ 3)
        0 := by
      have : ContinuousAt (fun t : ℝ => (1 + t) ^ 3 / (1 - t) ^ 2) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
      fun_prop
    have c2 : ContinuousAt (fun t : ℝ => (1 + t) ^ 3) 0 := by fun_prop
    have d1 := c1.eventually_lt_const (u := b7) (by norm_num; exact hgap)
    have d2 := c2.eventually_lt_const (u := b7) (by norm_num; linarith)
    have d3 : ∀ᶠ t : ℝ in 𝓝 0, t < 1 := gt_mem_nhds one_pos
    have d4 := ((d1.and d2).and d3).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    obtain ⟨t, ht, ht0⟩ := (d4.and self_mem_nhdsWithin).exists
    exact ⟨t, ht0, ht.2, ht.1.1, ht.1.2⟩
  obtain ⟨M, hM⟩ := localized hδ0
  obtain ⟨M2, hM2⟩ := exists_nat_gt (1 / δ)
  refine ⟨max M M2, fun m hm => ?_⟩
  have hm1 : M ≤ m := (le_max_left _ _).trans hm
  have hm2 : (M2:ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
  have hn := nr_pos m
  have hQ := cardR
  have hg := g0_pos (m + 1)
  have hgg : g0 m ≤ (1 + δ) ^ 3 * g0 (m + 1) := by
    have h1 : nr (m + 1) ≤ (1 + δ) * nr m := by
      rw [nr_succ]
      have h2 : 1 / δ ≤ nr m := by linarith [nr_ge m]
      rw [div_le_iff₀ hδ0] at h2
      linarith
    have hn1 := nr_pos (m + 1)
    have h3 := pow_le_pow_left₀ hn1.le h1 3
    unfold g0
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * (108 * Fintype.card JJ * nr (m + 1) ^ 3)
        ≤ 1 * (108 * Fintype.card JJ * ((1 + δ) * nr m) ^ 3) := by gcongr
      _ = _ := by ring
  have hlow := VV_ge_test (m := m + 1) (E := fun _ => 7 / 4) fun _ _ => er_seven_fourths
  refine le_trans (VV_le fun z hz => ?_) hlow
  change _ ≤ 1 + g0 (m + 1) * b7
  rcases hM m hm1 (fun _ => 8) (fun _ _ => er_eight) z hz with h | ⟨h1, h2⟩
  · have := mul_le_mul_of_nonneg_right hδ3.le hg.le
    linarith
  · have h3 := Bf_scale hz.2.2 hδ0 hδ1 h1 (e := 8) (by norm_num)
    have h4 := Pt.base_le_one hz.1 (iota_inj m)
    have hd : 0 < 1 - δ := by linarith
    have h5 : gf z * Bf (th z) 8 ≤ (1 + δ) * ((1 + δ) ^ 3 * g0 (m + 1))
        * ((1 + δ) ^ 3 / (1 - δ) ^ 2 * b8) := by
      refine mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left hgg (by linarith))) h3
        (Bf_pos hz.2.2 (by norm_num)).le (by positivity)
    have h6 := mul_le_mul_of_nonneg_right hδ2.le hg.le
    unfold Obj
    calc _ ≤ 1 + _ := add_le_add h4 h5
      _ = 1 + (1 + δ) * ((1 + δ) ^ 3 / (1 - δ) ^ 2 * b8) * (1 + δ) ^ 3 * g0 (m + 1) := by ring
      _ ≤ _ := by linarith

/-- The intervals shrink to one. -/
theorem shrink {x : ℝ} (hx : 1 < x) : ∃ M : ℕ, ∀ m ≥ M, VV m (fun _ => 7 / 4) < x := by
  obtain ⟨M, hM⟩ := localized one_pos
  obtain ⟨M2, hM2⟩ := exists_nat_gt (1 / (x - 1))
  have hx0 : 0 < x - 1 := by linarith
  refine ⟨max M (M2 + 1), fun m hm => ?_⟩
  have hm1 : M ≤ m := (le_max_left _ _).trans hm
  have hm2 : ((M2 + 1 : ℕ):ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
  push_cast at hm2
  have hn := nr_pos m
  have hQ := cardR
  have hn2 := nr_ge m
  have hg := g0_pos m
  have hn1 : 1 ≤ nr m := by have : (0:ℝ) ≤ M2 := Nat.cast_nonneg _; linarith
  have hsm : 2 * g0 m * Fintype.card JJ < x - 1 := by
    have e : 2 * g0 m * Fintype.card JJ = 1 / (54 * nr m ^ 3) := by unfold g0; field_simp; norm_num
    rw [e, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hx0] at hM2
    have h1 : nr m ≤ 54 * nr m ^ 3 := by
      have := le_self_pow₀ hn1 (n := 3) (by norm_num)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hx0.le
    have h3 := mul_le_mul_of_nonneg_left (hm2.trans hn2) hx0.le
    linarith
  refine lt_of_le_of_lt (VV_le (b := 1 + 2 * g0 m * Fintype.card JJ) fun z hz => ?_) (by linarith)
  rcases hM m hm1 (fun _ => 7 / 4) (fun _ _ => er_seven_fourths) z hz with h | ⟨-, h2⟩
  · have := mul_le_mul_of_nonneg_left hQ hg.le
    linarith
  · have h3 := gain_le (E := fun _ => 7 / 4) (fun _ _ => er_seven_fourths) hz
    have h4 := Pt.base_le_one hz.1 (iota_inj m)
    have h5 := mul_le_mul_of_nonneg_right h2 (by linarith : (0:ℝ) ≤ Fintype.card JJ)
    rw [gf_card] at h5
    unfold Obj; linarith

/-- **The relative Lagrangians of finite simple 5-graphs are dense in an interval `(1, 1 + ε]`.** -/
theorem five_dense : ∃ ε : ℝ, 0 < ε ∧ ∀ x y, 1 < x → x < y → y ≤ 1 + ε → Approx 5 x y := by
  obtain ⟨M1, h1⟩ := approx_word
  obtain ⟨M2, h2⟩ := overlap
  set M := max M1 M2
  have hpos : 1 < VV M fun _ => 7 / 4 := by
    have h3 := VV_ge_test (m := M) (E := fun _ => 7 / 4) fun _ _ => er_seven_fourths
    have h4 := mul_pos (g0_pos M) (Bf_pos box_one (e := 7 / 4) (by norm_num))
    exact lt_of_lt_of_le (by linarith) h3
  refine ⟨VV M (fun _ => 7 / 4) - 1, by linarith, fun x y hx hxy hy => ?_⟩
  obtain ⟨L, hL⟩ := shrink (hx.trans hxy)
  have hex : ∃ k, VV (M + k) (fun _ => 7 / 4) < y := ⟨L, hL _ (by omega)⟩
  classical
  have hk := Nat.find_spec hex
  have hmin := fun n (hn : n < Nat.find hex) => Nat.find_min hex hn
  generalize Nat.find hex = k at hk hmin
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    subst h; rw [add_zero] at hk; linarith
  have h5 := not_lt.1 (hmin c (by omega))
  have hM1 : M1 ≤ M := le_max_left _ _
  have hM2 : M2 ≤ M := le_max_right _ _
  have h6 := h2 (M + c) (by omega)
  obtain ⟨p, hp, h7, h8⟩ := dense_words (h6.trans hk.le) h5 hxy
  exact h1 (M + c) (by omega) p hp x y h7 h8

end MubayiInitialInterval
