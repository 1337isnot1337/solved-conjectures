import Conjectures.HallTenenbaumMinimum.Poisson

/-!
# Hall–Tenenbaum minimum: the exponential moment of a minimum of Poisson variables

For `a i > 0` let `u > 0` solve `∑ max 0 (log (u / a i)) / a i = 1`. For independent Poisson
variables `P i` of mean `L` the expectation of `exp (min a i P i)` has order
`exp (γ L) L ^ (-(s - 1) / 2)`, where `s` counts the indices with `a i < u` and
`γ = ∑ (u / a i - 1)` over these indices (`mean_exp_min_bounds`).
-/

namespace HallTenenbaumMinimum

open Finset

variable {ι : Type*} [Fintype ι]

/-- The left side of equation (2) of the written proof. -/
noncomputable def tiltSum (a : ι → ℝ) (u : ℝ) : ℝ := ∑ i, max 0 (Real.log (u / a i)) / a i

/-- The indices `i` with `a i < u`. -/
noncomputable def active (a : ι → ℝ) (u : ℝ) : Finset ι := univ.filter (fun i => a i < u)

/-- The exponent `γ = ∑_{a i < u} (u / a i - 1)`. -/
noncomputable def gammaExp (a : ι → ℝ) (u : ℝ) : ℝ := ∑ i ∈ active a u, (u / a i - 1)

/-- The function `exp (min a i m i)`. -/
noncomputable def expMin [Nonempty ι] (a : ι → ℝ) (m : ι → ℕ) : ℝ :=
  Real.exp (univ.inf' univ_nonempty (fun i => a i * (m i : ℝ)))

/-- The tilt `θ i`. -/
noncomputable def theta (a : ι → ℝ) (u : ℝ) (i : ι) : ℝ := max 0 (Real.log (u / a i)) / a i

/-- The factor `z i` of the mean after the tilt. -/
noncomputable def tiltMean (a : ι → ℝ) (u : ℝ) (i : ι) : ℝ := max 1 (u / a i)

omit [Fintype ι] in
theorem tiltMean_eq {a : ι → ℝ} {u : ℝ} (ha : ∀ i, 0 < a i) (hu : 0 < u) (i : ι) :
    tiltMean a u i = Real.exp (theta a u i * a i) := by
  have h0 : 0 < u / a i := div_pos hu (ha i)
  unfold tiltMean theta
  rw [div_mul_cancel₀ _ (ha i).ne']
  rcases le_total 1 (u / a i) with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_nonneg h), Real.exp_log h0]
  · rw [max_eq_left h, max_eq_left (Real.log_nonpos h0.le h), Real.exp_zero]

omit [Fintype ι] in
theorem theta_nonneg {a : ι → ℝ} {u : ℝ} (ha : ∀ i, 0 < a i) (i : ι) : 0 ≤ theta a u i :=
  div_nonneg (le_max_left _ _) (ha i).le

omit [Fintype ι] in
theorem theta_pos_iff {a : ι → ℝ} {u : ℝ} (ha : ∀ i, 0 < a i) (hu : 0 < u) (i : ι) :
    0 < theta a u i ↔ a i < u := by
  have h0 : 0 < u / a i := div_pos hu (ha i)
  unfold theta
  rw [div_pos_iff_of_pos_right (ha i), lt_max_iff]
  simp only [lt_irrefl, false_or]
  rw [Real.log_pos_iff h0.le, one_lt_div (ha i)]

theorem sum_tiltMean {a : ι → ℝ} {u : ℝ} (ha : ∀ i, 0 < a i) :
    ∑ i, (tiltMean a u i - 1) = gammaExp a u := by
  unfold gammaExp active
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  unfold tiltMean
  split_ifs with h
  · rw [max_eq_right ((one_le_div (ha i)).2 h.le)]
  · rw [max_eq_left ((div_le_one (ha i)).2 (not_lt.1 h))]; simp

/-- Equation (5) of the written proof, term by term. -/
theorem tilt_identity [Nonempty ι] {a : ι → ℝ} {u : ℝ} (ha : ∀ i, 0 < a i) (hu : 0 < u) (L : ℝ)
    (m : ι → ℕ) :
    (∏ i, pmass L (m i)) * expMin a m = Real.exp (gammaExp a u * L) *
      ((∏ i, pmass (tiltMean a u i * L) (m i)) *
        Real.exp (univ.inf' univ_nonempty (fun i => a i * (m i : ℝ)) -
          ∑ i, theta a u i * (a i * (m i : ℝ)))) := by
  have h1 : ∀ i, pmass L (m i) = Real.exp ((tiltMean a u i - 1) * L) *
      (pmass (tiltMean a u i * L) (m i) * Real.exp (-(theta a u i * (a i * (m i : ℝ))))) := by
    intro i
    unfold pmass
    have e1 : Real.exp (-L) = Real.exp ((tiltMean a u i - 1) * L) *
        Real.exp (-(tiltMean a u i * L)) := by rw [← Real.exp_add]; congr 1; ring
    have e2 : (tiltMean a u i) ^ m i * Real.exp (-(theta a u i * (a i * (m i : ℝ)))) = 1 := by
      rw [tiltMean_eq ha hu, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]; ring
    rw [e1, mul_pow]
    calc _ = Real.exp ((tiltMean a u i - 1) * L) * Real.exp (-(tiltMean a u i * L)) * L ^ m i /
          (m i).factorial * 1 := by ring
      _ = _ := by rw [← e2]; ring
  simp_rw [h1]
  rw [prod_mul_distrib, prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum, ← sum_mul,
    sum_tiltMean ha, sub_eq_add_neg, Real.exp_add, sum_neg_distrib]
  unfold expMin
  ring

theorem geom_dist_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {c a w : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hw : 0 ≤ w) (hr : r = Real.exp (-(c * a))) (N : ℕ) :
    ∑ n ∈ range N, Real.exp (-(c * |a * n - w|)) ≤ 2 / (1 - r) := by
  set n₀ := ⌊w / a⌋₊
  have h1 : (n₀ : ℝ) * a ≤ w := (le_div_iff₀ ha).1 (Nat.floor_le (by positivity))
  have h2 : w < ((n₀ : ℝ) + 1) * a := (div_lt_iff₀ ha).1 (Nat.lt_floor_add_one _)
  have hgeo : ∀ M, ∑ j ∈ range M, r ^ j ≤ 1 / (1 - r) := by
    intro M
    rw [one_div]
    exact sum_le_hasSum _ (fun j _ => by positivity) (hasSum_geometric_of_lt_one hr0 hr1)
  have hpow : ∀ j : ℕ, r ^ j = Real.exp (-(c * (a * j))) := by
    intro j; rw [hr, ← Real.exp_nat_mul]; congr 1; ring
  calc _ ≤ ∑ n ∈ range (n₀ + 1 + N), Real.exp (-(c * |a * n - w|)) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          (fun _ _ _ => (Real.exp_pos _).le)
    _ = ∑ n ∈ range (n₀ + 1), Real.exp (-(c * |a * n - w|)) +
        ∑ j ∈ range N, Real.exp (-(c * |a * ((n₀ + 1 + j : ℕ) : ℝ) - w|)) := sum_range_add _ _ _
    _ ≤ ∑ n ∈ range (n₀ + 1), r ^ (n₀ + 1 - 1 - n) + ∑ j ∈ range N, r ^ j := by
        apply add_le_add
        · apply sum_le_sum
          intro n hn
          rw [hpow, Real.exp_le_exp, neg_le_neg_iff]
          have h3 : n ≤ n₀ := by have := mem_range.1 hn; omega
          rw [Nat.add_sub_cancel, Nat.cast_sub h3]
          apply mul_le_mul_of_nonneg_left _ hc.le
          rw [abs_sub_comm]
          refine le_trans ?_ (le_abs_self _)
          linarith
        · apply sum_le_sum
          intro j _
          rw [hpow, Real.exp_le_exp, neg_le_neg_iff]
          apply mul_le_mul_of_nonneg_left _ hc.le
          refine le_trans ?_ (le_abs_self _)
          push_cast
          linarith
    _ ≤ 1 / (1 - r) + 1 / (1 - r) := by
        rw [sum_range_reflect (fun j => r ^ j) (n₀ + 1)]
        exact add_le_add (hgeo _) (hgeo _)
    _ = _ := by ring

/-- One coordinate near a prescribed level costs `1 / √L`. -/
theorem sum_pmass_dist_le {c a z : ℝ} (hc : 0 < c) (ha : 0 < a) (hz : 1 ≤ z) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℝ, 1 ≤ L → ∀ w : ℝ, 0 ≤ w → ∀ N : ℕ,
      ∑ n ∈ range N, pmass (z * L) n * Real.exp (-(c * |a * n - w|)) ≤ K / √L := by
  have hr1 : Real.exp (-(c * a)) < 1 := by
    rw [Real.exp_lt_one_iff]; have := mul_pos hc ha; linarith
  have h1r : 0 < 1 - Real.exp (-(c * a)) := by linarith
  refine ⟨2 * (2 / (1 - Real.exp (-(c * a)))), by positivity, fun L hL w hw N => ?_⟩
  have hzL : L ≤ z * L := by nlinarith
  have hp : ∀ n, pmass (z * L) n ≤ 2 / √L := fun n =>
    (pmass_le (hL.trans hzL) n).trans (by
      have : 0 < √L := Real.sqrt_pos.2 (by linarith)
      gcongr)
  calc _ ≤ ∑ n ∈ range N, 2 / √L * Real.exp (-(c * |a * n - w|)) := by
        apply sum_le_sum; intro n _; have := hp n; gcongr
    _ ≤ 2 / √L * (2 / (1 - Real.exp (-(c * a)))) := by
        rw [← mul_sum]
        have := geom_dist_le (Real.exp_pos (-(c * a))).le hr1 hc ha hw rfl N
        gcongr
    _ = _ := by ring

/-- The gap between the weighted mean and the minimum. -/
theorem min_sub_mean_le [Nonempty ι] [DecidableEq ι] {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    (hsum : ∑ i, θ i = 1) {I : Finset ι} {t : ℝ} (ht : 0 ≤ t) (hI : ∀ i ∈ I, t ≤ θ i) {i₀ : ι}
    (hi₀ : i₀ ∈ I) (W : ι → ℝ) :
    univ.inf' univ_nonempty W - ∑ i, θ i * W i ≤
      ∑ i ∈ I.erase i₀, -(t / I.card * |W i - W i₀|) := by
  set μ := univ.inf' univ_nonempty W
  have hμ : ∀ i, μ ≤ W i := fun i => inf'_le W (mem_univ i)
  have h1 : ∑ i, θ i * W i - μ = ∑ i, θ i * (W i - μ) := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, hsum, one_mul]
  have h2 : t * ∑ i ∈ I, (W i - μ) ≤ ∑ i, θ i * (W i - μ) := by
    calc _ = ∑ i ∈ I, t * (W i - μ) := mul_sum _ _ _
      _ ≤ ∑ i ∈ I, θ i * (W i - μ) := by
          apply sum_le_sum; intro i hi
          exact mul_le_mul_of_nonneg_right (hI i hi) (by linarith [hμ i])
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun i _ _ => mul_nonneg (hθ i) (by linarith [hμ i]))
  have hcard : (0 : ℝ) < I.card := by exact_mod_cast card_pos.2 ⟨i₀, hi₀⟩
  have h3 : ∑ i ∈ I.erase i₀, |W i - W i₀| ≤ I.card * ∑ i ∈ I, (W i - μ) := by
    have h4 : ∀ i ∈ I.erase i₀, |W i - W i₀| ≤ ∑ i ∈ I, (W i - μ) := by
      intro i hi
      have h5 : ∑ j ∈ ({i, i₀} : Finset ι), (W j - μ) ≤ ∑ i ∈ I, (W i - μ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj
          rcases mem_insert.1 hj with rfl | hj
          · exact mem_of_mem_erase hi
          · rw [mem_singleton.1 hj]; exact hi₀
        · intro j _ _; linarith [hμ j]
      rw [sum_pair (ne_of_mem_erase hi)] at h5
      rw [abs_le]
      constructor <;> linarith [hμ i, hμ i₀]
    calc _ ≤ ∑ _i ∈ I.erase i₀, ∑ i ∈ I, (W i - μ) := sum_le_sum h4
      _ = (I.erase i₀).card * ∑ i ∈ I, (W i - μ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right
          · exact_mod_cast card_le_card (erase_subset _ _)
          · exact sum_nonneg fun i _ => by linarith [hμ i]
  have h6 : t / I.card * ∑ i ∈ I.erase i₀, |W i - W i₀| ≤ t * ∑ i ∈ I, (W i - μ) := by
    calc _ ≤ t / I.card * (I.card * ∑ i ∈ I, (W i - μ)) := by gcongr
      _ = _ := by field_simp
  rw [sum_neg_distrib, ← mul_sum]
  linarith

theorem active_nonempty {a : ι → ℝ} {u : ℝ} (ha : ∀ i, 0 < a i) (hu : 0 < u)
    (h : tiltSum a u = 1) : (active a u).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have : tiltSum a u = 0 := by
    apply sum_eq_zero
    intro i _
    have h1 : i ∉ active a u := by rw [hne]; simp
    simp only [active, mem_filter, mem_univ, true_and] at h1
    have h2 := (theta_pos_iff ha hu i).not.2 h1
    exact le_antisymm (not_lt.1 h2) (theta_nonneg ha i)
  linarith

/-- The upper bound for the expectation, in terms of `√L`. -/
theorem mean_exp_min_upper [Nonempty ι] [DecidableEq ι] {a : ι → ℝ} {u : ℝ} (ha : ∀ i, 0 < a i)
    (hu : 0 < u) (h : tiltSum a u = 1) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
    poissonMean (fun _ => L) (expMin a) ≤
      C * Real.exp (gammaExp a u * L) * (1 / √L) ^ ((active a u).card - 1) := by
  obtain ⟨i₀, hi₀⟩ := active_nonempty ha hu h
  set I := active a u with hI
  have hmemI : ∀ i, i ∈ I ↔ a i < u := by simp [hI, active]
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ ∀ i ∈ I, t ≤ theta a u i := by
    have hIne : I.Nonempty := ⟨i₀, hi₀⟩
    refine ⟨I.inf' hIne (theta a u), ?_, fun i hi => inf'_le _ hi⟩
    rw [lt_inf'_iff]
    intro i hi
    exact (theta_pos_iff ha hu i).2 ((hmemI i).1 hi)
  have hcard : (0 : ℝ) < I.card := by exact_mod_cast card_pos.2 ⟨i₀, hi₀⟩
  set c := t / I.card
  have hc : 0 < c := by positivity
  have hz1 : ∀ i, 1 ≤ tiltMean a u i := fun i => le_max_left _ _
  choose K hK0 hK using fun i => sum_pmass_dist_le hc (ha i) (hz1 i)
  set Kmax := ∑ i, K i
  have hKm : ∀ i, K i ≤ Kmax := fun i => single_le_sum (fun j _ => (hK0 j).le) (mem_univ i)
  have hKm0 : 0 < Kmax := (hK0 i₀).trans_le (hKm i₀)
  refine ⟨Kmax ^ (I.card - 1), by positivity, fun L hL => ?_⟩
  have hL0 : 0 < L := by linarith
  have hsL : 0 < √L := Real.sqrt_pos.2 hL0
  have hzL : ∀ i, 0 ≤ tiltMean a u i * L := fun i => mul_nonneg (by linarith [hz1 i]) hL0.le
  have hnn : ∀ m : ι → ℕ, 0 ≤ (∏ i, pmass L (m i)) * expMin a m := fun m =>
    mul_nonneg (prod_nonneg fun i _ => pmass_nonneg hL0.le _) (Real.exp_pos _).le
  unfold poissonMean
  apply Real.tsum_le_of_sum_le hnn
  intro S
  obtain ⟨N, hN⟩ := subset_box S
  -- the majorant after the tilt
  set g : ℕ → ι → ℕ → ℝ := fun w i n => pmass (tiltMean a u i * L) n *
    (if i ∈ I.erase i₀ then Real.exp (-(c * |a i * n - a i₀ * w|)) else 1) with hg
  have hg0 : ∀ w i n, 0 ≤ g w i n := by
    intro w i n
    apply mul_nonneg (pmass_nonneg (hzL i) _)
    split_ifs <;> positivity
  have hterm : ∀ m : ι → ℕ, (∏ i, pmass L (m i)) * expMin a m ≤
      Real.exp (gammaExp a u * L) * ∏ i, g (m i₀) i (m i) := by
    intro m
    rw [tilt_identity ha hu]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    simp only [hg]
    rw [prod_mul_distrib]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => pmass_nonneg (hzL i) _)
    rw [prod_ite_mem, univ_inter, ← Real.exp_sum]
    apply Real.exp_le_exp.2
    exact min_sub_mean_le (theta_nonneg ha) h ht0.le ht hi₀ (fun i => a i * (m i : ℝ))
  have hbox : ∀ w ∈ range N, ∑ m ∈ (Fintype.piFinset (fun _ : ι => range N)).filter
      (fun m => m i₀ = w), ∏ i, g (m i₀) i (m i) ≤
      pmass (tiltMean a u i₀ * L) w * (Kmax / √L) ^ (I.card - 1) := by
    intro w hw
    have e : (Fintype.piFinset (fun _ : ι => range N)).filter (fun m => m i₀ = w) =
        Fintype.piFinset (fun i : ι => if i = i₀ then {w} else range N) := by
      ext m
      simp only [mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨h1, h2⟩ i
        split_ifs with hi
        · rw [hi, h2]; exact mem_singleton_self _
        · exact h1 i
      · intro h1
        have h2 := h1 i₀
        rw [ite_eq_left rfl, mem_singleton] at h2
        refine ⟨fun i => ?_, h2⟩
        by_cases hi : i = i₀
        · rw [hi, h2]; exact hw
        · have := h1 i; rwa [ite_eq_right hi] at this
    calc _ = ∑ m ∈ Fintype.piFinset (fun i : ι => if i = i₀ then {w} else range N),
          ∏ i, g w i (m i) := by
          rw [← e]
          apply sum_congr rfl
          intro m hm
          rw [(mem_filter.1 hm).2]
      _ = ∏ i, ∑ n ∈ (if i = i₀ then {w} else range N), g w i n := sum_box_prod _ _
      _ ≤ ∏ i, ((if i = i₀ then pmass (tiltMean a u i₀ * L) w else 1) *
            (if i ∈ I.erase i₀ then Kmax / √L else 1)) := by
          apply prod_le_prod₀ (fun i _ => sum_nonneg fun n _ => hg0 w i n)
          intro i _
          by_cases hi : i = i₀
          · subst hi
            rw [ite_eq_left rfl, ite_eq_left rfl, sum_singleton, ite_eq_right (by simp)]
            simp only [hg]; rw [ite_eq_right (by simp)]
          · rw [ite_eq_right hi, ite_eq_right hi, one_mul]
            by_cases hiI : i ∈ I.erase i₀
            · rw [ite_eq_left hiI]
              simp only [hg, ite_eq_left hiI]
              refine (hK i L hL (a i₀ * w) (mul_nonneg (ha i₀).le (by positivity)) N).trans ?_
              have := hKm i
              gcongr
            · rw [ite_eq_right hiI]
              simp only [hg, ite_eq_right hiI, mul_one]
              exact sum_pmass_le (hzL i) _
      _ = _ := by
          rw [prod_mul_distrib, prod_ite_eq' univ i₀, ite_eq_left (mem_univ _), prod_ite_mem,
            univ_inter, prod_const, card_erase_of_mem hi₀]
  calc _ ≤ ∑ m ∈ Fintype.piFinset (fun _ : ι => range N), (∏ i, pmass L (m i)) * expMin a m :=
        sum_le_sum_of_subset_of_nonneg hN (fun m _ _ => hnn m)
    _ ≤ ∑ m ∈ Fintype.piFinset (fun _ : ι => range N),
          Real.exp (gammaExp a u * L) * ∏ i, g (m i₀) i (m i) := sum_le_sum fun m _ => hterm m
    _ = Real.exp (gammaExp a u * L) * ∑ w ∈ range N,
          ∑ m ∈ (Fintype.piFinset (fun _ : ι => range N)).filter (fun m => m i₀ = w),
            ∏ i, g (m i₀) i (m i) := by
        rw [← mul_sum, sum_fiberwise_of_maps_to]
        intro m hm
        exact Fintype.mem_piFinset.1 hm i₀
    _ ≤ Real.exp (gammaExp a u * L) * ∑ w ∈ range N,
          pmass (tiltMean a u i₀ * L) w * (Kmax / √L) ^ (I.card - 1) := by
        have := sum_le_sum hbox
        gcongr
    _ ≤ Real.exp (gammaExp a u * L) * (1 * (Kmax / √L) ^ (I.card - 1)) := by
        rw [← sum_mul]
        have := sum_pmass_le (hzL i₀) (range N)
        gcongr
    _ = _ := by rw [one_mul, div_eq_mul_one_div, mul_pow]; ring

omit [Fintype ι] in
theorem card_Icc_real_ge {x y : ℝ} (hx : 0 ≤ x) :
    y - x - 1 ≤ ((Icc ⌈x⌉₊ ⌊y⌋₊).card : ℝ) := by
  rw [Nat.card_Icc]
  have h1 := Nat.ceil_lt_add_one hx
  have h2 := Nat.lt_floor_add_one y
  have h3 : ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ ((⌊y⌋₊ + 1 - ⌈x⌉₊ : ℕ) : ℝ) + (⌈x⌉₊ : ℝ) := by
    exact_mod_cast (by omega : ⌊y⌋₊ + 1 ≤ ⌊y⌋₊ + 1 - ⌈x⌉₊ + ⌈x⌉₊)
  push_cast at h3
  linarith

theorem expMin_growth [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    ∃ C : ℝ, 0 ≤ C ∧ Growth (expMin a) 1 C := by
  have h0 : expMin a 0 = 1 := by simp [expMin]
  refine ⟨∑ i, a i, sum_nonneg fun i _ => (ha i).le, by rw [h0]; norm_num, fun m => ?_, fun m => ?_⟩
  · rw [h0]
    apply Real.one_le_exp
    apply le_inf'
    intro i _
    have := ha i
    positivity
  · rw [h0, one_mul, one_mul]
    apply Real.exp_le_exp.2
    obtain ⟨i⟩ := ‹Nonempty ι›
    calc _ ≤ a i * (m i : ℝ) := inf'_le _ (mem_univ i)
      _ ≤ (∑ i, a i) * ∑ i, (m i : ℝ) := by
          have h1 : a i ≤ ∑ i, a i := single_le_sum (fun j _ => (ha j).le) (mem_univ i)
          have h2 : (m i : ℝ) ≤ ∑ i, (m i : ℝ) :=
            single_le_sum (f := fun i => (m i : ℝ)) (fun j _ => by positivity) (mem_univ i)
          have h3 : 0 ≤ ∑ i, a i := (ha i).le.trans h1
          gcongr

theorem Growth.summable_mean [DecidableEq ι] {G : (ι → ℕ) → ℝ} {A C : ℝ} (h : Growth G A C)
    {L : ℝ} (hL : 0 ≤ L) : Summable (fun m : ι → ℕ => (∏ i, pmass L (m i)) * G m) :=
  ((h.summable hL).mul_left (Real.exp (-(Fintype.card ι * L)))).congr
    fun m => by rw [prod_pmass_const, mul_assoc]

/-- The lower bound for the expectation, in terms of `√L`. -/
theorem mean_exp_min_lower [Nonempty ι] [DecidableEq ι] {a : ι → ℝ} {u : ℝ} (ha : ∀ i, 0 < a i)
    (hu : 0 < u) (h : tiltSum a u = 1) : ∃ c L₀ : ℝ, 0 < c ∧ 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    c * Real.exp (gammaExp a u * L) * (√L * (1 / √L) ^ (active a u).card) ≤
      poissonMean (fun _ => L) (expMin a) := by
  obtain ⟨i₀, hi₀⟩ := active_nonempty ha hu h
  set I := active a u with hI
  have hmemI : ∀ i, i ∈ I ↔ a i < u := by simp [hI, active]
  have hz1 : ∀ i, 1 ≤ tiltMean a u i := fun i => le_max_left _ _
  set B : ι → ℝ := fun i => 1 / a i + 1 with hB
  have hB1 : ∀ i, 1 ≤ B i := fun i => by have := ha i; simp only [hB]; linarith [one_div_pos.2 this]
  set κ : ι → ℝ := fun i => Real.exp (-(B i ^ 2 + B i + 1)) / √(tiltMean a u i) with hκ
  have hκ0 : ∀ i, 0 < κ i := fun i =>
    div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (by linarith [hz1 i]))
  set amax := ∑ i, a i
  have hamax : ∀ i, a i ≤ amax := fun i => single_le_sum (fun j _ => (ha j).le) (mem_univ i)
  have hP : 0 < ∏ i, (κ i / 2) := prod_pos fun i _ => by have := hκ0 i; positivity
  have ha0 := ha i₀
  have hs1 := sq_nonneg (2 * a i₀)
  have hs2 := sq_nonneg (2 / u)
  refine ⟨Real.exp (-amax) * (∏ i, (κ i / 2)) / (2 * a i₀),
    4 + (2 * a i₀) ^ 2 + (2 / u) ^ 2, by positivity, by linarith, fun L hL => ?_⟩
  have hL4 : 4 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hsL : 0 < √L := Real.sqrt_pos.2 hL0
  have hsq : √L * √L = L := Real.mul_self_sqrt hL0.le
  have hs2' : 2 ≤ √L := Real.le_sqrt_of_sq_le (by linarith)
  have hsa : 2 * a i₀ ≤ √L := Real.le_sqrt_of_sq_le (by linarith)
  have hsu : 2 / u ≤ √L := Real.le_sqrt_of_sq_le (by linarith)
  have hsu' : √L ≤ u * L / 2 := by
    rw [div_le_iff₀ hu] at hsu
    nlinarith
  obtain ⟨C, hC, hG⟩ := expMin_growth ha
  have hsum := hG.summable_mean hL0.le
  have hnn : ∀ m : ι → ℕ, 0 ≤ (∏ i, pmass L (m i)) * expMin a m := fun m =>
    mul_nonneg (prod_nonneg fun i _ => pmass_nonneg hL0.le _) (Real.exp_pos _).le
  -- one point mass
  have hpt : ∀ i, ∀ n : ℕ, 0 < n → |(n : ℝ) - tiltMean a u i * L| ≤ B i * √L →
      κ i / √L ≤ pmass (tiltMean a u i * L) n := by
    intro i n hn hd
    have hz0 : 0 ≤ tiltMean a u i := by linarith [hz1 i]
    have h1 : L ≤ tiltMean a u i * L := by nlinarith [hz1 i]
    have h2 : √L ≤ √(tiltMean a u i * L) := Real.sqrt_le_sqrt h1
    have h3 := pmass_ge (a := B i) (by linarith [hB1 i]) (by linarith) hn
      (hd.trans (mul_le_mul_of_nonneg_left h2 (by linarith [hB1 i])))
    refine le_trans (le_of_eq ?_) h3
    rw [Real.sqrt_mul hz0]; simp only [hκ]; rw [div_div]
  -- the boxes
  set M := Icc ⌈(u * L - √L) / a i₀⌉₊ ⌊u * L / a i₀⌋₊ with hM
  set t : ℕ → ι → Finset ℕ := fun n i => if i = i₀ then {n} else
    if i ∈ I then {⌈a i₀ * n / a i⌉₊} else Icc ⌈L⌉₊ ⌊L + √L⌋₊ with ht
  have hMw : ∀ n ∈ M, u * L - √L ≤ a i₀ * n ∧ a i₀ * n ≤ u * L := by
    intro n hn
    rw [hM, mem_Icc] at hn
    constructor
    · have := (Nat.ceil_le.1 hn.1)
      rw [div_le_iff₀ ha0] at this
      linarith
    · have := (Nat.le_floor_iff (by positivity)).1 hn.2
      rw [le_div_iff₀ ha0] at this
      linarith
  have hzI : ∀ i ∈ I, tiltMean a u i = u / a i := fun i hi =>
    max_eq_right ((one_le_div (ha i)).2 ((hmemI i).1 hi).le)
  have hzN : ∀ i, i ∉ I → tiltMean a u i = 1 := fun i hi =>
    max_eq_left ((div_le_one (ha i)).2 (not_lt.1 fun h' => hi ((hmemI i).2 h')))
  -- probability of a box
  have hboxp : ∀ n ∈ M, (∏ i, (κ i / 2)) * (1 / √L) ^ I.card ≤
      ∑ m ∈ Fintype.piFinset (t n), ∏ i, pmass (tiltMean a u i * L) (m i) := by
    intro n hn
    obtain ⟨hw1, hw2⟩ := hMw n hn
    have hwpos : 0 < a i₀ * n := by linarith [show 0 < u * L by positivity]
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0] at hwpos; simp at hwpos
      · exact h0
    rw [sum_box_prod _ (fun i => pmass (tiltMean a u i * L))]
    have e : (∏ i, (κ i / 2)) * (1 / √L) ^ I.card =
        ∏ i, (κ i / 2 * (if i ∈ I then 1 / √L else 1)) := by
      rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const]
    rw [e]
    apply prod_le_prod₀
    · intro i _
      have := hκ0 i
      split_ifs <;> positivity
    · intro i _
      have hκi := hκ0 i
      have hai := ha i
      by_cases hiI : i ∈ I
      · rw [ite_eq_left hiI]
        have hhalf : κ i / 2 * (1 / √L) ≤ κ i / √L := by
          rw [div_eq_mul_one_div (κ i) (√L)]
          have : 0 < 1 / √L := by positivity
          nlinarith [mul_pos hκi this]
        refine hhalf.trans ?_
        by_cases hi : i = i₀
        · simp only [ht, ite_eq_left hi, sum_singleton]
          subst hi
          apply hpt _ n hn0
          rw [hzI _ hiI, div_mul_eq_mul_div, abs_le]
          have e1 : (n : ℝ) = a i * n / a i := by field_simp
          have e2 : a i * n / a i - u * L / a i = (a i * n - u * L) / a i := by ring
          have e3 : B i * √L = √L / a i + √L := by simp only [hB]; ring
          rw [e1, e2, e3]
          have e4 : -(√L / a i) ≤ (a i * n - u * L) / a i := by
            rw [← neg_div]; gcongr; linarith
          have e5 : (a i * n - u * L) / a i ≤ 0 := div_nonpos_of_nonpos_of_nonneg
            (by linarith) hai.le
          have e6 : 0 < √L / a i := by positivity
          constructor <;> linarith
        · simp only [ht, ite_eq_right hi, ite_eq_left hiI, sum_singleton]
          apply hpt _ _ (Nat.ceil_pos.2 (by positivity))
          rw [hzI _ hiI, div_mul_eq_mul_div, abs_le]
          have h1 := Nat.le_ceil (a i₀ * n / a i)
          have h2 := Nat.ceil_lt_add_one (show 0 ≤ a i₀ * n / a i by positivity)
          have e3 : B i * √L = √L / a i + √L := by simp only [hB]; ring
          have e4 : u * L / a i - √L / a i ≤ a i₀ * n / a i := by
            rw [← sub_div]; gcongr
          have e5 : a i₀ * n / a i ≤ u * L / a i := by gcongr
          have e6 : 0 < √L / a i := by positivity
          rw [e3]
          constructor <;> linarith
      · have hi : i ≠ i₀ := fun h' => hiI (h' ▸ hi₀)
        rw [ite_eq_right hiI, mul_one]
        simp only [ht, ite_eq_right hi, ite_eq_right hiI]
        have hc := card_Icc_real_ge (y := L + √L) hL0.le
        calc κ i / 2 = (√L / 2) * (κ i / √L) := by field_simp
          _ ≤ ((Icc ⌈L⌉₊ ⌊L + √L⌋₊).card : ℝ) * (κ i / √L) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
          _ = ∑ _n ∈ Icc ⌈L⌉₊ ⌊L + √L⌋₊, κ i / √L := by rw [sum_const, nsmul_eq_mul]
          _ ≤ _ := by
              apply sum_le_sum
              intro j hj
              rw [mem_Icc] at hj
              have h1 := Nat.ceil_le.1 hj.1
              have h2 := (Nat.le_floor_iff (by positivity)).1 hj.2
              apply hpt i j
              · have : (0 : ℝ) < j := by linarith
                exact_mod_cast this
              · rw [hzN i hiI, one_mul, abs_le]
                have := hB1 i
                constructor <;> nlinarith
  -- the exponential weight on a box
  have hwt : ∀ n ∈ M, ∀ m ∈ Fintype.piFinset (t n), Real.exp (-amax) ≤
      Real.exp (univ.inf' univ_nonempty (fun i => a i * (m i : ℝ)) -
        ∑ i, theta a u i * (a i * (m i : ℝ))) := by
    intro n hn m hm
    obtain ⟨hw1, hw2⟩ := hMw n hn
    rw [Fintype.mem_piFinset] at hm
    apply Real.exp_le_exp.2
    have hlo : a i₀ * n ≤ univ.inf' univ_nonempty (fun i => a i * (m i : ℝ)) := by
      apply le_inf'
      intro i _
      have hmi := hm i
      have hai := ha i
      by_cases hi : i = i₀
      · simp only [ht, ite_eq_left hi, mem_singleton] at hmi
        rw [hmi, hi]
      · by_cases hiI : i ∈ I
        · simp only [ht, ite_eq_right hi, ite_eq_left hiI, mem_singleton] at hmi
          rw [hmi]
          have := Nat.le_ceil (a i₀ * n / a i)
          rwa [div_le_iff₀ hai, mul_comm _ (a i)] at this
        · simp only [ht, ite_eq_right hi, ite_eq_right hiI, mem_Icc] at hmi
          have h1 := Nat.ceil_le.1 hmi.1
          have h2 : u ≤ a i := not_lt.1 fun h' => hiI ((hmemI i).2 h')
          calc _ ≤ u * L := hw2
            _ ≤ _ := by gcongr
    have hhi : ∑ i, theta a u i * (a i * (m i : ℝ)) ≤ a i₀ * n + amax := by
      calc _ ≤ ∑ i, theta a u i * (a i₀ * n + amax) := by
            apply sum_le_sum
            intro i _
            have hθ := theta_nonneg (u := u) ha i
            by_cases hiI : i ∈ I
            · apply mul_le_mul_of_nonneg_left _ hθ
              have hmi := hm i
              have hai := ha i
              have ham := hamax i
              by_cases hi : i = i₀
              · simp only [ht, ite_eq_left hi, mem_singleton] at hmi
                rw [hmi, hi]
                linarith [hamax i₀]
              · simp only [ht, ite_eq_right hi, ite_eq_left hiI, mem_singleton] at hmi
                rw [hmi]
                have h2 := (Nat.ceil_lt_add_one (show 0 ≤ a i₀ * n / a i by positivity)).le
                calc _ ≤ a i * (a i₀ * n / a i + 1) := by gcongr
                  _ = a i₀ * n + a i := by field_simp
                  _ ≤ _ := by linarith
            · have h0 : theta a u i = 0 := by
                have := (theta_pos_iff ha hu i).not.2 (fun h' => hiI ((hmemI i).2 h'))
                exact le_antisymm (not_lt.1 this) hθ
              rw [h0]; simp
        _ = _ := by rw [← sum_mul]; change tiltSum a u * _ = _; rw [h, one_mul]
    linarith
  -- assembling
  have hdisj : (M : Set ℕ).PairwiseDisjoint (fun n => Fintype.piFinset (t n)) := by
    intro n _ n' _ hne
    refine disjoint_left.2 fun m h1 h2 => hne ?_
    have h1' := Fintype.mem_piFinset.1 h1 i₀
    have h2' := Fintype.mem_piFinset.1 h2 i₀
    simp only [ht, ite_true, mem_singleton] at h1' h2'
    rw [← h1', h2']
  have hMc : √L / (2 * a i₀) ≤ (M.card : ℝ) := by
    have h1 := card_Icc_real_ge (x := (u * L - √L) / a i₀) (y := u * L / a i₀)
      (div_nonneg (by linarith [show 0 < u * L by positivity]) ha0.le)
    have h2 : u * L / a i₀ - (u * L - √L) / a i₀ = 2 * (√L / (2 * a i₀)) := by field_simp; ring
    have h3 : 1 ≤ √L / (2 * a i₀) := (one_le_div (by positivity)).2 hsa
    rw [h2] at h1
    exact le_trans (by linarith) h1
  set Q := (∏ i, (κ i / 2)) * (1 / √L) ^ I.card
  have hQ : 0 ≤ Q := by positivity
  calc _ = Real.exp (gammaExp a u * L) * ((√L / (2 * a i₀)) * (Real.exp (-amax) * Q)) := by
        simp only [Q]; field_simp
    _ ≤ Real.exp (gammaExp a u * L) * (M.card * (Real.exp (-amax) * Q)) := by gcongr
    _ = Real.exp (gammaExp a u * L) * ∑ _n ∈ M, Real.exp (-amax) * Q := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (gammaExp a u * L) * ∑ n ∈ M, ∑ m ∈ Fintype.piFinset (t n),
          ((∏ i, pmass (tiltMean a u i * L) (m i)) *
            Real.exp (univ.inf' univ_nonempty (fun i => a i * (m i : ℝ)) -
              ∑ i, theta a u i * (a i * (m i : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply sum_le_sum
        intro n hn
        calc _ ≤ Real.exp (-amax) * ∑ m ∈ Fintype.piFinset (t n),
              ∏ i, pmass (tiltMean a u i * L) (m i) := by have := hboxp n hn; gcongr
          _ = ∑ m ∈ Fintype.piFinset (t n),
              (∏ i, pmass (tiltMean a u i * L) (m i)) * Real.exp (-amax) := by
              rw [mul_comm, sum_mul]
          _ ≤ _ := by
              apply sum_le_sum
              intro m hm
              exact mul_le_mul_of_nonneg_left (hwt n hn m hm) (prod_nonneg fun i _ =>
                pmass_nonneg (mul_nonneg (by linarith [hz1 i]) hL0.le) _)
    _ = ∑ m ∈ M.biUnion (fun n => Fintype.piFinset (t n)),
          (∏ i, pmass L (m i)) * expMin a m := by
        rw [sum_biUnion hdisj, mul_sum]
        apply sum_congr rfl
        intro n _
        rw [mul_sum]
        exact sum_congr rfl fun m _ => (tilt_identity ha hu L m).symm
    _ ≤ _ := hsum.sum_le_tsum _ (fun m _ => hnn m)

/-- **The tilted expectation.** If `u > 0` solves equation (2), the expectation of
`exp (min a i P i)` for independent Poisson variables of mean `L` has order
`exp (γ L) L ^ (-(s - 1) / 2)`. -/
theorem mean_exp_min_bounds [Nonempty ι] {a : ι → ℝ} {u : ℝ} (ha : ∀ i, 0 < a i)
    (hu : 0 < u) (h : tiltSum a u = 1) : ∃ c C L₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ L₀ ∧
    ∀ L : ℝ, L₀ ≤ L →
    c * (Real.exp (gammaExp a u * L) * L ^ (-(((active a u).card : ℝ) - 1) / 2)) ≤
      poissonMean (fun _ => L) (expMin a) ∧
    poissonMean (fun _ => L) (expMin a) ≤
      C * (Real.exp (gammaExp a u * L) * L ^ (-(((active a u).card : ℝ) - 1) / 2)) := by
  classical
  obtain ⟨C, hC, hup⟩ := mean_exp_min_upper ha hu h
  obtain ⟨c, L₀, hc, hL₀, hlo⟩ := mean_exp_min_lower ha hu h
  refine ⟨c, C, L₀, hc, hC, hL₀, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := hL₀.trans hL
  have hL0 : 0 < L := by linarith
  have hsL : 0 < √L := Real.sqrt_pos.2 hL0
  have hcard : 1 ≤ (active a u).card := card_pos.2 (active_nonempty ha hu h)
  have e1 : (1 / √L) ^ ((active a u).card - 1) =
      L ^ (-(((active a u).card : ℝ) - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hL0.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hL0.le, Nat.cast_sub hcard]
    congr 1; push_cast; ring
  have e2 : √L * (1 / √L) ^ (active a u).card = (1 / √L) ^ ((active a u).card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hcard, pow_succ]
    field_simp
  constructor
  · have := hlo L hL
    rw [e2, e1] at this
    linarith
  · have := hup L hL1
    rw [e1] at this
    linarith

/-- Equation (2) of the written proof has exactly one positive solution. -/
theorem exists_unique_tilt [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    ∃! u : ℝ, 0 < u ∧ tiltSum a u = 1 := by
  have hmono : ∀ i, ∀ u v : ℝ, 0 < u → u ≤ v →
      max 0 (Real.log (u / a i)) / a i ≤ max 0 (Real.log (v / a i)) / a i := by
    intro i u v hu huv
    have hai := ha i
    have h1 : Real.log (u / a i) ≤ Real.log (v / a i) :=
      Real.log_le_log (by positivity) (by gcongr)
    exact div_le_div_of_nonneg_right (max_le_max le_rfl h1) hai.le
  have hstrict : ∀ u v : ℝ, 0 < u → u < v → tiltSum a u = 1 → tiltSum a u < tiltSum a v := by
    intro u v hu huv h
    obtain ⟨i, hi⟩ := active_nonempty ha hu h
    have hai := ha i
    simp only [active, mem_filter, mem_univ, true_and] at hi
    apply sum_lt_sum (fun j _ => hmono j u v hu huv.le)
    refine ⟨i, mem_univ i, ?_⟩
    have h1 : 0 < Real.log (u / a i) := Real.log_pos ((one_lt_div hai).2 hi)
    have h2 : Real.log (u / a i) < Real.log (v / a i) :=
      Real.log_lt_log (by positivity) (by gcongr)
    rw [max_eq_right h1.le, max_eq_right (h1.trans h2).le]
    gcongr
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hne : (univ : Finset ι).Nonempty := ⟨i, mem_univ i⟩
  have hm0 : 0 < univ.inf' hne a := by
    rw [lt_inf'_iff]; exact fun j _ => ha j
  set lo := univ.inf' hne a
  set hi := a i * Real.exp (a i)
  have hai := ha i
  have hlohi : lo ≤ hi := by
    calc lo ≤ a i := inf'_le _ (mem_univ i)
      _ ≤ _ := le_mul_of_one_le_right hai.le (Real.one_le_exp hai.le)
  have hcont : ContinuousOn (tiltSum a) (Set.Icc lo hi) := by
    unfold tiltSum
    apply continuousOn_finsetSum
    intro j _
    apply ContinuousOn.div_const
    apply ContinuousOn.sup continuousOn_const
    apply ContinuousOn.log (continuousOn_id.div_const _)
    intro x hx
    have : 0 < x := hm0.trans_le hx.1
    have := ha j
    simp only [id]; positivity
  have h1 : tiltSum a lo = 0 := by
    apply sum_eq_zero
    intro j _
    have hj : lo ≤ a j := inf'_le _ (mem_univ j)
    rw [max_eq_left (Real.log_nonpos (div_nonneg hm0.le (ha j).le)
      ((div_le_one (ha j)).2 hj)), zero_div]
  have h2 : 1 ≤ tiltSum a hi := by
    have e : max 0 (Real.log (hi / a i)) / a i = 1 := by
      have : hi / a i = Real.exp (a i) := by simp only [hi]; field_simp
      rw [this, Real.log_exp, max_eq_right hai.le, div_self hai.ne']
    rw [← e]
    exact single_le_sum (f := fun j => max 0 (Real.log (hi / a j)) / a j)
      (fun j _ => div_nonneg (le_max_left _ _) (ha j).le) (mem_univ i)
  obtain ⟨u, hu, hu1⟩ := intermediate_value_Icc hlohi hcont ⟨by rw [h1]; norm_num, h2⟩
  have hu0 : 0 < u := hm0.trans_le hu.1
  refine ⟨u, ⟨hu0, hu1⟩, ?_⟩
  rintro v ⟨hv0, hv1⟩
  rcases lt_trichotomy v u with h | h | h
  · have := hstrict v u hv0 h hv1; linarith
  · exact h
  · have := hstrict u v hu0 h hu1; linarith

end HallTenenbaumMinimum
