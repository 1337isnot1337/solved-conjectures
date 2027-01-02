module

public import Conjectures.ErdosBarrierHeights.GapModel

/-!
# The Poisson tail at the moving threshold, displays (7) and (8)
-/

@[expose] public section

namespace ErdosBarrierHeights

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

variable {ι : Type*} {l : Filter ι} {L : ι → ℝ} {r : ι → ℝ≥0}

/-- The masses decrease at most geometrically over a bounded range. -/
theorem pmass_add_ge {lam : ℝ} (h0 : 0 ≤ lam) {K J j : ℕ} (hj : j ≤ J) (hK : 0 < K) :
    pmass lam K * (lam / (K + J : ℕ)) ^ j ≤ pmass lam (K + j) := by
  have hKJ : (0 : ℝ) < (K + J : ℕ) := by exact_mod_cast (by omega : 0 < K + J)
  induction j with
  | zero => simp
  | succ n ih =>
    have e : pmass lam (K + (n + 1)) = pmass lam (K + n) * (lam / ((K + n : ℕ) + 1)) := by
      unfold pmass
      rw [← add_assoc, Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
    rw [e, pow_succ, ← mul_assoc]
    have h1 : lam / (K + J : ℕ) ≤ lam / ((K + n : ℕ) + 1) := by
      apply div_le_div_of_nonneg_left h0 (by positivity)
      exact_mod_cast (by omega : K + n + 1 ≤ K + J)
    exact mul_le_mul (ih (by omega)) h1 (by positivity) (pmass_nonneg h0 _)

/-- A lower bound for the tail by a finite geometric sum. -/
theorem poisson_tail_ge (r : ℝ≥0) {K J : ℕ} (hK : 0 < K) (hr : (r : ℝ) < K) :
    pmass r K * ((1 - ((r : ℝ) / (K + J : ℕ)) ^ J) / (1 - (r : ℝ) / (K + J : ℕ))) ≤
      (poissonMeasure r).real (Ici K) := by
  have hKJ : (0 : ℝ) < (K + J : ℕ) := by exact_mod_cast (by omega : 0 < K + J)
  have hρ : (r : ℝ) / (K + J : ℕ) < 1 := by
    rw [div_lt_one hKJ]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) J]
  have h1 : ∑ j ∈ Finset.range J, pmass r (K + j) ≤ (poissonMeasure r).real (Ici K) := by
    calc ∑ j ∈ Finset.range J, pmass r (K + j)
        = ∑ m ∈ (Finset.range J).map (addLeftEmbedding K), (poissonMeasure r).real {m} := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun j _ => (poisson_real_singleton r (K + j)).symm
      _ = (poissonMeasure r).real ((Finset.range J).map (addLeftEmbedding K) : Finset ℕ) :=
          sum_measureReal_singleton _
      _ ≤ _ := measureReal_mono fun m hm => by
          simp only [Finset.coe_map, mem_image, Finset.coe_range] at hm
          obtain ⟨j, -, rfl⟩ := hm
          simp
  refine le_trans ?_ h1
  have h2 := geom_sum_eq hρ.ne J
  have h3 : (1 - ((r : ℝ) / (K + J : ℕ)) ^ J) / (1 - (r : ℝ) / (K + J : ℕ)) =
      ∑ j ∈ Finset.range J, ((r : ℝ) / (K + J : ℕ)) ^ j := by
    rw [h2, ← neg_sub, ← neg_sub ((r : ℝ) / (K + J : ℕ)) 1, neg_div_neg_eq]
  rw [h3, Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => pmass_add_ge r.coe_nonneg (Finset.mem_range.1 hj).le hK

theorem threshold_scaled_tendsto (hL : Tendsto L l atTop) {t : ι → ℝ} {t₀ : ℝ}
    (ht : Tendsto t l (𝓝 t₀)) {K : ι → ℕ}
    (hK : ∀ᶠ i in l, |(K i : ℝ) - (barrierCenter (L i) + barrierScale (L i) * t i)| ≤ 1) :
    Tendsto (fun i => ((K i : ℝ) - barrierCenter (L i)) / barrierScale (L i)) l (𝓝 t₀) := by
  have ha := barrierScale_tendsto hL
  have h : Tendsto (fun i => ((K i : ℝ) - (barrierCenter (L i) + barrierScale (L i) * t i)) /
      barrierScale (L i)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp ha)
    filter_upwards [hK, ha.eventually_gt_atTop 0] with i h1 h2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h2, Function.comp, ← one_div]
    gcongr
  have h3 := h.add ht
  rw [zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [ha.eventually_gt_atTop 0] with i h2
  field_simp; ring

/-- The threshold `b + a t` is eventually nonnegative. -/
theorem threshold_nonneg (hL : Tendsto L l atTop) {t : ι → ℝ} {t₀ : ℝ} (ht : Tendsto t l (𝓝 t₀)) :
    ∀ᶠ i in l, 0 ≤ barrierCenter (L i) + barrierScale (L i) * t i := by
  filter_upwards [barrierScale_le_sqrt hL, hL.eventually_gt_atTop 0,
    (Real.tendsto_sqrt_atTop.comp hL).eventually_ge_atTop (|t₀| + 1),
    ht.abs.eventually_le_const (lt_add_one |t₀|)] with i h1 h2 h3 h4
  have hu := (barrierRoot_spec h2).1
  have ha := barrierScale_pos h2
  simp only [Function.comp] at h3
  have h5 : barrierScale (L i) * |t i| ≤ √(L i) * √(L i) :=
    mul_le_mul h1 (h4.trans h3) (abs_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.mul_self_sqrt h2.le] at h5
  have h6 : -(barrierScale (L i) * |t i|) ≤ barrierScale (L i) * t i := by
    rw [← mul_neg]; gcongr; exact neg_abs_le _
  have h7 : 0 ≤ √(L i) * barrierRoot (L i) := by positivity
  unfold barrierCenter
  linarith

/-- The upper estimate for the tail, in the limit. -/
theorem tail_majorant_tendsto (hL : Tendsto L l atTop)
    (hC : ∃ C : ℝ, ∀ᶠ i in l, |(r i : ℝ) - L i| ≤ C * Real.log (L i)) {K : ι → ℕ} {t : ℝ}
    (hK : Tendsto (fun i => ((K i : ℝ) - barrierCenter (L i)) / barrierScale (L i)) l (𝓝 t)) :
    Tendsto (fun i => barrierScale (L i) * (pmass (r i) (K i) / (1 - (r i : ℝ) / K i))) l
      (𝓝 (Real.exp (-t))) := by
  have h := (local_limit hL hC hK).div (ratio_gap_tendsto hL hC hK).1 one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [(barrierScale_tendsto hL).eventually_gt_atTop 0] with i ha
  rw [Pi.div_apply, sq]
  field_simp

/-- The scaled tail from a threshold converges. -/
theorem tail_from_tendsto (hL : Tendsto L l atTop)
    (hC : ∃ C : ℝ, ∀ᶠ i in l, |(r i : ℝ) - L i| ≤ C * Real.log (L i)) {K : ι → ℕ} {t : ℝ}
    (hK : Tendsto (fun i => ((K i : ℝ) - barrierCenter (L i)) / barrierScale (L i)) l (𝓝 t)) :
    Tendsto (fun i => barrierScale (L i) * (poissonMeasure (r i)).real (Ici (K i))) l
      (𝓝 (Real.exp (-t))) := by
  have ha := barrierScale_tendsto hL
  have hup := tail_majorant_tendsto hL hC hK
  have hgap := ratio_gap_tendsto hL hC hK
  rw [tendsto_order]
  constructor
  swap
  · intro y hy
    filter_upwards [hup.eventually_lt_const hy, hgap.2, ha.eventually_gt_atTop 0] with i h1 h2 h3
    refine lt_of_le_of_lt ?_ h1
    have := poisson_tail_le (r i) h2 0
    rw [add_zero, pow_zero, mul_one] at this
    gcongr
  · intro y hy
    -- choose a long block, `s` scale units
    have hs : Tendsto (fun s : ℝ => Real.exp (-t) * (1 - Real.exp (-s))) atTop
        (𝓝 (Real.exp (-t))) := by
      have h := (Real.tendsto_exp_neg_atTop_nhds_zero.const_sub 1).const_mul (Real.exp (-t))
      rwa [sub_zero, mul_one] at h
    obtain ⟨s, hys, hs0⟩ := ((hs.eventually_const_lt hy).and (eventually_gt_atTop 0)).exists
    set J : ι → ℕ := fun i => ⌊barrierScale (L i) * s⌋₊ with hJ
    have hJt : Tendsto (fun i => (J i : ℝ) / barrierScale (L i)) l (𝓝 s) := by
      have h := (tendsto_nat_floor_mul_div_atTop hs0.le).comp ha
      refine h.congr fun i => ?_
      simp only [hJ, Function.comp]; rw [mul_comm]
    have hKJ : Tendsto (fun i => (((K i + J i : ℕ) : ℝ) - barrierCenter (L i)) /
        barrierScale (L i)) l (𝓝 (t + s)) :=
      (hK.add hJt).congr fun i => by push_cast; ring
    have hgap2 := ratio_gap_tendsto hL hC hKJ
    have hpow : Tendsto (fun i => ((r i : ℝ) / (K i + J i : ℕ)) ^ J i) l (𝓝 (Real.exp (-s))) := by
      have h1 : Tendsto (fun i => 1 - (r i : ℝ) / (K i + J i : ℕ)) l (𝓝 0) := by
        have h := hgap2.1.mul (tendsto_inv_atTop_zero.comp ha)
        rw [mul_zero] at h
        refine h.congr' ?_
        filter_upwards [ha.eventually_gt_atTop 0] with i h3
        simp only [Function.comp]; field_simp
      have h2 : Tendsto (fun i => (J i : ℝ) * (1 - (r i : ℝ) / (K i + J i : ℕ))) l (𝓝 s) := by
        have h := hJt.mul hgap2.1
        rw [mul_one] at h
        refine h.congr' ?_
        filter_upwards [ha.eventually_gt_atTop 0] with i h3
        field_simp
      have h3 : Tendsto (fun i => (J i : ℝ) * (1 - (r i : ℝ) / (K i + J i : ℕ)) ^ 2) l (𝓝 0) := by
        have h := h2.mul h1
        rw [mul_zero] at h
        exact h.congr fun i => by ring
      have hlow := (h2.add h3).neg.rexp
      rw [add_zero] at hlow
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow h2.neg.rexp ?_ ?_
      · filter_upwards [h1.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num), hgap2.2]
          with i h4 h5
        have h6 : 0 ≤ 1 - (r i : ℝ) / (K i + J i : ℕ) := by
          have h7 : (0 : ℝ) < (K i + J i : ℕ) := (r i).coe_nonneg.trans_lt h5
          linarith [(div_lt_one h7).2 h5]
        have h8 := exp_neg_le_one_sub h6 h4
        rw [sub_sub_cancel] at h8
        calc _ = Real.exp (-(1 - (r i : ℝ) / (K i + J i : ℕ)) -
              (1 - (r i : ℝ) / (K i + J i : ℕ)) ^ 2) ^ J i := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ _ := by gcongr
      · refine .of_forall fun i => ?_
        have h8 := Real.one_sub_le_exp_neg (1 - (r i : ℝ) / (K i + J i : ℕ))
        rw [sub_sub_cancel] at h8
        calc ((r i : ℝ) / (K i + J i : ℕ)) ^ J i ≤
              Real.exp (-(1 - (r i : ℝ) / (K i + J i : ℕ))) ^ J i := by gcongr
          _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hlow := ((local_limit hL hC hK).div hgap2.1 one_ne_zero).mul (hpow.const_sub 1)
    rw [div_one] at hlow
    filter_upwards [hlow.eventually_const_lt hys, hgap.2, ha.eventually_gt_atTop 0]
      with i h1 h2 h3
    refine h1.trans_le ?_
    have hK0 : 0 < K i := by exact_mod_cast (r i).coe_nonneg.trans_lt h2
    have h4 := mul_le_mul_of_nonneg_left (poisson_tail_ge (r i) (J := J i) hK0 h2) h3.le
    refine le_trans (le_of_eq ?_) h4
    rw [Pi.div_apply, sq]
    field_simp

theorem Ioi_eq_Ici_floor {y : ℝ} (hy : 0 ≤ y) : {m : ℕ | y < m} = Ici (⌊y⌋₊ + 1) := by
  ext m
  rw [mem_ofPred_eq, mem_Ici, Nat.succ_le_iff, Nat.floor_lt hy]

theorem mass_at_threshold (hL : Tendsto L l atTop)
    (hC : ∃ C : ℝ, ∀ᶠ i in l, |(r i : ℝ) - L i| ≤ C * Real.log (L i)) {t : ι → ℝ} {t₀ : ℝ}
    (ht : Tendsto t l (𝓝 t₀)) :
    Tendsto (fun i => barrierScale (L i) ^ 2 * (poissonMeasure (r i)).real
      {⌊barrierCenter (L i) + barrierScale (L i) * t i⌋₊}) l (𝓝 (Real.exp (-t₀))) := by
  simp_rw [poisson_real_singleton]
  refine local_limit hL hC (threshold_scaled_tendsto hL ht ?_)
  filter_upwards [threshold_nonneg hL ht] with i h
  have h1 := Nat.floor_le h
  have h2 := Nat.lt_floor_add_one (barrierCenter (L i) + barrierScale (L i) * t i)
  rw [abs_le]; constructor <;> linarith

theorem tail_at_threshold (hL : Tendsto L l atTop)
    (hC : ∃ C : ℝ, ∀ᶠ i in l, |(r i : ℝ) - L i| ≤ C * Real.log (L i)) {t : ι → ℝ} {t₀ : ℝ}
    (ht : Tendsto t l (𝓝 t₀)) :
    Tendsto (fun i => barrierScale (L i) * (poissonMeasure (r i)).real
      {m : ℕ | barrierCenter (L i) + barrierScale (L i) * t i < m}) l (𝓝 (Real.exp (-t₀))) := by
  have hnn := threshold_nonneg hL ht
  refine (tail_from_tendsto hL hC (K := fun i =>
    ⌊barrierCenter (L i) + barrierScale (L i) * t i⌋₊ + 1)
    (threshold_scaled_tendsto hL ht ?_)).congr' ?_
  · filter_upwards [hnn] with i h
    have h1 := Nat.floor_le h
    have h2 := Nat.lt_floor_add_one (barrierCenter (L i) + barrierScale (L i) * t i)
    push_cast
    rw [abs_le]; constructor <;> linarith
  · filter_upwards [hnn] with i h
    rw [Ioi_eq_Ici_floor h]

theorem comp_fst_bound (hC : ∃ C : ℝ, ∀ᶠ i in l, |(r i : ℝ) - L i| ≤ C * Real.log (L i))
    (k : Filter ℝ) :
    ∃ C : ℝ, ∀ᶠ p in l ×ˢ k, |(r p.1 : ℝ) - L p.1| ≤ C * Real.log (L p.1) := by
  obtain ⟨C, hC⟩ := hC
  exact ⟨C, tendsto_fst.eventually hC⟩

/-- **Display (7).** Let the Poisson mean be `L + O(log L)`. Uniformly for `t` in a compact
interval, `a² Pr (P = ⌊b + a t⌋) → exp (-t)` and `a Pr (P > b + a t) → exp (-t)`. -/
theorem poisson_threshold_uniform (hL : Tendsto L l atTop)
    (hC : ∃ C : ℝ, ∀ᶠ i in l, |(r i : ℝ) - L i| ≤ C * Real.log (L i)) (u v : ℝ) :
    TendstoUniformlyOn (fun i t => barrierScale (L i) ^ 2 * (poissonMeasure (r i)).real
        {⌊barrierCenter (L i) + barrierScale (L i) * t⌋₊}) (fun t => Real.exp (-t)) l (Icc u v) ∧
      TendstoUniformlyOn (fun i t => barrierScale (L i) * (poissonMeasure (r i)).real
        {m : ℕ | barrierCenter (L i) + barrierScale (L i) * t < m}) (fun t => Real.exp (-t)) l
          (Icc u v) := by
  have key : ∀ F : ι → ℝ → ℝ, (∀ t₀ : ℝ, Tendsto (fun p : ι × ℝ => F p.1 p.2) (l ×ˢ 𝓝 t₀)
      (𝓝 (Real.exp (-t₀)))) → TendstoUniformlyOn F (fun t => Real.exp (-t)) l (Icc u v) := by
    intro F hF
    rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
      tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro t₀ _
    have h1 : Tendsto (fun p : ι × ℝ => Real.exp (-p.2)) (l ×ˢ 𝓝 t₀) (𝓝 (Real.exp (-t₀))) :=
      (tendsto_snd.neg).rexp
    exact ((h1.prodMk_nhds (hF t₀)).mono_left (prod_mono le_rfl nhdsWithin_le_nhds)).mono_right
      (nhds_le_uniformity _)
  exact ⟨key _ fun t₀ => mass_at_threshold (hL.comp tendsto_fst) (comp_fst_bound hC _) tendsto_snd,
    key _ fun t₀ => tail_at_threshold (hL.comp tendsto_fst) (comp_fst_bound hC _) tendsto_snd⟩

/-- **Display (8).** For fixed `x`, uniformly in `h ≥ 0`,
`Pr (P > b + a x + h) ≤ C a⁻¹ exp (-h / (2 a))`. -/
theorem poisson_far_tail (hL : Tendsto L l atTop)
    (hC : ∃ C : ℝ, ∀ᶠ i in l, |(r i : ℝ) - L i| ≤ C * Real.log (L i)) (x : ℝ) :
    ∃ C : ℝ, ∀ᶠ i in l, ∀ h : ℕ, (poissonMeasure (r i)).real
      {m : ℕ | barrierCenter (L i) + barrierScale (L i) * x + h < m} ≤
        C * (barrierScale (L i))⁻¹ * Real.exp (-(h : ℝ) / (2 * barrierScale (L i))) := by
  have hnn := threshold_nonneg hL (tendsto_const_nhds (x := x) (f := l))
  have hK := threshold_scaled_tendsto hL (tendsto_const_nhds (x := x) (f := l)) (K := fun i =>
    ⌊barrierCenter (L i) + barrierScale (L i) * x⌋₊ + 1) (by
      filter_upwards [hnn] with i h
      have h1 := Nat.floor_le h
      have h2 := Nat.lt_floor_add_one (barrierCenter (L i) + barrierScale (L i) * x)
      push_cast
      rw [abs_le]; constructor <;> linarith)
  have hgap := ratio_gap_tendsto hL hC hK
  refine ⟨Real.exp (-x) + 1, ?_⟩
  filter_upwards [hnn, hgap.2, hgap.1.eventually_const_le (show (1 / 2 : ℝ) < 1 by norm_num),
    (tail_majorant_tendsto hL hC hK).eventually_le_const (lt_add_one _),
    (barrierScale_tendsto hL).eventually_gt_atTop 0] with i h0 h1 h2 h3 ha h
  set K := ⌊barrierCenter (L i) + barrierScale (L i) * x⌋₊ + 1 with hKd
  have hset : {m : ℕ | barrierCenter (L i) + barrierScale (L i) * x + h < m} = Ici (K + h) := by
    rw [Ioi_eq_Ici_floor (by positivity), Nat.floor_add_natCast h0, hKd]
    congr 1; omega
  rw [hset]
  have hKpos : (0 : ℝ) < K := (r i).coe_nonneg.trans_lt h1
  have hgap0 : 0 < 1 - (r i : ℝ) / K := by linarith [(div_lt_one hKpos).2 h1]
  have h4 : pmass (r i) K / (1 - (r i : ℝ) / K) ≤ (Real.exp (-x) + 1) * (barrierScale (L i))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ ha, mul_comm]; exact h3
  have h5 : ((r i : ℝ) / K) ^ h ≤ Real.exp (-(h : ℝ) / (2 * barrierScale (L i))) := by
    have h6 : 1 / (2 * barrierScale (L i)) ≤ 1 - (r i : ℝ) / K := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h7 := Real.one_sub_le_exp_neg (1 - (r i : ℝ) / K)
    rw [sub_sub_cancel] at h7
    calc ((r i : ℝ) / K) ^ h ≤ Real.exp (-(1 / (2 * barrierScale (L i)))) ^ h := by
          gcongr; exact h7.trans (by gcongr)
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  exact (poisson_tail_le (r i) h1 h).trans (mul_le_mul h4 h5 (by positivity) (by positivity))

end ErdosBarrierHeights
