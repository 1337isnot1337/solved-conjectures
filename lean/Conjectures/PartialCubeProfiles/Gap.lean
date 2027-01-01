import Conjectures.PartialCubeProfiles.Approx

/-! # The exact gap in a smooth test -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal RealInnerProductSpace

namespace PartialCubeProfiles

variable {d : ℕ}

/-- Almost everywhere convergence without an increase of the square integral is convergence in the mean. -/
lemma l2_of_ae {u : ℕ → Eu d → ℝ} {v : Eu d → ℝ} (hu : ∀ n, Integrable fun x => u n x ^ 2)
    (hm : ∀ n, AEStronglyMeasurable (u n) volume) (hvm : AEStronglyMeasurable v volume)
    (hv : Integrable fun x => v x ^ 2) (hle : ∀ n, ∫ x, u n x ^ 2 ≤ ∫ x, v x ^ 2)
    (hlim : ∀ᵐ x, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    Tendsto (fun n => ∫ x, (u n x - v x) ^ 2) atTop (𝓝 0) := by
  have hd : ∀ n, Integrable fun x => (u n x - v x) ^ 2 := fun n =>
    (((hu n).const_mul 2).add (hv.const_mul 2)).mono' (((hm n).sub hvm).pow 2) (ae_of_all _ fun x => by
      simp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; nlinarith [_root_.sq_nonneg (u n x + v x)])
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (integral_nonneg fun x => by positivity), ?_⟩
  intro ε hε
  by_contra hcon
  rw [not_eventually] at hcon
  have : NeBot (atTop ⊓ 𝓟 {n | ¬ ∫ x, (u n x - v x) ^ 2 < ε}) := by
    exact frequently_mem_iff_neBot.1 hcon
  have hi : ∀ n, Integrable fun x => 2 * u n x ^ 2 + 2 * v x ^ 2 - (u n x - v x) ^ 2 := fun n =>
    (((hu n).const_mul 2).add (hv.const_mul 2)).sub (hd n)
  have h1 := fatou_real (μ := volume) (l := atTop ⊓ 𝓟 {n | ¬ ∫ x, (u n x - v x) ^ 2 < ε})
    (u := fun n x => 2 * u n x ^ 2 + 2 * v x ^ 2 - (u n x - v x) ^ 2) (v := fun x => 4 * v x ^ 2)
    (C := fun _ => 4 * (∫ x, v x ^ 2) - ε) (c := 4 * (∫ x, v x ^ 2) - ε)
    (fun n x => by nlinarith [_root_.sq_nonneg (u n x + v x)]) hi
    (by
      filter_upwards [hlim] with x hx
      have h2 := ((((hx.pow 2).const_mul 2).add_const (2 * v x ^ 2)).sub ((hx.sub_const (v x)).pow 2))
      rw [show 2 * v x ^ 2 + 2 * v x ^ 2 - (v x - v x) ^ 2 = 4 * v x ^ 2 by ring] at h2
      exact h2.mono_left inf_le_left)
    tendsto_const_nhds
    (by
      refine eventually_inf_principal.2 (Eventually.of_forall fun n hn => ?_)
      simp only [mem_ofPred_eq, not_lt] at hn
      have e : ∫ x, (2 * u n x ^ 2 + 2 * v x ^ 2 - (u n x - v x) ^ 2) =
          2 * (∫ x, u n x ^ 2) + 2 * (∫ x, v x ^ 2) - ∫ x, (u n x - v x) ^ 2 := by
        have i1 : Integrable fun x => 2 * u n x ^ 2 + 2 * v x ^ 2 := ((hu n).const_mul 2).add (hv.const_mul 2)
        rw [integral_sub i1 (hd n), integral_add ((hu n).const_mul 2) (hv.const_mul 2), integral_const_mul, integral_const_mul]
      rw [e]; linarith [hle n])
  have h2 := h1.2
  rw [integral_const_mul] at h2; linarith

/-- The Cauchy–Schwarz inequality. -/
lemma cs {f g : Eu d → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    |∫ x, f x * g x| ≤ √(∫ x, f x ^ 2) * √(∫ x, g x ^ 2) := by
  have h1 := abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)
  have e : ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2]; simp [mul_comm]
  have n : ∀ {k : Eu d → ℝ} (hk : MemLp k 2 volume), ‖hk.toLp k‖ = √(∫ x, k x ^ 2) := fun hk => by
    rw [Lp.norm_toLp, sqrt_eLp hk, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    simp
  rwa [e, n, n] at h1

lemma l2_sq {f : Eu d → ℝ} (h : MemLp f 2 volume) : Integrable fun x => f x ^ 2 :=
  (memLp_two_iff_integrable_sq h.aestronglyMeasurable).1 h

/-- Products of sequences that converge in the mean square. -/
lemma prod_lim {a b : ℕ → Eu d → ℝ} {A B ψ : Eu d → ℝ} (ha : ∀ n, MemLp (a n) 2 volume) (hb : ∀ n, MemLp (b n) 2 volume)
    (hA : MemLp A 2 volume) (hB : MemLp B 2 volume) (h1 : Tendsto (fun n => ∫ x, (a n x - A x) ^ 2) atTop (𝓝 0))
    (h2 : Tendsto (fun n => ∫ x, (b n x - B x) ^ 2) atTop (𝓝 0)) (hψ : Continuous ψ) {M : ℝ} (hM : ∀ x, |ψ x| ≤ M) :
    Tendsto (fun n => ∫ x, ψ x * (a n x * b n x)) atTop (𝓝 (∫ x, ψ x * (A x * B x))) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hψm : ∀ {k : Eu d → ℝ}, MemLp k 2 volume → MemLp (fun x => ψ x * k x) 2 volume := fun {k} hk =>
    MemLp.of_le_mul (c := M) hk (hψ.aestronglyMeasurable.mul hk.aestronglyMeasurable) (ae_of_all _ fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  have hψs : ∀ {k : Eu d → ℝ}, MemLp k 2 volume → √(∫ x, (ψ x * k x) ^ 2) ≤ M * √(∫ x, k x ^ 2) := fun {k} hk => by
    rw [← Real.sqrt_sq hM0, ← Real.sqrt_mul (by positivity), ← integral_const_mul]
    refine Real.sqrt_le_sqrt (integral_mono (l2_sq (hψm hk)) ((l2_sq hk).const_mul _) fun x => ?_)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [(abs_le.1 (hM x)).1]) ((le_abs_self _).trans (hM x))) (by positivity)
  have hmul : ∀ {k l : Eu d → ℝ}, MemLp k 2 volume → MemLp l 2 volume → Integrable fun x => k x * l x := fun hk hl =>
    hk.integrable_mul hl
  set s := fun n => √(∫ x, (a n x - A x) ^ 2)
  set t := fun n => √(∫ x, (b n x - B x) ^ 2)
  have hs : Tendsto s atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto _).comp h1; rw [Real.sqrt_zero] at this; exact this
  have ht : Tendsto t atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto _).comp h2; rw [Real.sqrt_zero] at this; exact this
  have key : ∀ n, |(∫ x, ψ x * (a n x * b n x)) - ∫ x, ψ x * (A x * B x)| ≤
      M * s n * t n + M * √(∫ x, A x ^ 2) * t n + M * s n * √(∫ x, B x ^ 2) := fun n => by
    have da : MemLp (fun x => a n x - A x) 2 volume := (ha n).sub hA
    have db : MemLp (fun x => b n x - B x) 2 volume := (hb n).sub hB
    have i1 := hmul (hψm da) db
    have i2 := hmul (hψm hA) db
    have i3 := hmul (hψm da) hB
    have i4 : Integrable fun x => ψ x * (a n x * b n x) := by simpa only [mul_assoc] using hmul (hψm (ha n)) (hb n)
    have i5 : Integrable fun x => ψ x * (A x * B x) := by simpa only [mul_assoc] using hmul (hψm hA) hB
    have i12 : Integrable fun x => ψ x * (a n x - A x) * (b n x - B x) + ψ x * A x * (b n x - B x) := i1.add i2
    rw [← integral_sub i4 i5, show (fun x => ψ x * (a n x * b n x) - ψ x * (A x * B x)) = fun x =>
      (ψ x * (a n x - A x) * (b n x - B x) + ψ x * A x * (b n x - B x)) + ψ x * (a n x - A x) * B x by funext x; ring,
      integral_add i12 i3, integral_add i1 i2]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact (cs (hψm da) db).trans (mul_le_mul_of_nonneg_right (hψs da) (Real.sqrt_nonneg _))
    · exact (cs (hψm hA) db).trans (mul_le_mul_of_nonneg_right (hψs hA) (Real.sqrt_nonneg _))
    · exact (cs (hψm da) hB).trans (mul_le_mul_of_nonneg_right (hψs da) (Real.sqrt_nonneg _))
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) key ?_)
  have := (((hs.const_mul M).mul ht).add (ht.const_mul (M * √(∫ x, A x ^ 2)))).add ((hs.const_mul M).mul_const (√(∫ x, B x ^ 2)))
  simpa using this

/-- Mollification converges in the mean square. -/
lemma mol_L2 {u : Eu d → ℝ} (h : MemLp u 2 volume) :
    (∀ n, MemLp (mol n volume u) 2 volume) ∧ Tendsto (fun n => ∫ x, (mol n volume u x - u x) ^ 2) atTop (𝓝 0) := by
  have h1 : LocallyIntegrable u := h.locallyIntegrable one_le_two
  have h2 := l2_sq h
  have hm : ∀ n, AEStronglyMeasurable (mol n volume u) volume := fun n => (mol_smooth n h1).continuous.aestronglyMeasurable
  have h3 : ∀ n, Integrable fun x => mol n volume u x ^ 2 := fun n =>
    (mol_int n h2).1.mono' ((hm n).pow 2) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact mol_sq n h1 h2.locallyIntegrable x)
  exact ⟨fun n => (memLp_two_iff_integrable_sq (hm n)).2 (h3 n), l2_of_ae h3 hm h.aestronglyMeasurable h2
    (fun n => (integral_mono (h3 n) (mol_int n h2).1 (mol_sq n h1 h2.locallyIntegrable)).trans (mol_int n h2).2.le) (mol_ae h1)⟩

/-- The value of a smooth test on a square. -/
lemma tst_sq {h : Eu d → ℝ} {G : Eu d → Eu d} (hm : AEStronglyMeasurable h volume) (hh : ∀ R, IntegrableOn (fun x => h x ^ 2) (Metric.ball 0 R))
    (hl : LocallyIntegrable h) (hG : MemLp G 2 volume) (hw : WG h G) {φ : Eu d → ℝ} (hφ : Smooth φ) (hc : HasCompactSupport φ) :
    ∫ x, tst φ x * h x ^ 2 = ∑ i, 2 * (∫ x, pd i φ x * (h x * G x i)) - ∫ x, gsq φ x * h x ^ 2 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball 0
  have h0 : ∀ x ∉ Metric.ball (0 : Eu d) R, x ∉ tsupport φ := fun x hx h => hx (hR h)
  let k := indicator (Metric.ball (0 : Eu d) (R + 1)) h
  have hk : MemLp k 2 volume := by
    refine (memLp_two_iff_integrable_sq (hm.indicator Metric.isOpen_ball.measurableSet)).2 ?_
    have : (fun x => k x ^ 2) = indicator (Metric.ball (0 : Eu d) (R + 1)) fun x => h x ^ 2 := by
      funext x; simp only [k, indicator]; split_ifs <;> simp
    rw [this]; exact (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 (hh _)
  have hkh : ∀ x ∈ Metric.ball (0 : Eu d) R, k x = h x := fun x hx =>
    indicator_of_mem (Metric.ball_subset_ball (by linarith) hx) _
  have hmk : ∀ n, ∀ x ∈ Metric.ball (0 : Eu d) R, mol n volume h x = mol n volume k x := fun n x hx => by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ Metric.ball (0 : Eu d) (R + 1)
    · simp only [k, indicator_of_mem hy]
    · rw [mem_ball_zero_iff] at hx hy
      have h1 := norm_le_norm_add_norm_sub' y x
      rw [norm_sub_rev] at h1
      beta_reduce
      rw [ker_zero_one n (by linarith : 1 ≤ ‖x - y‖), mul_zero, mul_zero]
  have hGi : ∀ i, MemLp (fun x => G x i) 2 volume := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i : Eu d →L[ℝ] ℝ).comp_memLp' hG
  -- the identity for the mollified functions
  have e1 : ∀ n, ∫ x, tst φ x * (mol n volume k x * mol n volume k x) =
      ∑ i, 2 * (∫ x, pd i φ x * (mol n volume k x * mol n volume (fun y => G y i) x)) -
        ∫ x, gsq φ x * (mol n volume k x * mol n volume k x) := fun n => by
    have hs := mol_smooth n hl
    have e := int_tst hφ hc (hs.mul hs)
    have sw : ∀ ψ : Eu d → ℝ, (∀ x, x ∉ tsupport φ → ψ x = 0) → ∀ u : Eu d → ℝ,
        ∫ x, ψ x * (mol n volume h x * u x) = ∫ x, ψ x * (mol n volume k x * u x) := fun ψ hψ u =>
      integral_congr_ae (ae_of_all _ fun x => by
        by_cases hx : x ∈ Metric.ball (0 : Eu d) R
        · beta_reduce; rw [hmk n x hx]
        · beta_reduce; rw [hψ x (h0 x hx), zero_mul, zero_mul])
    have sw2 : ∀ ψ : Eu d → ℝ, (∀ x, x ∉ tsupport φ → ψ x = 0) →
        ∫ x, ψ x * (mol n volume h x * mol n volume h x) = ∫ x, ψ x * (mol n volume k x * mol n volume k x) := fun ψ hψ => by
      rw [sw ψ hψ]
      simp only [mul_comm (mol n volume k _) (mol n volume h _)]
      exact sw ψ hψ _
    rw [sw2 _ fun x hx => tst_zero hx] at e
    rw [e, ← sw2 _ fun x hx => gsq_zero hx]
    have i1 : ∀ i, Integrable fun x => pd i φ x * (mol n volume h x * mol n volume (fun y => G y i) x) := fun i =>
      int_cs (pd_smooth hφ i).continuous (pd_supp hc i)
        (hs.continuous.mul (mol_smooth n ((hGi i).locallyIntegrable one_le_two)).continuous)
    have i2 : Integrable fun x => gsq φ x * (mol n volume h x * mol n volume h x) :=
      int_cs (gsq_cont hφ) (gsq_supp hc) (hs.continuous.mul hs.continuous)
    have i3 : Integrable fun x => ∑ i, 2 * (pd i φ x * (mol n volume h x * mol n volume (fun y => G y i) x)) :=
      integrable_finsetSum _ fun i _ => (i1 i).const_mul 2
    have e2 : ∀ x, ∑ i, pd i φ x * pd i (fun y => mol n volume h y * mol n volume h y) x =
        ∑ i, 2 * (pd i φ x * (mol n volume h x * mol n volume (fun y => G y i) x)) := fun x =>
      Finset.sum_congr rfl fun i _ => by rw [pd_mul (hs.diff x) (hs.diff x), mol_pd n hl hw]; ring
    simp only [e2]
    rw [integral_sub i3 i2, integral_finsetSum _ fun i _ => (i1 i).const_mul 2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, sw (pd i φ) fun x hx => image_eq_zero_of_notMem_tsupport fun h' => hx (tsupport_pd φ i h')]
  obtain ⟨Mt, -, hMt⟩ := bdd_of_supp (tst_cont hφ) (tst_supp hc)
  obtain ⟨Mg, -, hMg⟩ := bdd_of_supp (gsq_cont hφ) (gsq_supp hc)
  obtain ⟨a1, a2⟩ := mol_L2 hk
  have l1 := prod_lim a1 a1 hk hk a2 a2 (tst_cont hφ) hMt
  have l2 := prod_lim a1 a1 hk hk a2 a2 (gsq_cont hφ) hMg
  have l3 : ∀ i, Tendsto (fun n => ∫ x, pd i φ x * (mol n volume k x * mol n volume (fun y => G y i) x)) atTop
      (𝓝 (∫ x, pd i φ x * (k x * G x i))) := fun i => by
    obtain ⟨b1, b2⟩ := mol_L2 (hGi i)
    obtain ⟨M, -, hM⟩ := bdd_of_supp (pd_smooth hφ i).continuous (pd_supp hc i)
    exact prod_lim a1 b1 hk (hGi i) a2 b2 (pd_smooth hφ i).continuous hM
  have l4 := (tendsto_finsetSum Finset.univ fun i _ => (l3 i).const_mul 2).sub l2
  simp only [← e1] at l4
  have e3 := tendsto_nhds_unique l1 l4
  have back : ∀ ψ : Eu d → ℝ, (∀ x, x ∉ tsupport φ → ψ x = 0) → ∫ x, ψ x * (k x * k x) = ∫ x, ψ x * h x ^ 2 := fun ψ hψ =>
    integral_congr_ae (ae_of_all _ fun x => by
      by_cases hx : x ∈ Metric.ball (0 : Eu d) R
      · beta_reduce; rw [hkh x hx, pow_two]
      · beta_reduce; rw [hψ x (h0 x hx), zero_mul, zero_mul])
  rw [back _ fun x hx => tst_zero hx, back _ fun x hx => gsq_zero hx] at e3
  rw [e3]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ Metric.ball (0 : Eu d) R
  · beta_reduce; rw [hkh x hx]
  · beta_reduce
    rw [image_eq_zero_of_notMem_tsupport fun h' => h0 x hx (tsupport_pd φ i h'), zero_mul, zero_mul]

/-- **The gap in a smooth test.** -/
theorem gap {h : Eu d → ℝ} {G : Eu d → Eu d} (hm : AEStronglyMeasurable h volume) (hh : ∀ R, IntegrableOn (fun x => h x ^ 2) (Metric.ball 0 R))
    (hl : LocallyIntegrable h) (hG : MemLp G 2 volume) (hw : WG h G) {φ : Eu d → ℝ} (hφ : Smooth φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => ‖G x - h x • grad φ x‖ ^ 2) ∧
    ∫ x, ‖G x - h x • grad φ x‖ ^ 2 = (∫ x, ‖G x‖ ^ 2) - ∫ x, tst φ x * h x ^ 2 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball 0
  have hl2 : LocallyIntegrable fun x => h x ^ 2 := locInt_of_balls hh
  have hGi : ∀ i, MemLp (fun x => G x i) 2 volume := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i : Eu d →L[ℝ] ℝ).comp_memLp' hG
  have j1 : Integrable fun x => ‖G x‖ ^ 2 := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG
  have j2 : Integrable fun x => gsq φ x * h x ^ 2 := by
    simpa only [smul_eq_mul] using hl2.integrable_smul_left_of_hasCompactSupport (gsq_cont hφ) (gsq_supp hc)
  have j3 : ∀ i, Integrable fun x => pd i φ x * (h x * G x i) := fun i => by
    have k1 : MemLp (fun x => pd i φ x * h x) 2 volume := by
      refine (memLp_two_iff_integrable_sq ((pd_smooth hφ i).continuous.aestronglyMeasurable.mul hm)).2 ?_
      have := hl2.integrable_smul_left_of_hasCompactSupport ((pd_smooth hφ i).continuous.pow 2) (sq_supp (pd_supp hc i))
      refine this.congr (ae_of_all _ fun x => ?_)
      simp only [smul_eq_mul, Pi.mul_apply, Pi.pow_apply, mul_pow]
    refine (k1.integrable_mul (hGi i)).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.mul_apply, mul_assoc]
  have e : ∀ x, ‖G x - h x • grad φ x‖ ^ 2 = (‖G x‖ ^ 2 - ∑ i, 2 * (pd i φ x * (h x * G x i))) + gsq φ x * h x ^ 2 := fun x => by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, gsq, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PiLp.sub_apply, PiLp.smul_apply, grad_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]; ring
  have j4 : Integrable fun x => ∑ i, 2 * (pd i φ x * (h x * G x i)) := integrable_finsetSum _ fun i _ => (j3 i).const_mul 2
  have j5 : Integrable fun x => ‖G x‖ ^ 2 - ∑ i, 2 * (pd i φ x * (h x * G x i)) := j1.sub j4
  simp only [e]
  refine ⟨j5.add j2, ?_⟩
  rw [integral_add j5 j2, integral_sub j1 j4, integral_finsetSum _ fun i _ => (j3 i).const_mul 2, tst_sq hm hh hl hG hw hφ hc]
  simp only [integral_const_mul]; ring

end PartialCubeProfiles
