import Conjectures.PartialCubeProfiles.Weight
import Conjectures.PartialCubeProfiles.Upper

/-! # Identification of the occupation measure of the tilted walk -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal RealInnerProductSpace

namespace PartialCubeProfiles

variable {d : ℕ}

/-- A density tested to zero by all functions vanishing in the box is zero off the box. -/
lemma zero_off {L : ℝ} (hL : 0 < L) {h : Eu d → ℝ} (hh : ∀ g : Eu d → ℝ, Continuous g → HasCompactSupport g → Integrable fun x => g x * h x ^ 2)
    (h0 : ∀ g : Eu d → ℝ, Continuous g → HasCompactSupport g → (∀ x ∈ bxD d L, g x = 0) → ∫ x, g x * h x ^ 2 = 0) :
    ∀ᵐ x, x ∉ bxD d L → h x = 0 := by
  have hfr : volume (frontier (bxD d L)) = 0 := (bxD_convex L).addHaar_frontier volume
  have hne : (bxD d L).Nonempty := ⟨0, fun i => by simpa using hL⟩
  have h1 : ∀ n : ℕ, ∀ᵐ x, chiL ((n : ℝ) + 1) x * Metric.infDist x (bxD d L) * h x ^ 2 = 0 := fun n => by
    have c1 : Continuous fun x : Eu d => chiL ((n : ℝ) + 1) x * Metric.infDist x (bxD d L) :=
      (chiL_cont _).mul (Metric.continuous_infDist_pt _)
    have c2 : HasCompactSupport fun x : Eu d => chiL ((n : ℝ) + 1) x * Metric.infDist x (bxD d L) :=
      (chiL_supp (by positivity)).mul_right
    exact (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (mul_nonneg (chi_nonneg _) Metric.infDist_nonneg) (by positivity))
      (hh _ c1 c2)).1 (h0 _ c1 c2 fun x hx => by rw [Metric.infDist_zero_of_mem hx, mul_zero])
  filter_upwards [ae_all_iff.2 h1, measure_eq_zero_iff_ae_notMem.1 hfr] with x hx hxf hxD
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  have h2 := hx n
  rw [chiL_one (by positivity) (by linarith), one_mul] at h2
  have hxc : x ∉ closure (bxD d L) := fun h => hxf ⟨h, fun h' => hxD (interior_subset h')⟩
  have h3 : 0 < Metric.infDist x (bxD d L) := by
    refine lt_of_le_of_ne Metric.infDist_nonneg fun h => hxc ?_
    exact (Metric.mem_closure_iff_infDist_zero hne).2 h.symm
  simpa [h3.ne'] using h2

namespace TD

variable (T : TD d)

/-- The profile of the tilt. -/
noncomputable def u : Eu d → ℝ := indicator (bxD d T.L) T.f

/-- The mass of the tilt. -/
noncomputable def m : ℝ := ∫ x, T.u x ^ 2

/-- The energy integral of the tilt. -/
noncomputable def E : ℝ := ∫ x, T.κ x * T.u x ^ 2

/-- The radius of a ball containing the box. -/
noncomputable def R : ℝ := d * T.L + 1

/-- The potential, cut off. -/
noncomputable def κc (x : Eu d) : ℝ := T.κ x * chiL T.R x

lemma R_pos : 0 < T.R := by have := T.Lpos; unfold R; positivity

lemma chi_box {x : Eu d} (hx : x ∈ bxD d T.L) : chiL T.R x = 1 :=
  chiL_one T.R_pos (mem_ball_zero_iff.1 (bxD_ball T.Lpos.le hx)).le

lemma κc_cont : Continuous T.κc := T.κ_cont.mul (chiL_cont _)
lemma κc_supp : HasCompactSupport T.κc := (chiL_supp T.R_pos).mul_left

lemma u_mul (g : Eu d → ℝ) (x : Eu d) : g x * T.u x ^ 2 = indicator (bxD d T.L) (fun x => g x * T.f x ^ 2) x := by
  by_cases hx : x ∈ bxD d T.L
  · rw [u, indicator_of_mem hx, indicator_of_mem hx]
  · rw [u, indicator_of_notMem hx, indicator_of_notMem hx]; ring

lemma u_int {g : Eu d → ℝ} (hg : Continuous g) : Integrable fun x => g x * T.u x ^ 2 := by
  simp only [T.u_mul]
  refine (integrable_indicator_iff (bxD_open _).measurableSet).2 ?_
  exact ((hg.mul (T.f_smooth.continuous.pow 2)).continuousOn.integrableOn_compact (isCompact_closedBall 0 (d * T.L + 1))).mono_set
    ((bxD_ball T.Lpos.le).trans Metric.ball_subset_closedBall)

lemma u_sq_int : Integrable fun x => T.u x ^ 2 := by simpa using T.u_int (g := fun _ => 1) continuous_const

lemma u_pos {x : Eu d} (hx : x ∈ bxD d T.L) : 0 < T.u x := by rw [u, indicator_of_mem hx]; exact T.f_pos hx

lemma m_pos : 0 < T.m := by
  refine lt_of_le_of_ne (integral_nonneg fun x => by positivity) fun h => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) T.u_sq_int).1 h.symm
  have h2 : volume (bxD d (T.L : ℝ)) = 0 := measure_mono_null (fun x hx => ?_) (ae_iff.1 h1)
  · exact ((bxD_open _).measure_pos volume ⟨0, fun i => by simpa using T.Lpos⟩).ne' h2
  · exact (pow_pos (T.u_pos hx) 2).ne'

/-- **Identification of the limit.** -/
theorem ident (hd : 3 ≤ d) {h : Eu d → ℝ} {D : ℝ} (hp : Prof h D ∞)
    (h0 : ∀ g : Eu d → ℝ, Continuous g → HasCompactSupport g → (∀ x ∈ bxD d T.L, g x = 0) → ∫ x, g x * h x ^ 2 = 0)
    (hm : ∫ x, chiL T.R x * h x ^ 2 = T.m)
    (hE : ∀ R : ℕ, ∀ φ : Eu d → ℝ, Smooth φ → tsupport φ ⊆ Metric.ball 0 R → ∀ δ > 0,
      ∃ φ', Continuous (tst φ') ∧ HasCompactSupport (tst φ') ∧ (∀ x, |tst φ x - tst φ' x| ≤ δ) ∧
        ∫ x, tst φ' x * h x ^ 2 ≤ ∫ x, T.κc x * h x ^ 2) (g : Eu d → ℝ) :
    ∫ x, g x * h x ^ 2 = ∫ x, g x * T.u x ^ 2 := by
  have hgr := hp.hom.grow hd
  have hz := zero_off T.Lpos (fun g a b => hgr.integrable_mul a b) h0
  have hi : Integrable fun x => h x ^ 2 := by
    refine (hgr.integrable_mul (chiL_cont T.R) (chiL_supp T.R_pos)).congr ?_
    filter_upwards [hz] with x hx
    by_cases hxD : x ∈ bxD d T.L
    · rw [T.chi_box hxD, one_mul]
    · rw [hx hxD]; ring
  have hκi := hgr.integrable_mul T.κc_cont T.κc_supp
  set ν := volume.withDensity fun x => ENNReal.ofReal (h x ^ 2) with hν
  have hνg : ∀ g : Eu d → ℝ, ∫ x, g x ∂ν = ∫ x, g x * h x ^ 2 := fun g => by
    rw [hν, integral_withDensity_eq_integral_toReal_smul (hp.meas.pow_const 2).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
  have hE' : ∀ φ : Eu d → ℝ, Smooth φ → HasCompactSupport φ → ∫ x, tst φ x ∂ν ≤ ∫ x, T.κc x * h x ^ 2 := fun φ h1 h2 => by
    rw [hνg]
    obtain ⟨R', hR'⟩ := h2.isCompact.isBounded.subset_ball 0
    obtain ⟨R, hR⟩ := exists_nat_ge R'
    have hi0 : 0 ≤ ∫ x, h x ^ 2 := integral_nonneg fun x => by positivity
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨φ', c1, c2, c3, c4⟩ := hE R φ h1 (hR'.trans (Metric.ball_subset_ball hR)) (ε / ((∫ x, h x ^ 2) + 1)) (by positivity)
    have i1 := hgr.integrable_mul c1 c2
    calc _ ≤ ∫ x, (tst φ' x * h x ^ 2 + ε / ((∫ x, h x ^ 2) + 1) * h x ^ 2) := by
          refine integral_mono (hgr.integrable_mul (tst_cont h1) (tst_supp h2)) (i1.add (hi.const_mul _)) fun x => ?_
          beta_reduce
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (c3 x)).2]) (by positivity)
      _ = (∫ x, tst φ' x * h x ^ 2) + ε / ((∫ x, h x ^ 2) + 1) * ∫ x, h x ^ 2 := by
          rw [integral_add i1 (hi.const_mul _), integral_const_mul]
      _ ≤ _ := by
          refine add_le_add c4 ?_
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨h', hp', he⟩ := dual_prof hd (gA_nonneg D) (m := ν) (fun x R hR => by
      have h1 := hp.hom.ball hd x (R := R) (by linarith)
      rw [hν, withDensity_apply _ Metric.isOpen_ball.measurableSet, ← ofReal_integral_eq_lintegral_ofReal h1.1 (ae_of_all _ fun x => by positivity)]
      exact ENNReal.ofReal_le_ofReal h1.2) hE' le_top
  simp only [hνg] at he
  rw [he]
  have hgr' := hp'.hom.grow hd
  have hz' := zero_off T.Lpos (fun g a b => hgr'.integrable_mul a b) fun g a b c => by rw [← he]; exact h0 g a b c
  obtain ⟨-, G, hG, hw, hGE⟩ := hp'.hom
  have hGE' : ∫ x, ‖G x‖ ^ 2 ≤ ∫ x, T.κ x * h' x ^ 2 := by
    refine hGE.trans (le_of_eq ?_)
    rw [he]
    refine integral_congr_ae ?_
    filter_upwards [hz'] with x hx
    by_cases hxD : x ∈ bxD d T.L
    · rw [κc, T.chi_box hxD, mul_one]
    · rw [hx hxD]; ring
  obtain ⟨c, hc⟩ := ground T.Lpos T.f_smooth (fun x hx => T.f_pos hx) T.κ_cont (fun x hx => T.κ_eq hx) hp'.hom.meas hgr'.int
    (locInt_of_balls (hgr'.locInt hp'.hom.meas)) hG hw hz' hGE'
  have hcu : ∀ᵐ x, h' x ^ 2 = c ^ 2 * T.u x ^ 2 := by
    filter_upwards [hc, hz'] with x h1 h2
    by_cases hxD : x ∈ bxD d T.L
    · rw [h1 hxD, u, indicator_of_mem hxD]; ring
    · rw [h2 hxD, u, indicator_of_notMem hxD]; ring
  have hc2 : c ^ 2 = 1 := by
    have h1 : c ^ 2 * T.m = T.m := by
      have h3 : ∫ x, c ^ 2 * T.u x ^ 2 = c ^ 2 * T.m := integral_const_mul _ _
      rw [← h3, ← hm, he]
      refine integral_congr_ae ?_
      filter_upwards [hcu, hz'] with x h1 h2
      by_cases hxD : x ∈ bxD d T.L
      · rw [T.chi_box hxD, one_mul, h1]
      · rw [h2 hxD, u, indicator_of_notMem hxD]; ring
    exact mul_right_cancel₀ T.m_pos.ne' (h1.trans (one_mul _).symm)
  refine integral_congr_ae ?_
  filter_upwards [hcu] with x hx
  rw [hx, hc2, one_mul]

/-- The number of steps of the tilt at scale `k`. -/
noncomputable def N (k : ℕ) : ℕ := ⌊T.m * (k : ℝ) ^ d⌋₊

lemma N_le (k : ℕ) : (T.N k : ℝ) ≤ T.m * (k : ℝ) ^ d := Nat.floor_le (mul_nonneg T.m_pos.le (by positivity))

lemma N_lim (hd : 3 ≤ d) : Tendsto (fun k : ℕ => (T.N k : ℝ) / (k : ℝ) ^ d) atTop (𝓝 T.m) :=
  (tendsto_nat_floor_mul_div_atTop T.m_pos.le).comp ((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop)

/-- Finitely many constraints force the occupation measure of a path in the box to be close to that of the tilt. -/
theorem force [NeZero d] (hd : 3 ≤ d) {q : ℝ} (hq : 0 ≤ q) (Φ : Finset (Eu d → ℝ)) (hΦ : ∀ φ ∈ Φ, Continuous φ ∧ HasCompactSupport φ)
    {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (P : ℕ → ℝ → Site d → Steps d → ℕ → Prop) (ψ : ℕ → Eu d → ℝ),
      (∀ j, ∃ q' > q, Good q' (P j)) ∧ (∀ j, Smooth (ψ j) ∧ HasCompactSupport (ψ j)) ∧
      ∀ k : ℕ, n ≤ k → ∀ ω, (∀ i < T.N k, (k : ℝ)⁻¹ • emb (pos ω i) ∈ bxD d T.L) → (∀ j ≤ n, P j k 0 ω (T.N k)) →
        (∀ j ≤ n, occT k 0 ω (T.N k) (tst (ψ j)) ≤ occT k 0 ω (T.N k) T.κc + 1 / ((n : ℝ) + 1)) →
        ∀ φ ∈ Φ, |occT k 0 ω (T.N k) φ - ∫ x, φ x * T.u x ^ 2| ≤ ε := by
  obtain ⟨F, hFc, hF, hlim⟩ := family hd hq
  have hT : Good (d := d) (q + 1) fun _ _ _ _ => True :=
    ⟨fun _ _ _ => dep_const _ _, ⟨0, le_rfl, Eventually.of_forall fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩,
      0, le_rfl, Eventually.of_forall fun _ _ => by simp [Pr]⟩
  obtain ⟨P, hPr⟩ := (hFc.insert fun _ _ _ _ => True).exists_eq_range (insert_nonempty _ _)
  have hPF : ∀ j, P j = (fun _ _ _ _ => True) ∨ P j ∈ F := fun j => by
    have : P j ∈ insert (fun _ _ _ _ => True) F := hPr ▸ ⟨j, rfl⟩
    exact this
  choose S hSc hS1 hS2 using dense_tests d
  have h0s : Smooth (fun _ : Eu d => (0 : ℝ)) ∧ HasCompactSupport (fun _ : Eu d => (0 : ℝ)) := ⟨contDiff_const, HasCompactSupport.zero⟩
  obtain ⟨ψ, hψr⟩ := ((countable_iUnion hSc).insert fun _ : Eu d => (0 : ℝ)).exists_eq_range (insert_nonempty _ _)
  have hψ : ∀ j, Smooth (ψ j) ∧ HasCompactSupport (ψ j) := fun j => by
    have : ψ j ∈ insert (fun _ : Eu d => (0 : ℝ)) (⋃ R, S R) := hψr ▸ ⟨j, rfl⟩
    rcases this with h | h
    · rw [h]; exact h0s
    · obtain ⟨R, hR⟩ := mem_iUnion.1 h
      exact ⟨(hS1 R _ hR).1, (isCompact_closedBall (0 : Eu d) R).of_isClosed_subset (isClosed_tsupport _)
        ((hS1 R _ hR).2.trans Metric.ball_subset_closedBall)⟩
  by_contra hcon
  push Not at hcon
  choose k hk ω hin hP hE φ hφ hbad using fun n => hcon n P ψ (fun j => (hPF j).elim (fun h => ⟨q + 1, by simp, h ▸ hT⟩) (hF _)) hψ
  have hkt : Tendsto k (hyperfilter ℕ) atTop := (tendsto_atTop_mono hk tendsto_id).mono_left Nat.hyperfilter_le_atTop
  have hk0 := hkt.eventually_gt_atTop 0
  obtain ⟨h, hp, h1, -⟩ := hlim ℕ (hyperfilter ℕ) (fun n => k n) (fun _ => 0) ω (fun n => T.N (k n)) ∞
    (tendsto_natCast_atTop_atTop.comp hkt)
    (by
      intro Q hQ
      obtain ⟨j, rfl⟩ : Q ∈ range P := hPr ▸ mem_insert_of_mem _ hQ
      exact Nat.hyperfilter_le_atTop ((eventually_ge_atTop j).mono fun n hn => hP n j hn))
    fun c hc => absurd hc not_top_lt
  have hgr := hp.hom.grow hd
  have hid := T.ident hd hp
    (fun g a b c => tendsto_nhds_unique (h1 g a b) (tendsto_const_nhds.congr fun n => by
      rw [occT, Finset.sum_eq_zero fun i hi => ?_, zero_div]
      rw [zero_add]; exact c _ (hin n i (Finset.mem_range.1 hi))))
    (tendsto_nhds_unique (h1 _ (chiL_cont _) (chiL_supp T.R_pos)) (((T.N_lim hd).comp hkt).congr fun n => by
      have : ∀ i ∈ Finset.range (T.N (k n)), chiL T.R ((k n : ℝ)⁻¹ • emb (0 + pos (ω n) i)) = 1 := fun i hi => by
        rw [zero_add]; exact T.chi_box (hin n i (Finset.mem_range.1 hi))
      rw [occT, Finset.sum_congr rfl this]; simp))
    (fun R φ a b δ hδ => by
      obtain ⟨φ', hφ', hcl⟩ := hS2 R φ a b δ hδ
      obtain ⟨j, hj⟩ : φ' ∈ range ψ := hψr ▸ mem_insert_of_mem _ (mem_iUnion.2 ⟨R, hφ'⟩)
      have c := hψ j
      rw [hj] at c
      refine ⟨φ', tst_cont c.1, tst_supp c.2, hcl, ?_⟩
      have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
      have h3 := (h1 _ T.κc_cont T.κc_supp).add h2
      rw [add_zero] at h3
      refine le_of_tendsto_of_tendsto (h1 _ (tst_cont c.1) (tst_supp c.2)) h3 ?_
      refine Nat.hyperfilter_le_atTop ((eventually_ge_atTop j).mono fun n hn => ?_)
      have := hE n j hn
      rwa [hj] at this)
  have h4 : ∀ᶠ n in hyperfilter ℕ, ∀ φ ∈ Φ, |occT (k n) 0 (ω n) (T.N (k n)) φ - ∫ x, φ x * T.u x ^ 2| < ε :=
    (Finset.eventually_all Φ).2 fun φ hφ => by
      have := h1 φ (hΦ φ hφ).1 (hΦ φ hφ).2
      rw [hid] at this
      filter_upwards [Metric.tendsto_nhds.1 this ε hε] with n hn
      rwa [Real.dist_eq] at hn
  obtain ⟨n, hn⟩ := h4.exists
  exact absurd (hn _ (hφ n)) (not_lt.2 (hbad n).le)

end TD

end PartialCubeProfiles
