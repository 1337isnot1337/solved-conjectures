import Conjectures.PartialCubeProfiles.Mission
import Conjectures.PartialCubeProfiles.Test
import Conjectures.PartialCubeProfiles.Tail
import Conjectures.PartialCubeProfiles.Max

/-! # The formalization goal -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PartialCubeProfiles

variable {d : ℕ}

/-! ## The walk -/

lemma position_eq (ω : Steps d) (n : ℕ) : Mission.position ω n = pos ω n := by
  funext i
  rw [Mission.position, pos, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [vec, Pi.single_apply]
  by_cases h : (ω k).1 = i
  · simp [h]
  · simp [h, Ne.symm h]

lemma cube_eq (z : Site d) (r : ℕ) : Mission.cube z r = cube z r := by
  ext x
  rw [mem_cube, Mission.cube, Finset.mem_image]
  constructor
  · rintro ⟨a, -, rfl⟩ k
    have := (a k).2
    beta_reduce
    rw [abs_le]; constructor <;> omega
  · intro h
    have h1 := fun k => abs_le.1 (h k)
    refine ⟨fun k => ⟨(x k - z k + r).toNat, by have := h1 k; omega⟩, Finset.mem_univ _, funext fun k => ?_⟩
    have := h1 k
    change z k + (((x k - z k + r).toNat : ℕ) : ℤ) - r = x k
    omega

lemma scale_eq (d n : ℕ) : Mission.scale d n = rad d n := rfl

lemma walkLaw_eq [NeZero d] : Mission.walkLaw d = W d := by
  have h : Measure.uniformOfFinset (Finset.univ : Finset (Fin d × Bool)) = coin d := by
    refine Measure.ext_of_singleton fun e => ?_
    rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), coin, Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
    congr 1
    simp [mul_comm]
  rw [Mission.walkLaw, W, h]

/-- The mass allowance. -/
noncomputable def bud : WithTop ℝ → ℝ≥0∞
  | none => ∞
  | some t => ENNReal.ofReal t

lemma bud_top : bud ⊤ = ∞ := rfl
lemma bud_coe (t : ℝ) : bud (t : WithTop ℝ) = ENNReal.ofReal t := rfl

lemma bud_pos {b : WithTop ℝ} (hb : 0 < b) : 0 < bud b := by
  induction b using WithTop.recTopCoe with
  | top => exact ENNReal.zero_lt_top
  | coe t => rw [bud_coe, ENNReal.ofReal_pos]; exact_mod_cast hb

lemma sites_eq (ω : Steps d) (i j : ℕ) [DecidableEq (Site d)] : (Finset.Icc i j).image (Mission.position ω) = sites ω i j := by
  ext x; simp [sites, position_eq]

lemma qual_iff {ω : Steps d} {p : ℝ} {b : WithTop ℝ} (hb : 0 < b) {n : ℕ} (hn : 0 < rad d n) {r : ℕ} {z : Site d} {i j : ℕ} :
    Mission.Qualifies ω p b n r z i j ↔ Qual ω p (bud b) n r z i j := by
  classical
  have hl : (∀ t : ℝ, b = (t : WithTop ℝ) → ((Finset.Icc i j).card : ℝ) ≤ t * Mission.scale d n ^ d) ↔
      ((j + 1 - i : ℕ) : ℝ≥0∞) ≤ bud b * ENNReal.ofReal (rad d n ^ d) := by
    rw [Nat.card_Icc, scale_eq]
    induction b using WithTop.recTopCoe with
    | top => simp [bud_top, ENNReal.top_mul (ENNReal.ofReal_pos.2 (pow_pos hn d)).ne']
    | coe t =>
      have ht : 0 < t := by exact_mod_cast hb
      rw [bud_coe, ← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)]
      exact ⟨fun h => h t rfl, fun h s hs => by rw [← WithTop.coe_injective hs]; exact h⟩
  have hc : (((Mission.cube z r) ∩ (Finset.Icc i j).image (Mission.position ω)).card : ℝ) = ((cube z r ∩ sites ω i j).card : ℝ) := by
    congr 2
    ext x; simp [cube_eq, sites, position_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, hl.1 h4, by rw [cube_eq] at h5; refine h5.trans (le_of_eq ?_); rw [← hc, cube_eq]⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, hl.2 h4, ?_⟩
    rw [← cube_eq] at h5
    refine h5.trans (le_of_eq ?_)
    rw [cube_eq] at hc ⊢; exact hc.symm

/-! ## Profiles -/

variable [NeZero d]

lemma density_eq (hd : 3 ≤ d) (h : Eu d → ℝ) (x : Eu d) : Mission.traceDensity (gg d) h x = dens h x := by
  have h1 := ks_mul_gg hd
  have h2 : gg d ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact zero_ne_one h1
  rw [Mission.traceDensity, dens, show ks d = 1 / gg d by rw [eq_div_iff h2, h1]]
  congr 2; ring

/-- A profile of the formalization goal agrees almost everywhere with one of the constraint set. -/
lemma feas_fsb (hd : 3 ≤ d) {p : ℝ} {b : WithTop ℝ} {a : ℝ} {h : Eu d → ℝ} (H : Mission.Feasible (gg d) p b a h) :
    ∃ h' : Eu d → ℝ, (∀ᵐ x, h x = h' x) ∧ Fsb p (bud b) 1 a h' := by
  obtain ⟨ha, h0, hLp, ⟨G, hG, hw, hE⟩, hb, hc⟩ := H
  let h' : Eu d → ℝ := fun x => max (hLp.aestronglyMeasurable.mk h x) 0
  have he : ∀ᵐ x, h x = h' x := by
    filter_upwards [hLp.aestronglyMeasurable.ae_eq_mk, h0] with x h1 h2
    change h x = max _ 0
    rw [← h1, max_eq_left h2]
  let G' : Eu d → Eu d := fun x => (InnerProductSpace.toDual ℝ (Eu d)).symm (G x)
  have hGi : ∀ x i, G' x i = G x (ev i) := fun x i => by
    have h1 : inner ℝ (G' x) (ev i) = G x (ev i) := InnerProductSpace.toDual_symm_apply
    rw [← h1, ev, EuclideanSpace.inner_single_right]; simp
  refine ⟨h', he, ⟨⟨(hLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable).max measurable_const, fun x => le_max_right _ _,
    ⟨(memLp_congr_ae he).1 hLp, G', ?_, ?_, ?_⟩, ?_⟩, ?_⟩⟩
  · exact (InnerProductSpace.toDual ℝ (Eu d)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hG
  · intro i φ hφ hφc
    have h1 := hw (ev i) φ (hφ.of_le (by exact_mod_cast le_top)) hφc
    simp only [hGi]
    rw [← h1]
    exact integral_congr_ae (he.mono fun x hx => by beta_reduce; rw [← hx]; rfl)
  · rw [mul_one]
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun x => ?_))) hE
    beta_reduce
    rw [LinearIsometryEquiv.norm_map]
  · induction b using WithTop.recTopCoe with
    | top => exact le_top
    | coe t =>
      obtain ⟨h1, h2⟩ := hb t rfl
      rw [bud_coe, lintegral_congr_ae (g := fun x => ENNReal.ofReal (h x ^ 2)) (he.mono fun x hx => by beta_reduce; rw [hx]),
        ← ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq h1.aestronglyMeasurable).1 h1) (ae_of_all _ fun x => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal h2
  · refine hc.trans (le_of_eq ?_)
    rw [cov]
    refine setIntegral_congr_ae (Qb_closed a).measurableSet (he.mono fun x hx _ => ?_)
    rw [density_eq hd, dens, dens, hx]

/-- A profile of the constraint set is one of the formalization goal. -/
lemma fsb_feas (hd : 3 ≤ d) {p : ℝ} {b : WithTop ℝ} (hb : 0 < b) {a : ℝ} (ha : 0 < a) {h : Eu d → ℝ} (H : Fsb p (bud b) 1 a h) :
    Mission.Feasible (gg d) p b a h := by
  obtain ⟨⟨hm, h0, hH, hM⟩, hc⟩ := H
  have hloc := hH.locInt hd
  obtain ⟨hLp, G, hG, hw, hE⟩ := hH
  have hGl : ∀ i, LocallyIntegrable fun x => G x i := fun i => by
    have h1 : MemLp (fun x => G x i) 2 volume := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hG
    exact h1.locallyIntegrable one_le_two
  refine ⟨ha, ae_of_all _ h0, hLp, ⟨fun x => InnerProductSpace.toDual ℝ (Eu d) (G x), ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (InnerProductSpace.toDual ℝ (Eu d)).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hG
  · intro v φ hφ hφc
    have c1 : ∀ i, Continuous (pd i φ) := fun i => (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have c2 : ∀ i, HasCompactSupport (pd i φ) := fun i => hφc.fderiv_apply ℝ (ev i)
    have i1 : ∀ i, Integrable fun x => h x * pd i φ x := fun i => by
      simpa [mul_comm] using hloc.integrable_smul_left_of_hasCompactSupport (c1 i) (c2 i)
    have i2 : ∀ i, Integrable fun x => G x i * φ x := fun i => by
      simpa [mul_comm] using (hGl i).integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
    have e1 : ∀ x, h x * fderiv ℝ φ x v = ∑ i, v i * (h x * pd i φ x) := fun x => by
      rw [fderiv_coord, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∀ x, InnerProductSpace.toDual ℝ (Eu d) (G x) v * φ x = ∑ i, v i * (G x i * φ x) := fun x => by
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [RCLike.inner_apply, conj_trivial]; ring
    simp only [e1, e2]
    rw [integral_finsetSum _ fun i _ => (i1 i).const_mul _, integral_finsetSum _ fun i _ => (i2 i).const_mul _, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul, hw.test_one hloc hGl hφ hφc i]; ring
  · rw [mul_one] at hE
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun x => ?_))) hE
    beta_reduce
    rw [LinearIsometryEquiv.norm_map]
  · intro t ht
    have ht0 : 0 < t := by rw [ht] at hb; exact_mod_cast hb
    rw [ht, bud_coe] at hM
    have h1 : Integrable fun x => h x ^ 2 := by
      refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)]
      exact hM.trans_lt ENNReal.ofReal_lt_top
    refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 h1, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _) (hm.pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal ht0.le hM
  · refine hc.trans (le_of_eq ?_)
    rw [cov]
    exact setIntegral_congr_fun (Qb_closed a).measurableSet fun x _ => (density_eq hd h x).symm

/-! ## Limits along witnesses -/

/-- The filter of the witnesses whose radii are close to `ρ R_n`. -/
noncomputable def nearF (ω : Steps d) (p : ℝ) (b : WithTop ℝ) (ρ : ℝ) : Filter (ℕ × ℕ × Site d × ℕ × ℕ) :=
  (comap (fun a => a.1) atTop ⊓ comap (fun a => (a.2.1 : ℝ) / rad d a.1) (𝓝 ρ)) ⊓ 𝓟 {a | Mission.Qualifies ω p b a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2}

omit [NeZero d] in
lemma near_of_lim {ω : Steps d} {p : ℝ} {b : WithTop ℝ} {ρ : ℝ} {stat : ℕ → Site d → ℕ → ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun a : ℕ × ℕ × Site d × ℕ × ℕ => stat a.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) (nearF ω p b ρ) (𝓝 c)) : Mission.NearLimit ω p b ρ stat c := by
  intro ε hε
  have h1 := Metric.tendsto_nhds.1 h ε hε
  have hb := (((atTop_basis (α := ℕ)).comap (fun a : ℕ × ℕ × Site d × ℕ × ℕ => a.1)).inf
    ((Metric.nhds_basis_ball (x := ρ)).comap fun a : ℕ × ℕ × Site d × ℕ × ℕ => (a.2.1 : ℝ) / rad d a.1)).inf_principal
      {a | Mission.Qualifies ω p b a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2}
  obtain ⟨⟨N, δ⟩, ⟨-, hδ⟩, hs⟩ := hb.eventually_iff.1 h1
  refine ⟨δ, hδ, (eventually_ge_atTop N).mono fun n hn r z i j hq hr => ?_⟩
  have := hs (x := (n, r, z, i, j)) ⟨⟨hn, by change dist _ _ < δ; rw [Real.dist_eq]; exact hr⟩, hq⟩
  rwa [Real.dist_eq] at this

lemma log_ratio {ι : Type*} {L : Filter ι} {n : ι → ℕ} (hn : Tendsto n L atTop) {y : ι → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in L, (n a : ℝ) ^ (1 / 2 - ε) ≤ y a ∧ y a ≤ (n a : ℝ) ^ (1 / 2 + ε)) :
    Tendsto (fun a => Real.log (1 + y a) / Real.log (n a)) L (𝓝 (1 / 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hl : Tendsto (fun a => Real.log (n a)) L atTop := log_nat_tendsto.comp hn
  filter_upwards [h (ε / 3) (by positivity), hl.eventually_gt_atTop 0, hl.eventually_gt_atTop (Real.log 2 * 3 / ε), hn.eventually_ge_atTop 1] with a ⟨h1, h2⟩ h3 h4 h5
  have hn0 : (0 : ℝ) < n a := by exact_mod_cast h5
  have hn1 : (1 : ℝ) ≤ n a := by exact_mod_cast h5
  have p1 : 0 < (n a : ℝ) ^ (1 / 2 - ε / 3) := Real.rpow_pos_of_pos hn0 _
  have p2 : 1 ≤ (n a : ℝ) ^ (1 / 2 + ε / 3) := Real.one_le_rpow hn1 (by positivity)
  have l1 : (1 / 2 - ε / 3) * Real.log (n a) ≤ Real.log (1 + y a) := by
    rw [← Real.log_rpow hn0]; exact Real.log_le_log p1 (by linarith)
  have l2 : Real.log (1 + y a) ≤ Real.log 2 + (1 / 2 + ε / 3) * Real.log (n a) := by
    rw [← Real.log_rpow hn0, ← Real.log_mul two_ne_zero (by positivity)]
    exact Real.log_le_log (by linarith) (by linarith)
  rw [div_lt_iff₀ hε] at h4
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ h3]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ h3]; nlinarith

omit [NeZero d] in
lemma rad_pos_ev (hd : 3 ≤ d) : ∀ᶠ n in atTop, 0 < rad d n := (rad_tendsto hd).eventually_gt_atTop 0

/-- **The formalization goal** of the written result, with its definitions. -/
theorem moving_cube_limits (d : ℕ) (hd : 3 ≤ d) :
    let μ := Mission.walkLaw d
    ∃ (g : ℝ) (ρ : ℝ → WithTop ℝ → ℝ) (H : ℝ → WithTop ℝ → Mission.Space d → ℝ),
      0 < g ∧ HasSum (fun k : ℕ => (μ {ω | Mission.position ω k = 0}).toReal) g ∧
      (∀ p : ℝ, 0 < p → p < 1 →
        (∀ b : WithTop ℝ, 0 < b → Mission.Optimum g p b (ρ p b) (H p b) ∧ ρ p b ≤ ρ p ⊤) ∧
        ((∃ t : ℝ, 0 < t ∧ ρ p (t : WithTop ℝ) = ρ p ⊤) ↔ 5 ≤ d)) ∧
      (∀ᵐ ω ∂μ, ∀ p : ℝ, 0 < p → p < 1 → ∀ b : WithTop ℝ, 0 < b →
        let D := Mission.radius ω p b
        let near := Mission.NearLimit ω p b (ρ p b)
        Tendsto (fun n : ℕ => (D n : ℝ) / Mission.scale d n) atTop (𝓝 (ρ p b)) ∧
        Tendsto (fun n : ℕ => (2 * (D n : ℝ) + 1) ^ d / Mission.scale d n ^ d)
          atTop (𝓝 ((2 * ρ p b) ^ d)) ∧
        near (fun n z _ _ => Real.log (1 + ‖Mission.asVector z‖) / Real.log (n : ℝ)) (1 / 2) ∧
        ∀ φ : Mission.Space d → ℝ, Continuous φ → HasCompactSupport φ →
          near (Mission.occupation ω φ) (∫ x : Mission.Space d, φ x * (H p b x) ^ 2) ∧
          near (Mission.traceStat ω φ) (∫ x : Mission.Space d, φ x * Mission.traceDensity g (H p b) x)) := by
  have hne : NeZero d := ⟨by omega⟩
  intro μ
  have hμ : μ = W d := walkLaw_eq
  rw [hμ]
  have hg : 0 < gg d := by
    have h1 := ks_mul_gg hd
    by_contra hcon
    have := mul_nonpos_of_nonneg_of_nonpos (ks_pos hd).le (not_lt.1 hcon)
    linarith
  refine ⟨gg d, fun p b => rho d p (bud b), fun p b => Hpb d p (bud b), hg, ?_, fun p hp hp1 => ⟨fun b hb => ⟨⟨?_, fun a h H => ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · have h1 := (Gr_summable (d := d) hd 0 0).hasSum
    simp only [zero_add] at h1
    simp only [position_eq]
    rw [show gg d = ∑' i : ℕ, Pr {ω : Steps d | pos ω i = 0} by simp [gg, Gr]]
    exact h1
  · exact fsb_feas hd hb (rho_spec hd hp hp1 (bud_pos hb)).1 (Hpb_spec hd hp hp1 (bud_pos hb))
  · obtain ⟨h', he, hF⟩ := feas_fsb hd H
    refine ⟨(rho_iff hd hp hp1 (bud_pos hb) H.1).1 ⟨h', hF⟩, fun e => ?_⟩
    rw [e] at hF
    filter_upwards [he, rho_unique hd hp hp1 (bud_pos hb) hF (Hpb_spec hd hp hp1 (bud_pos hb))] with x h1 h2
    rw [h1, h2]
  · exact rho_le_top hd hp hp1 (bud_pos hb)
  · rw [← rho_top_iff hd hp hp1]
    constructor
    · rintro ⟨t, ht, e⟩
      exact ⟨ENNReal.ofReal t, ENNReal.ofReal_pos.2 ht, ENNReal.ofReal_lt_top, e⟩
    · rintro ⟨b, hb, hbt, e⟩
      refine ⟨b.toReal, ENNReal.toReal_pos hb.ne' hbt.ne, ?_⟩
      change rho d p (ENNReal.ofReal b.toReal) = rho d p ∞
      rw [ENNReal.ofReal_toReal hbt.ne, e]
  · filter_upwards [largest_cubes hd] with ω hω p hp hp1 b hb
    obtain ⟨t1, t2, -, -, t3⟩ := hω p hp hp1 (bud b) (bud_pos hb)
    intro D near
    have hD : ∀ᶠ n in atTop, Dn ω p (bud b) n = D n := (rad_pos_ev hd).mono fun n hn => by
      change sSup _ = sSup _
      congr 1; ext r
      exact exists_congr fun z => exists_congr fun i => exists_congr fun j => (qual_iff hb hn).symm
    have f1 : Tendsto (fun a : ℕ × ℕ × Site d × ℕ × ℕ => a.1) (nearF ω p b (rho d p (bud b))) atTop := tendsto_comap.mono_left (inf_le_left.trans inf_le_left)
    have f2 : Tendsto (fun a : ℕ × ℕ × Site d × ℕ × ℕ => (a.2.1 : ℝ) / rad d a.1) (nearF ω p b (rho d p (bud b))) (𝓝 (rho d p (bud b))) :=
      tendsto_comap.mono_left (inf_le_left.trans inf_le_right)
    have f3 : ∀ᶠ a in nearF ω p b (rho d p (bud b)), Qual ω p (bud b) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by
      have h1 : ∀ᶠ a in nearF ω p b (rho d p (bud b)), a ∈ {a : ℕ × ℕ × Site d × ℕ × ℕ | Mission.Qualifies ω p b a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2} :=
        (inf_le_right : nearF ω p b (rho d p (bud b)) ≤ _) (mem_principal_self _)
      filter_upwards [h1, f1.eventually (rad_pos_ev hd)] with a h2 h3
      exact (qual_iff hb h3).1 h2
    obtain ⟨u1, u2⟩ := t3 f1 f3 f2
    refine ⟨t1.congr' (hD.mono fun n hn => by rw [hn]; rfl), ?_, near_of_lim (log_ratio f1 u1), fun φ hφ hc => ⟨near_of_lim ?_, near_of_lim ?_⟩⟩
    · rw [mul_pow]; exact t2.congr' (hD.mono fun n hn => by rw [hn]; rfl)
    · refine ((tendsto_pi_nhds.1 u2) (none, ⟨φ, hφ, hc⟩)).congr' (f3.mono fun a ha => ?_)
      have h1 := ha.one_le
      have h2 := ha.le
      beta_reduce
      rw [gam, Ioc_Icc h1, show a.2.2.2.1 - 1 + (a.2.2.2.2 + 1 - a.2.2.2.1) = a.2.2.2.2 by omega]
      simp only [Mission.occupation, Mission.weight, position_eq]; rfl
    · have e1 : ∫ x : Mission.Space d, φ x * Mission.traceDensity (gg d) (Hpb d p (bud b)) x = prof (Hpb d p (bud b)) (some (star d), ⟨φ, hφ, hc⟩) := by
        simp only [density_eq hd]; rfl
      rw [e1]
      refine ((tendsto_pi_nhds.1 u2) (some (star d), ⟨φ, hφ, hc⟩)).congr' (f3.mono fun a ha => ?_)
      have h2 := ha.le
      beta_reduce
      rw [gam_star _ _ _ ha.one_le (by omega), Mission.traceStat, sites_eq]; rfl

end PartialCubeProfiles
