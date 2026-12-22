import Conjectures.SphereFiveLimit
import Conjectures.SphereFiveNoFour
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# An interval of forbidden distances

Four measurable sets still do not suffice at distances slightly beyond the extreme one.
-/

open MeasureTheory Set Topology Filter Metric Module
open scoped Quaternion Real

namespace SphereFive

theorem norm_coeC (z : ℂ) : ‖(z : ℍ[ℝ])‖ = ‖z‖ := by
  have h : ‖(z : ℍ[ℝ])‖^2 = ‖z‖^2 := by
    rw [← N_add, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [N₁, N₂]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem integrable_mul_right {F : ℍ[ℝ] → ℝ} (hF : Integrable F) {z : ℂ} (hz : z ≠ 0) :
    Integrable fun x : ℍ[ℝ] => F (x*z) := by
  have nz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let u : ℍ[ℝ] := ‖z‖⁻¹ • (z : ℍ[ℝ])
  have hu : ‖u‖ = 1 := by
    simp only [u]
    rw [norm_smul, norm_inv, norm_norm, norm_coeC, inv_mul_cancel₀ nz.ne']
  have h1 := (mp_rmul hu).integrable_comp_of_integrable (hF.comp_smul nz.ne')
  refine h1.congr (Eventually.of_forall fun x => ?_)
  change F (‖z‖ • (x*(‖z‖⁻¹ • (z : ℍ[ℝ])))) = F (x*z)
  rw [mul_smul_comm, smul_inv_smul₀ nz.ne']

theorem integral_mul_right (F : ℍ[ℝ] → ℝ) {z : ℂ} (hz : z ≠ 0) :
    ∫ x, F (x*z) = (‖z‖^4)⁻¹*∫ x, F x := by
  have nz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let u : ℍ[ℝ] := ‖z‖⁻¹ • (z : ℍ[ℝ])
  have hu : ‖u‖ = 1 := by
    simp only [u]
    rw [norm_smul, norm_inv, norm_norm, norm_coeC, inv_mul_cancel₀ nz.ne']
  have h1 := (rmul u hu).measurePreserving.integral_comp
    (rmul u hu).toHomeomorph.measurableEmbedding fun x => F (‖z‖ • x)
  have h2 := Measure.integral_comp_smul (volume : Measure ℍ[ℝ]) F ‖z‖
  rw [Quaternion.finrank_eq_four, smul_eq_mul, abs_of_pos (by positivity)] at h2
  rw [← h2, ← h1]
  congr 1; ext x; congr 1
  change x*z = ‖z‖ • (x*(‖z‖⁻¹ • (z : ℍ[ℝ])))
  rw [mul_smul_comm, smul_inv_smul₀ nz.ne']

theorem real_ind {S : Set ℍ[ℝ]} (hS : MeasurableSet S) : volume.real S = ∫ x, ind S x := by
  rw [← integral_indicator_one hS]; rfl

/-- Invariance up to null sets. -/
def AInv (S : Set ℍ[ℝ]) : Prop := ∀ z : ℂ, z ≠ 0 → ∀ᵐ g : ℍ[ℝ], g*z ∈ S ↔ g ∈ S

theorem dens_mul {S : Set ℍ[ℝ]} (hS : MeasurableSet S) (hi : AInv S) (g : ℍ[ℝ]) {z : ℂ}
    (hz : z ≠ 0) (r : ℝ) : dens S (g*z) (r*‖z‖) = ‖z‖^4*dens S g r := by
  have nz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 := integral_mul_right (ind (S ∩ closedBall (g*z) (r*‖z‖))) hz
  rw [← real_ind (hS.inter isClosed_closedBall.measurableSet)] at h1
  have h2 : ∫ x, ind (S ∩ closedBall (g*z) (r*‖z‖)) (x*z) = dens S g r := by
    rw [dens, real_ind (hS.inter isClosed_closedBall.measurableSet)]
    refine integral_congr_ae ?_
    filter_upwards [hi z hz] with x hx
    have h3 : x*z ∈ closedBall (g*z) (r*‖z‖) ↔ x ∈ closedBall g r := by
      rw [mem_closedBall, mem_closedBall, dist_eq_norm, dist_eq_norm, ← sub_mul, norm_mul,
        norm_coeC, mul_le_mul_iff_left₀ nz]
    unfold ind
    by_cases h : x ∈ S ∩ closedBall g r
    · rw [indicator_of_mem h, indicator_of_mem (show x*z ∈ S ∩ _ from ⟨hx.mpr h.1, h3.mpr h.2⟩)]
    · rw [indicator_of_notMem h,
        indicator_of_notMem fun h4 : x*z ∈ S ∩ _ => h ⟨hx.mp h4.1, h3.mp h4.2⟩]
  rw [h2] at h1
  rw [h1]
  change dens S (g*z) (r*‖z‖) = ‖z‖^4*((‖z‖^4)⁻¹*dens S (g*z) (r*‖z‖))
  rw [mul_inv_cancel_left₀ (by positivity)]

/-- Points of density one, seen at scales proportional to the norm. -/
def Dens (S : Set ℍ[ℝ]) : Set ℍ[ℝ] :=
  {g | g ≠ 0 ∧ Tendsto (fun n => dens S g (η n*‖g‖)/vol (η n*‖g‖)) atTop (𝓝 1)}

theorem Dens_inv {S : Set ℍ[ℝ]} (hS : MeasurableSet S) (hi : AInv S) : Inv (Dens S) := by
  rintro g ⟨g0, hg⟩ z hz
  have nz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine ⟨mul_ne_zero g0 (coe_ne hz), hg.congr fun n => ?_⟩
  rw [norm_mul, norm_coeC, ← mul_assoc, dens_mul hS hi g hz,
    show vol (η n*‖g‖*‖z‖) = ‖z‖^4*vol (η n*‖g‖) by unfold vol; ring,
    mul_div_mul_left _ _ (by positivity)]

theorem Dens_meas {S : Set ℍ[ℝ]} (hS : MeasurableSet S) : MeasurableSet (Dens S) := by
  refine (measurableSet_singleton (0:ℍ[ℝ])).compl.inter
    (measurableSet_tendsto_fun (fun n => ?_) measurable_const)
  refine Measurable.div ?_ ?_
  · have h1 : MeasurableSet {p : ℍ[ℝ] × ℍ[ℝ] | p.2 ∈ S ∧ dist p.2 p.1 ≤ η n*‖p.1‖} := by
      refine (measurable_snd hS).inter (IsClosed.measurableSet ?_)
      exact isClosed_le (continuous_snd.dist continuous_fst)
        (continuous_const.mul continuous_fst.norm)
    exact (measurable_measure_prodMk_left (ν := volume) h1).ennreal_toReal
  · unfold vol
    exact (((continuous_const.mul continuous_norm).pow 4).mul continuous_const).measurable

theorem Dens_ae {S : Set ℍ[ℝ]} (hS : MeasurableSet S) : ∀ᵐ g : ℍ[ℝ], g ∈ S → g ∈ Dens S := by
  have h1 := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℍ[ℝ]) S
  rw [ae_restrict_iff' hS] at h1
  have h2 : ∀ᵐ g : ℍ[ℝ], g ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [h1, h2] with g hg g0 hgS
  refine ⟨g0, ?_⟩
  have n0 : 0 < ‖g‖ := norm_pos_iff.mpr g0
  have h3 : Tendsto (fun n => η n*‖g‖) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using ηt.mul_const ‖g‖,
      Eventually.of_forall fun n => mul_pos (η0 n) n0⟩
  have h4 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ((hg hgS).comp h3)
  refine h4.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [ENNReal.toReal_div, ← vol_eq g (mul_pos (η0 n) n0).le]; rfl

theorem un_eq {m : ℝ} (hm : 0 < m) : un m = Pt (m^2/(1+m^2)) := by
  have p : (0:ℝ) < 1+m^2 := by positivity
  have h1 : ‖B m‖ = √(1+m^2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← N_add]; congr 1; simp [N₁, N₂, B]
  have h2 : √(1-m^2/(1+m^2)) = (√(1+m^2))⁻¹ := by
    rw [← Real.sqrt_inv]; congr 1; field_simp; ring
  have h3 : √(m^2/(1+m^2)) = (√(1+m^2))⁻¹*m := by
    rw [Real.sqrt_div (sq_nonneg m), Real.sqrt_sq hm.le]; ring
  unfold un
  rw [h1]
  ext <;> simp [Pt, h2, h3, B]

/-- Every point at the forbidden distance lies on the parametrised circle. -/
theorem forb_param {m : ℝ} (hm : 0 < m) {x y : ℍ[ℝ]} (hx : ‖x‖ = 1) (hy : y ≠ 0)
    (h : Forb m x y) : ∃ θ ∈ Ioc 0 π, ∃ z : ℂ, z ≠ 0 ∧ y = x*(R θ*un m)*z := by
  have x0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  have hxx : x*star x = 1 := by
    have := star_mul_self (star x)
    rw [star_star, norm_star, hx] at this; simpa using this
  obtain ⟨β, z, hz, e⟩ := polar (star x*y) (mul_ne_zero (star_ne_zero.mpr x0) hy)
  have hn : 0 < N₁ (star x*y)+N₂ (star x*y) := by
    rw [N_add]; exact pow_pos (norm_pos_iff.mpr (mul_ne_zero (star_ne_zero.mpr x0) hy)) 2
  have p : (0:ℝ) < 1+m^2 := by positivity
  have er : N₂ (star x*y)/(N₁ (star x*y)+N₂ (star x*y)) = m^2/(1+m^2) := by
    rw [div_eq_div_iff hn.ne' p.ne']
    unfold Forb at h
    linear_combination h
  rw [er, ← un_eq hm] at e
  have ey : y = x*(R β*un m*z) := by rw [← e, ← mul_assoc, hxx, one_mul]
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ioc Real.pi_pos β 0
  rw [zero_add] at hk
  have hc : Real.cos (k*π) ≠ 0 := by
    have h1 := Real.sin_sq_add_cos_sq (k*π)
    rw [Real.sin_int_mul_pi] at h1
    intro h2; rw [h2] at h1; norm_num at h1
  refine ⟨β-k • π, hk, (Real.cos (k*π) : ℂ)*z, mul_ne_zero (by exact_mod_cast hc) hz, ?_⟩
  have e2 : ((R β : ℂ) : ℍ[ℝ]) = Real.cos (k*π) • ((R (β-k • π) : ℂ) : ℍ[ℝ]) := by
    have h1 : R β = R (β-k • π)*R (k*π) := by rw [← R_add]; congr 1; rw [zsmul_eq_mul]; ring
    have h2 : R (k*π) = ((Real.cos (k*π) : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [Complex.ofReal_re]; rfl
      · rw [Complex.ofReal_im]; exact Real.sin_int_mul_pi k
    rw [h1, h2, Quaternion.coeComplex_mul, Quaternion.coeComplex_coe, ← Quaternion.coe_commutes,
      Quaternion.coe_mul_eq_smul]
  rw [ey, e2, Quaternion.coeComplex_mul, Quaternion.coeComplex_coe, Quaternion.coe_mul_eq_smul]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]

/-- Points of density one of a set with almost no forbidden pairs form no forbidden pair. -/
theorem Dens_indep {S : Set ℍ[ℝ]} (hS : MeasurableSet S) (hi : AInv S) {m : ℝ} (hm : 0 < m)
    (h : ∀ᵐ θ ∂Q, ∀ᵐ g : ℍ[ℝ], ¬ (g ∈ S ∧ g*(R θ*un m) ∈ S)) {x y : ℍ[ℝ]} (hx : x ∈ Dens S)
    (hy : y ∈ Dens S) : ¬ Forb m x y := by
  intro hf
  have inv := Dens_inv hS hi
  -- normalise
  wlog h1 : ‖x‖ = 1 generalizing x
  · have n0 : ‖x‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hx.1)
    refine this ((inv.real_smul n0 x).mpr hx) ?_ ?_
    · have := (forb_mul_right (m := m) (g := y) (h := x) (z := ((‖x‖⁻¹ : ℝ) : ℂ))
        (by exact_mod_cast n0)).mpr hf.symm
      rw [Quaternion.coeComplex_coe, ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul] at this
      exact this.symm
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx.1)]
  obtain ⟨θ₀, hθ₀, z, hz, e⟩ := forb_param hm h1 hy.1 hf
  have hy' : x*(R θ₀*un m) ∈ Dens S := by rw [e] at hy; exact (inv.mul_iff hz).mp hy
  have n1 (θ : ℝ) : ‖x*(R θ*un m)‖ = 1 := by rw [norm_mul, h1, norm_step, one_mul]
  have ev {w : ℍ[ℝ]} (hw : w ∈ Dens S) (nw : ‖w‖ = 1) :
      ∀ᶠ n in atTop, 7/8*vol (η n) < dens S w (η n) := by
    filter_upwards [hw.2.eventually (lt_mem_nhds (show (7:ℝ)/8 < 1 by norm_num))] with n hn
    rw [nw, mul_one] at hn
    rwa [lt_div_iff₀ (vol_pos (η0 n))] at hn
  obtain ⟨n, d1, d2⟩ := ((ev hx h1).and (ev hy' (n1 θ₀))).exists
  have hη := η0 n
  -- a nearby good angle
  have hcont : Continuous fun θ : ℝ => x*(R θ*un m) :=
    continuous_const.mul (continuous_R.mul continuous_const)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := θ₀))
    (η n/100) (by positivity)
  obtain ⟨θ, hθ, hgood⟩ : ∃ θ ∈ Ioo (max 0 (θ₀-δ)) θ₀,
      ∀ᵐ g : ℍ[ℝ], ¬ (g ∈ S ∧ g*(R θ*un m) ∈ S) := by
    by_contra hcon
    push Not at hcon
    unfold Q at h
    rw [ae_restrict_iff' measurableSet_Ioc, ae_iff] at h
    have h2 : volume (Ioo (max 0 (θ₀-δ)) θ₀) = 0 := by
      refine measure_mono_null ?_ h
      intro θ hθ h3
      exact hcon θ hθ (h3 ⟨(le_max_left _ _).trans_lt hθ.1, hθ.2.le.trans hθ₀.2⟩)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
    have : max 0 (θ₀-δ) < θ₀ := max_lt hθ₀.1 (by linarith)
    linarith
  have hd : dist (x*(R θ*un m)) (x*(R θ₀*un m)) ≤ η n/100 := by
    refine (hball ?_).le
    rw [Real.dist_eq, abs_lt]
    have := (le_max_right 0 (θ₀-δ)).trans_lt hθ.1
    constructor <;> linarith [hθ.2]
  have d3 := dens_close S hη hd
  have x0 : x ≠ 0 := hx.1
  -- two large sets of left factors meet
  let P : Set ℍ[ℝ] := {q | q ∈ closedBall 1 (η n) ∧ q*x ∈ S}
  let P' : Set ℍ[ℝ] := {q | q ∈ closedBall 1 (η n) ∧ q*(x*(R θ*un m)) ∈ S}
  have hP' : MeasurableSet P' := isClosed_closedBall.measurableSet.inter
    ((continuous_id.mul continuous_const).measurable hS)
  have hnull : volume (P ∩ P') = 0 := by
    have h2 := (mp_rmul h1).quasiMeasurePreserving.ae hgood
    refine measure_mono_null ?_ (ae_iff.mp h2)
    intro q hq h3
    exact h3 ⟨hq.1.2, by rw [mul_assoc]; exact hq.2.2⟩
  have f1 {U : Set ℍ[ℝ]} (hU : U ⊆ closedBall 1 (η n)) : volume U ≠ ⊤ :=
    ((measure_mono hU).trans_lt measure_closedBall_lt_top).ne
  have h2 : volume.real (P ∪ P') = volume.real P+volume.real P' :=
    measureReal_union₀ hP'.nullMeasurableSet hnull (f1 fun q h => h.1) (f1 fun q h => h.1)
  have h3 : volume.real (P ∪ P') ≤ vol (η n) := by
    rw [← vol_eq 1 hη.le]
    exact measureReal_mono (union_subset (fun q h => h.1) fun q h => h.1)
      measure_closedBall_lt_top.ne
  rw [h2, dens_unit hS h1, dens_unit hS (n1 θ)] at h3
  linarith [vol_pos hη]

/-- Weak limits of four-colourings give four-colourings at the limit distance. -/
theorem col_limit {A : ℕ → Fin 4 → Set ℍ[ℝ]} {m : ℕ → ℝ} {m₀ : ℝ} (hc : ∀ n, Col (m n) (A n))
    (h0 : 0 < m₀) (hml : Tendsto m atTop (𝓝 m₀)) : ∃ A' : Fin 4 → Set ℍ[ℝ], Col m₀ A' := by
  obtain ⟨ψ, f, hψ, hf⟩ := weak_limits (volume : Measure ℍ[ℝ]) (φ := fun n i => ind (A n i))
    (fun n i => ind_meas ((hc n).meas i)) (fun n i => ind_nonneg _) (fun n i => ind_le _)
  choose fm f0 f1 hw using hf
  have fb (i : Fin 4) (x : ℍ[ℝ]) : |f i x| ≤ 1 := abs_le.mpr ⟨by linarith [f0 i x], f1 i x⟩
  let S : Fin 4 → Set ℍ[ℝ] := fun i => {x | 0 < f i x}
  have Sm (i : Fin 4) : MeasurableSet (S i) := measurableSet_lt measurable_const (fm i)
  have Sinv (i : Fin 4) : AInv (S i) := by
    intro z hz
    have nz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have cz : (z : ℍ[ℝ]) ≠ 0 := coe_ne hz
    have mz : Measurable fun x : ℍ[ℝ] => x*z := (continuous_mul_const _).measurable
    have h1 : (fun x => f i (x*z)) =ᵐ[volume] f i := by
      refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ hs => ?_) (fun s _ hs => ?_)
        fun s hs hs2 => ?_
      · have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hs⟩
        exact bint (C := 1) ((fm i).comp mz) fun _ => fb i _
      · have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hs⟩
        exact bint (C := 1) (fm i) fun _ => fb i _
      · have i1 : Integrable (ind s) volume :=
          (integrable_indicator_iff hs).mpr (integrableOn_const hs2.ne)
        have e1 (p : ℍ[ℝ] → ℝ) : ∫ x in s, p x = ∫ x, p x*ind s x := by
          rw [← integral_indicator hs]
          congr 1; ext x; by_cases hx : x ∈ s <;> simp [ind, hx]
        have e2 (p : ℍ[ℝ] → ℝ) : ∫ x, p (x*z)*ind s x = (‖z‖^4)⁻¹*∫ x, p x*ind s (x*(z⁻¹ : ℂ)) := by
          rw [← integral_mul_right _ hz]
          congr 1; ext x
          rw [mul_assoc x, ← Quaternion.coeComplex_mul, mul_inv_cancel₀ hz,
            Quaternion.coeComplex_one, mul_one]
        have i2 : Integrable (fun x => ind s (x*(z⁻¹ : ℂ))) volume :=
          integrable_mul_right i1 (inv_ne_zero hz)
        have t1 := (hw i _ i2).const_mul (‖z‖^4)⁻¹
        have t2 := hw i _ i1
        simp only [← e2] at t1
        rw [e1, e1 (f i)]
        refine tendsto_nhds_unique t1 (t2.congr fun n => ?_)
        congr 1; ext x
        rw [ind_inv ((hc (ψ n)).inv i) x z hz]
    filter_upwards [h1] with g hg
    simp only [S, mem_ofPred_eq, hg]
  have Scov : ∀ᵐ g : ℍ[ℝ], ∃ i, g ∈ S i := by
    have h1 (r : ℕ) : volume ((⋃ i, S i)ᶜ ∩ ball 0 r) = 0 := by
      set Z := (⋃ i, S i)ᶜ ∩ ball (0:ℍ[ℝ]) r
      have Zm : MeasurableSet Z := (MeasurableSet.iUnion Sm).compl.inter isOpen_ball.measurableSet
      have Zf : volume Z ≠ ⊤ := ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
      have Zi : Integrable (ind Z) := (integrable_indicator_iff Zm).mpr (integrableOn_const Zf)
      have t := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => hw i _ Zi
      have e0 (i : Fin 4) : ∫ x, f i x*ind Z x = 0 := by
        have : (fun x => f i x*ind Z x) = fun _ => 0 := by
          ext x
          by_cases hx : x ∈ Z
          · have h2 : x ∉ S i := fun h3 => hx.1 (mem_iUnion.mpr ⟨i, h3⟩)
            rw [le_antisymm (not_lt.mp h2) (f0 i x), zero_mul]
          · rw [ind, indicator_of_notMem hx, mul_zero]
        rw [this, integral_zero]
      simp only [e0, Finset.sum_const_zero] at t
      have h2 : volume.real Z ≤ 0 := by
        refine ge_of_tendsto' t fun n => ?_
        rw [← integral_finsetSum _ fun i _ => bdd_mul_int (ind_meas ((hc _).meas i)) (ind_abs _) Zi,
          real_ind Zm]
        refine integral_mono_ae Zi (integrable_finsetSum _ fun i _ =>
          bdd_mul_int (ind_meas ((hc _).meas i)) (ind_abs _) Zi) ?_
        have h3 : ∀ᵐ x : ℍ[ℝ], x ∈ ⋃ i, A (ψ n) i := ae_iff.mpr (hc (ψ n)).cover
        filter_upwards [h3] with x hx
        obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        have h4 := Finset.single_le_sum (f := fun i => ind (A (ψ n) i) x*ind Z x)
          (fun j _ => mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _)) (Finset.mem_univ i)
        rwa [ind, indicator_of_mem hi, one_mul] at h4
      exact (measureReal_eq_zero_iff Zf).mp (le_antisymm h2 measureReal_nonneg)
    have h2 := measure_iUnion_null h1
    rw [← inter_iUnion, iUnion_ball_nat, inter_univ] at h2
    filter_upwards [ae_iff.mpr h2] with g hg
    exact mem_iUnion.mp hg
  have Sind (i : Fin 4) : ∀ᵐ θ ∂Q, ∀ᵐ g : ℍ[ℝ], ¬ (g ∈ S i ∧ g*(R θ*un m₀) ∈ S i) := by
    have h := limit_zero (A := fun n => A (ψ n) i) (fun n => (hc _).meas i) (fun n => (hc _).inv i)
      h0 (hml.comp hψ.tendsto_atTop) (fun n => (hc _).indep i) (fm i) (f0 i) (f1 i) (hw i)
    filter_upwards [h] with θ hθ
    filter_upwards [hθ] with g hg h3
    exact (mul_pos h3.1 h3.2).ne' hg
  let A' : Fin 4 → Set ℍ[ℝ] := fun i => Dens (S i) ∩ (⋃ j : {j // j < i}, Dens (S j))ᶜ
  refine ⟨A', fun i => (Dens_meas (Sm i)).inter
    (MeasurableSet.iUnion fun j : {j // j < i} => Dens_meas (Sm j)).compl, fun i => ?_, ?_,
    fun i x hx y hy => Dens_indep (Sm i) (Sinv i) h0 (Sind i) hx.1 hy.1, ?_⟩
  · intro g hg z hz
    exact ⟨Dens_inv (Sm i) (Sinv i) g hg.1 z hz,
      (Inv.iUnion fun j : {j // j < i} => Dens_inv (Sm j) (Sinv j)).compl g hg.2 z hz⟩
  · have key {i j : Fin 4} (hij : i < j) : Disjoint (A' i) (A' j) :=
      disjoint_left.mpr fun g h1 h2 => h2.2 (mem_iUnion.mpr ⟨⟨i, hij⟩, h1.1⟩)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key h
    · exact (key h).symm
  · have h1 : ∀ᵐ g : ℍ[ℝ], ∀ i, g ∈ S i → g ∈ Dens (S i) := ae_all_iff.mpr fun i => Dens_ae (Sm i)
    have h2 : ∀ᵐ g : ℍ[ℝ], g ∈ ⋃ i, A' i := ?_
    · exact ae_iff.mp h2
    filter_upwards [h1, Scov] with g hg ⟨i, hi⟩
    obtain ⟨j, hj, hmin⟩ := wellFounded_lt.has_min {i | g ∈ Dens (S i)} ⟨i, hg i hi⟩
    refine mem_iUnion.mpr ⟨j, hj, fun h2 => ?_⟩
    obtain ⟨⟨k, hk⟩, h3⟩ := mem_iUnion.mp h2
    exact hmin k h3 hk

/-- Four measurable sets do not suffice at any forbidden distance in an interval that ends at the
extreme one. -/
theorem interval : ∃ ε > 0, ∀ m : ℝ, √3 ≤ m → m < √3+ε → ∀ A : Fin 4 → Set ℍ[ℝ], ¬ Col m A := by
  by_contra hcon
  push Not at hcon
  choose! m h1 h2 A hA using fun n : ℕ => hcon (η n) (η0 n)
  have h3 : Tendsto m atTop (𝓝 √3) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h := fun n => √3+η n) ?_
      h1 fun n => (h2 n).le
    simpa using ηt.const_add √3
  have p : 0 < √3 := by positivity
  obtain ⟨A', hA'⟩ := col_limit hA p h3
  refine no_four hA' p (Real.sq_sqrt (by norm_num)).le ?_
  intro h; have := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num); rw [h] at this; norm_num at this

end SphereFive
