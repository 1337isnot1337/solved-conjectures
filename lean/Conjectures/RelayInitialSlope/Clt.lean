import Conjectures.RelayInitialSlope.PiLaw
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# The central limit theorem for finite experiments and the normal tail
-/

set_option linter.unusedSectionVars false

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical

namespace RelayInitialSlope

section clt
variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}

/-- The probability that the sum of `n` independent copies of `f` is at least `c √n`. -/
noncomputable def tailP (p : Ω → ℝ) (f : Ω → ℝ) (n : ℕ) (c : ℝ) : ℝ :=
  ∑ ω : Fin n → Ω, if c * √n ≤ ∑ t, f (ω t) then piLaw (fun _ => p) ω else 0

/-- The measure of a finite law. -/
noncomputable def toM [MeasurableSpace Ω] (p : Ω → ℝ) : Measure Ω :=
  ∑ ω, ENNReal.ofReal (p ω) • Measure.dirac ω

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

lemma toM_singleton (ω : Ω) : toM p {ω} = ENNReal.ofReal (p ω) := by
  unfold toM
  rw [Measure.finsetSum_apply, sum_eq_single ω]
  · simp
  · intro ω' _ h; simp [h]
  · simp

lemma toM_prob (hp : IsLaw p) : IsProbabilityMeasure (toM p) := ⟨by
  unfold toM
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => hp.nonneg ω, hp.sum_one, ENNReal.ofReal_one]⟩

lemma integral_toM (hp : IsLaw p) (f : Ω → ℝ) : ∫ ω, f ω ∂(toM p) = ∑ ω, p ω * f ω := by
  have := toM_prob hp
  rw [integral_fintype (Integrable.of_finite)]
  refine sum_congr rfl fun ω _ => ?_
  rw [Measure.real, toM_singleton, ENNReal.toReal_ofReal (hp.nonneg ω), smul_eq_mul]

lemma pi_toM (hp : IsLaw p) {n : ℕ} (A : Set (Fin n → Ω)) :
    Measure.pi (fun _ : Fin n => toM p) A =
      ENNReal.ofReal (∑ ω, if ω ∈ A then piLaw (fun _ => p) ω else 0) := by
  have := toM_prob hp
  have hl := piLaw_isLaw fun _ : Fin n => hp
  have h1 : A = ↑(univ.filter (· ∈ A)) := by ext; simp
  rw [ENNReal.ofReal_sum_of_nonneg fun ω _ => by split_ifs; exacts [hl.nonneg ω, le_rfl]]
  conv_lhs => rw [h1, ← sum_measure_singleton]
  rw [sum_filter]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs
  · rw [Measure.pi_singleton]
    simp only [toM_singleton]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => hp.nonneg _]; rfl
  · simp

lemma infinitePi_tail (hp : IsLaw p) [IsProbabilityMeasure (toM p)] (f : Ω → ℝ) {n : ℕ} (hn : 0 < n)
    (c : ℝ) :
    Measure.infinitePi (fun _ : ℕ => toM p)
      {ω | c ≤ (√n)⁻¹ * ∑ k ∈ range n, f (ω k)} = ENNReal.ofReal (tailP p f n c) := by
  have h1 : (Measure.infinitePi fun _ : ℕ => toM p).map (fun ω (i : Fin n) => ω i) =
      Measure.pi fun _ : Fin n => toM p := by
    have h := (iIndepFun_infinitePi (P := fun _ : ℕ => toM p) (X := fun _ ω => ω)
      fun _ => measurable_id).precomp (g := fun i : Fin n => (i : ℕ)) Fin.val_injective
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (measurable_pi_apply _).aemeasurable] at h
    refine h.trans ?_
    congr 1
    funext i
    exact Measure.infinitePi_map_eval _ _
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h2 : {ω : ℕ → Ω | c ≤ (√n)⁻¹ * ∑ k ∈ range n, f (ω k)} =
      (fun ω (i : Fin n) => ω i) ⁻¹' {ω | c * √n ≤ ∑ t, f (ω t)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [Fin.sum_univ_eq_sum_range (fun k => f (ω k)) n, inv_mul_eq_div, le_div_iff₀ hs]
  rw [h2, ← Measure.map_apply (by fun_prop) (Set.toFinite _).measurableSet, h1, pi_toM hp]
  rfl

end clt

/-- **The central limit theorem for tails.** -/
theorem clt_tail {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsLaw p) {f : Ω → ℝ}
    (h0 : ∑ ω, p ω * f ω = 0) {v : ℝ} (hv : ∑ ω, p ω * f ω ^ 2 = v) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∀ᶠ n in atTop, tailP p f n c ≤ (gaussianReal 0 v.toNNReal).real (Set.Ici c) + ε) ∧
    ∀ᶠ n in atTop, (gaussianReal 0 v.toNNReal).real (Set.Ioi c) - ε ≤ tailP p f n c := by
  let _ : MeasurableSpace Ω := ⊤
  have : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  have := toM_prob hp
  let F : ℕ → (ℕ → Ω) → ℝ := fun k ω => f (ω k)
  let μ := Measure.infinitePi fun _ : ℕ => toM p
  have hm : ∀ k, MeasurePreserving (Function.eval k) μ (toM p) :=
    fun k => measurePreserving_eval_infinitePi _ k
  have mf : Measurable f := fun _ _ => trivial
  have mF : ∀ k, Measurable (F k) := fun k => mf.comp (measurable_pi_apply k)
  have hmap : ∀ k, μ.map (F k) = (toM p).map f := fun k => by
    rw [← (hm k).map_eq, Measure.map_map mf (measurable_pi_apply k)]; rfl
  have hi : ∀ g : Ω → ℝ, ∫ ω, g (ω 0) ∂μ = ∑ ω, p ω * g ω := fun g => by
    have mg : Measurable g := fun _ _ => trivial
    have h := integral_map (μ := μ) (f := g) (measurable_pi_apply 0).aemeasurable
      mg.aestronglyMeasurable
    rw [← integral_toM hp, ← (hm 0).map_eq]
    exact h.symm
  have i1 : μ[F 0] = 0 := (hi f).trans h0
  have i2 : Var[F 0; μ] = v := by
    rw [variance_of_integral_eq_zero (mF 0).aemeasurable i1, ← hv]
    exact hi fun ω => f ω ^ 2
  have L2 : MemLp (F 0) 2 μ := by
    have h1 : MemLp f 2 (toM p) := MemLp.of_discrete
    exact h1.comp_measurePreserving (hm 0)
  have hind : iIndepFun F μ := iIndepFun_infinitePi (P := fun _ : ℕ => toM p) (X := fun _ => f)
    fun _ => mf
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 Var[F 0; μ].toNNReal)
    (gaussianReal 0 Var[F 0; μ].toNNReal) := ⟨aemeasurable_id, Measure.map_id⟩
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub hY L2 hind fun i =>
    ⟨(mF i).aemeasurable, (mF 0).aemeasurable, by rw [hmap, hmap]⟩
  have ht := h.tendsto
  have hclosed := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht (isClosed_Ici (a := c))
  have hopen := ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht (isOpen_Ioi (a := c))
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hclosed hopen
  rw [i1, i2] at hclosed hopen
  have hm2 : ∀ n : ℕ, Measurable fun ω : ℕ → Ω => (√n)⁻¹ * (∑ k ∈ range n, F k ω - n * 0) :=
    fun n => ((Finset.measurable_fun_sum _ fun k _ => mF k).sub measurable_const).const_mul _
  have htail : ∀ n : ℕ, 0 < n → μ.map (fun ω => (√n)⁻¹ * (∑ k ∈ range n, F k ω - n * 0)) (Set.Ici c) =
      ENNReal.ofReal (tailP p f n c) := fun n hn => by
    rw [Measure.map_apply (hm2 n) measurableSet_Ici, ← infinitePi_tail hp f hn c]
    congr 1; ext ω; simp [F]
  have t0 : ∀ n, 0 ≤ tailP p f n c := fun n => sum_nonneg fun ω _ => by
    split_ifs; exacts [(piLaw_isLaw fun _ => hp).nonneg ω, le_rfl]
  constructor
  · have hlt : limsup (fun n : ℕ => μ.map (fun ω => (√n)⁻¹ * (∑ k ∈ range n, F k ω - n * 0))
        (Set.Ici c)) atTop < gaussianReal 0 v.toNNReal (Set.Ici c) + ENNReal.ofReal ε :=
      hclosed.trans_lt (ENNReal.lt_add_right (measure_ne_top _ _) (by simpa using hε))
    filter_upwards [eventually_lt_of_limsup_lt hlt, eventually_gt_atTop 0] with n h1 h2
    rw [htail n h2] at h1
    have h3 := ENNReal.toReal_mono (by finiteness) h1.le
    rwa [ENNReal.toReal_ofReal (t0 n), ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_ofReal hε.le] at h3
  · by_cases hz : gaussianReal 0 v.toNNReal (Set.Ioi c) = 0
    · refine Eventually.of_forall fun n => ?_
      rw [Measure.real, hz, ENNReal.toReal_zero]
      linarith [t0 n]
    have hlt : gaussianReal 0 v.toNNReal (Set.Ioi c) - ENNReal.ofReal ε <
        liminf (fun n : ℕ => μ.map (fun ω => (√n)⁻¹ * (∑ k ∈ range n, F k ω - n * 0))
          (Set.Ioi c)) atTop :=
      (ENNReal.sub_lt_self (measure_ne_top _ _) hz (by simpa using hε)).trans_le hopen
    filter_upwards [eventually_lt_of_lt_liminf hlt, eventually_gt_atTop 0] with n h1 h2
    have h3 := h1.le.trans (measure_mono Set.Ioi_subset_Ici_self)
    rw [htail n h2, tsub_le_iff_right] at h3
    have h4 := ENNReal.toReal_mono (by finiteness) h3
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal (t0 n),
      ENNReal.toReal_ofReal hε.le] at h4
    unfold Measure.real
    linarith

/-! ### The normal tail -/

/-- The upper tail of the standard normal law. -/
noncomputable def Q (a : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Ici a)

lemma Q_eq (a : ℝ) : Q a = ∫ x in Set.Ioi a, gaussianPDFReal 0 1 x := by
  unfold Q Measure.real
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal
    (integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x), integral_Ici_eq_integral_Ioi]

lemma pdf_shift (x u : ℝ) : gaussianPDFReal 0 1 (x + u) =
    gaussianPDFReal 0 1 x * Real.exp (-(x * u) - u ^ 2 / 2) := by
  unfold gaussianPDFReal
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  push_cast; ring

lemma Q_shift (a u : ℝ) : Q (a + u) = ∫ x in Set.Ioi a, gaussianPDFReal 0 1 (x + u) := by
  rw [Q_eq]
  have h := (measurePreserving_add_right (volume : Measure ℝ) u).setIntegral_preimage_emb
    (measurableEmbedding_addRight u) (gaussianPDFReal 0 1) (Set.Ioi (a + u))
  rw [Set.preimage_add_const_Ioi, add_sub_cancel_right] at h
  exact h.symm

lemma Q_pos (a : ℝ) : 0 < Q a := by
  rw [Q_eq]
  refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => gaussianPDFReal_nonneg 0 1 x)
    (integrable_gaussianPDFReal 0 1).integrableOn).2 ?_
  have : Function.support (fun x => gaussianPDFReal 0 1 x) = Set.univ := by
    ext x; simp [(gaussianPDFReal_pos 0 1 x one_ne_zero).ne']
  rw [this, Set.univ_inter, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

lemma Q_add_le {a u : ℝ} (hu : 0 ≤ u) : Q (a + u) ≤ Real.exp (-(a * u)) * Q a := by
  rw [Q_shift, Q_eq, ← integral_const_mul]
  refine setIntegral_mono_on ((integrable_gaussianPDFReal 0 1).comp_add_right u).integrableOn
    ((integrable_gaussianPDFReal 0 1).const_mul _).integrableOn measurableSet_Ioi fun x hx => ?_
  rw [pdf_shift, mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (gaussianPDFReal_nonneg 0 1 x)
  have : a * u ≤ x * u := mul_le_mul_of_nonneg_right (le_of_lt hx) hu
  nlinarith [sq_nonneg u]

/-- The tail does not drop much over an interval of length `1 / a`. -/
lemma Q_lower {a : ℝ} (ha : 1 ≤ a) : Real.exp (-3) / 2 * Q a ≤ Q (a + 1 / a) := by
  have a0 : 0 < a := by linarith
  set u := 1 / a with hu
  have u0 : 0 < u := by positivity
  have u1 : u ≤ 1 := by rw [hu, div_le_one a0]; exact ha
  have au : a * u = 1 := by rw [hu]; field_simp
  have hint := integrable_gaussianPDFReal 0 1
  have h1 := Q_add_le (a := a) u0.le
  rw [au] at h1
  -- mass of the interval
  have h2 : Q a = (∫ x in Set.Ioc a (a + u), gaussianPDFReal 0 1 x) + Q (a + u) := by
    rw [Q_eq, Q_eq, ← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Set.Ioc_union_Ioi_eq_Ioi (by linarith)]
  have h3 : Real.exp (-3) * ∫ x in Set.Ioc a (a + u), gaussianPDFReal 0 1 x ≤ Q (a + u) := by
    rw [← integral_const_mul, Q_shift]
    refine le_trans ?_ (setIntegral_mono_set (hint.comp_add_right u).integrableOn
      (ae_of_all _ fun x => gaussianPDFReal_nonneg 0 1 _) (ae_of_all _
        fun x (hx : x ∈ Set.Ioc a (a + u)) => hx.1))
    refine setIntegral_mono_on (hint.const_mul _).integrableOn (hint.comp_add_right u).integrableOn
      measurableSet_Ioc fun x hx => ?_
    rw [pdf_shift, mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (gaussianPDFReal_nonneg 0 1 x)
    have : x * u ≤ (a + u) * u := mul_le_mul_of_nonneg_right hx.2 u0.le
    nlinarith
  have h4 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by have := Real.add_one_le_exp (1 : ℝ); linarith)
  have q0 := Q_pos a
  have h5 : Real.exp (-3) * (Q a / 2) ≤ Real.exp (-3) * (Q a - Q (a + u)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le
  have h6 : Q a - Q (a + u) = ∫ x in Set.Ioc a (a + u), gaussianPDFReal 0 1 x := by linarith
  rw [h6] at h5
  linarith

lemma gaussian_scale (v : ℝ) : gaussianReal 0 v.toNNReal = (gaussianReal 0 1).map (√v * ·) := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    push_cast
    rcases le_total 0 v with h | h
    · simp [Real.sq_sqrt h, h]
    · simp [Real.sqrt_eq_zero_of_nonpos h, h]

/-- A normal law of variance `v` puts at most the standard tail beyond a positive threshold. -/
lemma gaussian_le_Q {v c y : ℝ} (hc : 0 < c) (h : √v * y ≤ c) :
    (gaussianReal 0 v.toNNReal).real (Set.Ici c) ≤ Q y := by
  rw [gaussian_scale, map_measureReal_apply (by fun_prop) measurableSet_Ici]
  refine measureReal_mono fun x hx => ?_
  simp only [Set.mem_preimage, Set.mem_Ici] at hx ⊢
  by_contra hxy
  push Not at hxy
  rcases (Real.sqrt_nonneg v).eq_or_lt with h1 | h1
  · rw [← h1, zero_mul] at hx; linarith
  · have := mul_lt_mul_of_pos_left hxy h1; linarith

lemma Q_le_gaussian {v y : ℝ} (hv : 0 < v) :
    Q y ≤ (gaussianReal 0 v.toNNReal).real (Set.Ioi (√v * y)) := by
  rw [gaussian_scale, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h1 : Q y = (gaussianReal 0 1).real (Set.Ioi y) := measureReal_congr Ioi_ae_eq_Ici.symm
  rw [h1]
  refine measureReal_mono fun x hx => ?_
  simp only [Set.mem_preimage, Set.mem_Ioi] at hx ⊢
  exact mul_lt_mul_of_pos_left hx (Real.sqrt_pos.2 hv)

end RelayInitialSlope
