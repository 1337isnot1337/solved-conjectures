import Conjectures.MauldinMatrixSubrings.Retention
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# One polynomial at a given resolution

The mass of a short interval is bounded by the average size of a characteristic function. Applied
to `∑_a ∏_b x_ab` with independent samples `x_ab`, and after sorting the samples into finitely many
classes, a pigeonhole argument gives one coordinate in which the characteristic function is small.
-/

namespace MauldinMatrixSubrings

open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

/-- Masses of short intervals from the characteristic function. -/
theorem measure_interval_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) {T c₀ θ : ℝ} (hT : 0 < T) (hc₀ : 0 ≤ c₀) (hθ : 0 ≤ θ)
    (h1 : ∀ c, ‖∫ ω, Complex.exp (((c * X ω : ℝ) : ℂ) * Complex.I) ∂μ‖ ≤ 1)
    (h2 : ∀ c, c₀ ≤ |c| → |c| ≤ T → ‖∫ ω, Complex.exp (((c * X ω : ℝ) : ℂ) * Complex.I) ∂μ‖ ≤ θ)
    (z : ℝ) : μ.real {ω | |X ω - z| ≤ T⁻¹} ≤ 8 * c₀ / T + 4 * θ := by
  set I : Measure ℝ := volume.restrict (Icc 0 T) with hI
  have hIm : I.real univ = T := by simp [hI, Measure.real, hT.le]
  set e : ℝ → ℂ := fun u => Complex.exp ((u : ℂ) * Complex.I) with he
  have hec : Continuous e := by fun_prop
  have he1 : ∀ u, ‖e u‖ = 1 := fun u => Complex.norm_exp_ofReal_mul_I u
  set φ : ℝ → ℂ := fun c => ∫ ω, e (c * X ω) ∂μ with hφ
  have hφc : Continuous φ := by
    refine continuous_of_dominated (bound := fun _ => 1) (fun c => ?_) (fun c =>
      Eventually.of_forall fun ω => (he1 _).le) (integrable_const _)
      (Eventually.of_forall fun ω => by fun_prop)
    exact (hec.measurable.comp (hX.const_mul c)).aestronglyMeasurable
  -- the average of the exponentials
  set A : ℝ → ℂ := fun x => ∫ c, e (c * (x - z)) ∂I with hA
  have hAlow : ∀ x, |x - z| ≤ T⁻¹ → T ^ 2 / 4 ≤ ‖A x‖ ^ 2 := by
    intro x hx
    have hint : Integrable (fun c => e (c * (x - z))) I :=
      Integrable.of_bound (by fun_prop : Continuous fun c => e (c * (x - z))).aestronglyMeasurable 1
        (Eventually.of_forall fun c => (he1 _).le)
    have hre : T / 2 ≤ (A x).re := by
      have e1 : (A x).re = ∫ c, (e (c * (x - z))).re ∂I := (integral_re hint).symm
      rw [e1]
      calc T / 2 = ∫ _c, (1 / 2 : ℝ) ∂I := by rw [integral_const, hIm, smul_eq_mul]; ring
        _ ≤ _ := by
            refine integral_mono_ae (integrable_const _) hint.re ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with c hc
            have h3 : |c * (x - z)| ≤ 1 := by
              rw [abs_mul, abs_of_nonneg hc.1]
              calc c * |x - z| ≤ T * T⁻¹ := by gcongr; exact hc.2
                _ = 1 := mul_inv_cancel₀ hT.ne'
            have h4 := Real.one_sub_sq_div_two_le_cos (x := c * (x - z))
            have h5 : (c * (x - z)) ^ 2 ≤ 1 := by
              rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h3
            change _ ≤ (Complex.exp (((c * (x - z) : ℝ) : ℂ) * Complex.I)).re
            rw [Complex.exp_ofReal_mul_I_re]; linarith
    have h3 : T / 2 ≤ ‖A x‖ := hre.trans (Complex.re_le_norm _)
    calc T ^ 2 / 4 = (T / 2) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hAsq : ∀ x, ((‖A x‖ ^ 2 : ℝ) : ℂ) = ∫ p, e ((p.1 - p.2) * (x - z)) ∂I.prod I := by
    intro x
    have e2 : ∀ p : ℝ × ℝ, e ((p.1 - p.2) * (x - z)) =
        e (p.1 * (x - z)) * conj (e (p.2 * (x - z))) := fun p => by
      simp only [he]
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    simp_rw [e2]
    rw [integral_prod_mul (fun c => e (c * (x - z))) (fun c => conj (e (c * (x - z)))),
      integral_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hprodm : (I.prod I).real univ = T ^ 2 := by
    rw [← univ_prod_univ, measureReal_prod_prod, hIm]; ring
  -- exchange the integrals
  have hswap : ((∫ ω, ‖A (X ω)‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ∫ p, e (-((p.1 - p.2) * z)) * φ (p.1 - p.2) ∂I.prod I := by
    rw [← integral_complex_ofReal]
    simp_rw [hAsq]
    rw [integral_integral_swap]
    · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [hφ]
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [he]
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    · refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun x => (he1 _).le)
      refine (hec.measurable.comp ?_).aestronglyMeasurable
      exact ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)).mul
        ((hX.comp measurable_fst).sub_const z)
  have hbound : ∫ ω, ‖A (X ω)‖ ^ 2 ∂μ ≤ T * (2 * c₀) + θ * T ^ 2 := by
    set D : Set (ℝ × ℝ) := {p | |p.1 - p.2| < c₀} with hD
    have hDm : MeasurableSet D := measurableSet_lt (by fun_prop) measurable_const
    have hDb : (I.prod I).real D ≤ T * (2 * c₀) := by
      have h3 : (I.prod I) D ≤ ENNReal.ofReal (T * (2 * c₀)) := by
        rw [Measure.prod_apply hDm]
        calc _ ≤ ∫⁻ _c, ENNReal.ofReal (2 * c₀) ∂I := by
              refine lintegral_mono fun c => ?_
              refine (Measure.restrict_apply_le _ _).trans ?_
              rw [← Real.volume_closedBall c c₀]
              refine measure_mono fun c' hc' => ?_
              rw [mem_closedBall, dist_comm, Real.dist_eq]
              exact (show |c - c'| < c₀ from hc').le
          _ = _ := by
              rw [lintegral_const, hI, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
                ← ENNReal.ofReal_mul (by positivity), mul_comm]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3
    have hg : Integrable (fun p : ℝ × ℝ => D.indicator (fun _ => (1 : ℝ)) p + θ) (I.prod I) :=
      ((integrable_const (1 : ℝ)).indicator hDm).add (integrable_const θ)
    calc ∫ ω, ‖A (X ω)‖ ^ 2 ∂μ ≤ ‖((∫ ω, ‖A (X ω)‖ ^ 2 ∂μ : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real]; exact Real.le_norm_self _
      _ ≤ ∫ p, (D.indicator (fun _ => (1 : ℝ)) p + θ) ∂I.prod I := by
          rw [hswap]
          refine norm_integral_le_of_norm_le hg ?_
          have hae : ∀ᵐ p ∂I.prod I, p ∈ Icc 0 T ×ˢ Icc 0 T := by
            rw [hI, Measure.prod_restrict]
            exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
          filter_upwards [hae] with p hp
          rw [norm_mul, he1, one_mul]
          by_cases hpD : p ∈ D
          · rw [indicator_of_mem hpD]
            linarith [h1 (p.1 - p.2)]
          · rw [indicator_of_notMem hpD, zero_add]
            refine h2 _ (not_lt.1 hpD) (abs_le.2 ⟨?_, ?_⟩) <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
      _ = (I.prod I).real D + θ * T ^ 2 := by
          rw [integral_add ((integrable_const (1 : ℝ)).indicator hDm) (integrable_const θ),
            integral_indicator_const _ hDm, integral_const, hprodm]
          simp; ring
      _ ≤ _ := by gcongr
  have hS : MeasurableSet {ω | |X ω - z| ≤ T⁻¹} := measurableSet_le (by fun_prop) measurable_const
  have hAc : Continuous A := by
    refine continuous_of_dominated (bound := fun _ => 1) (fun x => ?_) (fun x =>
      Eventually.of_forall fun c => (he1 _).le) (integrable_const _)
      (Eventually.of_forall fun c => by fun_prop)
    exact (by fun_prop : Continuous fun c => e (c * (x - z))).aestronglyMeasurable
  have hAb : ∀ x, ‖A x‖ ≤ T := fun x => by
    have := norm_integral_le_of_norm_le_const (μ := I) (f := fun c => e (c * (x - z))) (C := 1)
      (Eventually.of_forall fun c => (he1 _).le)
    rwa [hIm, one_mul] at this
  have hlow : T ^ 2 / 4 * μ.real {ω | |X ω - z| ≤ T⁻¹} ≤ ∫ ω, ‖A (X ω)‖ ^ 2 ∂μ := by
    have hint : Integrable (fun ω => ‖A (X ω)‖ ^ 2) μ := by
      refine Integrable.of_bound ((hAc.measurable.comp hX).norm.pow_const 2).aestronglyMeasurable
        (T ^ 2) (Eventually.of_forall fun ω => ?_)
      rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (hAb _) 2
    calc _ = ∫ ω, {ω | |X ω - z| ≤ T⁻¹}.indicator (fun _ => T ^ 2 / 4) ω ∂μ := by
          rw [integral_indicator_const _ hS, smul_eq_mul, mul_comm]
      _ ≤ _ := by
          refine integral_mono ((integrable_const _).indicator hS) hint fun ω => ?_
          by_cases hω : ω ∈ {ω | |X ω - z| ≤ T⁻¹}
          · rw [indicator_of_mem hω]; exact hAlow _ hω
          · rw [indicator_of_notMem hω]; positivity
  have h3 : T ^ 2 / 4 * μ.real {ω | |X ω - z| ≤ T⁻¹} ≤ T ^ 2 / 4 * (8 * c₀ / T + 4 * θ) := by
    refine (hlow.trans hbound).trans (le_of_eq ?_)
    field_simp; ring
  exact le_of_mul_le_mul_left h3 (by positivity)

variable {m : ℕ} {F : Type*} [Fintype F] [DecidableEq F]

omit [Fintype F] in
/-- One row: if a label occurs at least `K` times, the characteristic function of the product of the
corresponding coordinate is small. -/
theorem row_bound {N K : ℕ} {L U θ c : ℝ} (hL : 1 ≤ L) (hθ : 0 ≤ θ) (hU : L ^ N ≤ U)
    (g : F → FiniteMeasure (Fin m → ℝ)) (i : Fin m) (w : Fin N → F)
    (hmass : ∀ f, (g f).mass ≤ 1) (hsupp : ∀ f, (marg (g f) i : Measure ℝ) (Icc 1 L)ᶜ = 0) {f : F}
    (hf : K ≤ (Finset.univ.filter fun b => w b = f).card)
    (hdec : ∃ k ≤ K, ∀ u ∈ Icc 1 U, ‖charP (List.replicate k (marg (g f) i)) (c * u)‖ ≤ θ) :
    ‖∫ x : Fin N → Fin m → ℝ, Complex.exp (((c * ∏ b, x b i : ℝ) : ℂ) * Complex.I)
      ∂Measure.pi fun b => (g (w b) : Measure (Fin m → ℝ))‖ ≤ θ := by
  obtain ⟨k, hkK, hk⟩ := hdec
  set G : F → FiniteMeasure ℝ := fun f => marg (g f) i with hG
  have e1 : ∫ x : Fin N → Fin m → ℝ, Complex.exp (((c * ∏ b, x b i : ℝ) : ℂ) * Complex.I)
      ∂Measure.pi (fun b => (g (w b) : Measure (Fin m → ℝ))) =
      charP (List.ofFn fun b => G (w b)) c := by
    rw [charP_ofFn]
    have hpi := Measure.pi_map_pi (μ := fun b => (g (w b) : Measure (Fin m → ℝ)))
      (f := fun _ (x : Fin m → ℝ) => x i)
      (hμ := fun b => (inferInstance : SigmaFinite ((G (w b) : Measure ℝ))))
      (fun b => (measurable_pi_apply i).aemeasurable)
    have hcont : Continuous fun y : Fin N → ℝ =>
        Complex.exp (((c * ∏ b, y b : ℝ) : ℂ) * Complex.I) := by fun_prop
    change _ = ∫ y : Fin N → ℝ, _ ∂Measure.pi fun b =>
      (g (w b) : Measure (Fin m → ℝ)).map fun x => x i
    rw [← hpi, integral_map (Measurable.aemeasurable (by fun_prop)) hcont.aestronglyMeasurable]
  rw [e1]
  have hcount : (List.ofFn w).count f = (Finset.univ.filter fun b => w b = f).card := by
    rw [← Multiset.coe_count, ← Fin.univ_val_map, Multiset.count_map, Finset.card, Finset.filter_val]
    simp only [eq_comm]
  have hsub : (List.replicate k f).Sublist (List.ofFn w) :=
    List.replicate_sublist_iff.2 (by rw [hcount]; omega)
  obtain ⟨rest, hrest⟩ := hsub.exists_perm_append
  have hperm : (List.ofFn fun b => G (w b)).Perm (rest.map G ++ List.replicate k (G f)) := by
    have h1 : (List.ofFn fun b => G (w b)) = (List.ofFn w).map G := by
      rw [List.map_ofFn]; rfl
    rw [h1]
    refine (hrest.map G).trans ?_
    rw [List.map_append, List.map_replicate]
    exact List.perm_append_comm
  have hlen : rest.length ≤ N := by
    have := hrest.length_eq
    rw [List.length_ofFn, List.length_append] at this; omega
  rw [charP_perm hperm]
  refine norm_charP_append_le hL (rest.map G) (fun ν hν => ?_) (fun ν hν => ?_) hθ fun u hu => ?_
  · obtain ⟨f', -, rfl⟩ := List.mem_map.1 hν
    exact (mass_marg _ _).trans_le (hmass f')
  · obtain ⟨f', -, rfl⟩ := List.mem_map.1 hν
    exact hsupp f'
  · refine hk u ⟨hu.1, hu.2.trans ?_⟩
    rw [List.length_map]
    exact (pow_le_pow_right₀ hL hlen).trans hU

/-- Several rows: the most frequent labels of the rows share a value `f` at least `J` times. -/
theorem rows_bound {R N K J : ℕ} {L U θ : ℝ} (hL : 1 ≤ L) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hU : L ^ N ≤ U) (hN : Fintype.card F * K ≤ N) (hR : Fintype.card F * J ≤ R) [Nonempty F]
    (g : F → FiniteMeasure (Fin m → ℝ)) (i : F → Fin m) (w : Fin R → Fin N → F)
    (hmass : ∀ f, (g f).mass ≤ 1) (hsupp : ∀ f i, (marg (g f) i : Measure ℝ) (Icc 1 L)ᶜ = 0)
    {S : Set ℝ} (hdec : ∀ f, ∀ c ∈ S, ∃ k ≤ K, ∀ u ∈ Icc 1 U,
      ‖charP (List.replicate k (marg (g f) (i f))) (c * u)‖ ≤ θ) :
    ∃ j : Fin m, ∀ c ∈ S, ‖∫ x : Fin R → Fin N → Fin m → ℝ,
      Complex.exp (((c * ∑ a, ∏ b, x a b j : ℝ) : ℂ) * Complex.I)
        ∂Measure.pi fun a => Measure.pi fun b => (g (w a b) : Measure (Fin m → ℝ))‖ ≤ θ ^ J := by
  have hrow : ∀ a, ∃ f, K ≤ (Finset.univ.filter fun b => w a b = f).card := fun a => by
    obtain ⟨f, -, hf⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset F)) (f := w a) (n := K)
      (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty (by simpa using hN)
    exact ⟨f, hf⟩
  choose lab hlab using hrow
  obtain ⟨f, -, hf⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := (Finset.univ : Finset (Fin R))) (t := (Finset.univ : Finset F)) (f := lab) (n := J)
    (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty (by simpa using hR)
  refine ⟨i f, fun c hc => ?_⟩
  set ρ : Fin R → ℂ := fun a => ∫ x : Fin N → Fin m → ℝ,
    Complex.exp (((c * ∏ b, x b (i f) : ℝ) : ℂ) * Complex.I)
      ∂Measure.pi fun b => (g (w a b) : Measure (Fin m → ℝ)) with hρ
  have e1 : ∫ x : Fin R → Fin N → Fin m → ℝ,
      Complex.exp (((c * ∑ a, ∏ b, x a b (i f) : ℝ) : ℂ) * Complex.I)
        ∂Measure.pi (fun a => Measure.pi fun b => (g (w a b) : Measure (Fin m → ℝ))) = ∏ a, ρ a := by
    rw [← integral_fintype_prod_eq_prod]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← Complex.exp_sum]; congr 1
    push_cast; rw [Finset.mul_sum, Finset.sum_mul]
  rw [e1, norm_prod]
  have hone : ∀ a, ‖ρ a‖ ≤ 1 := by
    intro a
    refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun x =>
      (Complex.norm_exp_ofReal_mul_I _).le)).trans ?_
    rw [one_mul, Measure.real, Measure.pi_univ, ENNReal.toReal_prod]
    refine Finset.prod_le_one₀ (fun b _ => ENNReal.toReal_nonneg) fun b _ => ?_
    rw [← FiniteMeasure.ennreal_mass]
    exact_mod_cast hmass _
  have hgood : ∀ a ∈ Finset.univ.filter (fun a => lab a = f), ‖ρ a‖ ≤ θ := by
    intro a ha
    have hla : lab a = f := (Finset.mem_filter.1 ha).2
    exact row_bound hL hθ hU g (i f) (w a) hmass (fun f' => hsupp f' _) (hla ▸ hlab a) (hdec f c hc)
  calc ∏ a, ‖ρ a‖ ≤ ∏ a ∈ Finset.univ.filter (fun a => lab a = f), ‖ρ a‖ :=
        Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.filter_subset _ _) (fun a _ => norm_nonneg _)
          fun a _ _ => hone a
    _ ≤ ∏ _a ∈ Finset.univ.filter (fun a => lab a = f), θ :=
        Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) hgood
    _ = θ ^ (Finset.univ.filter fun a => lab a = f).card := Finset.prod_const _
    _ ≤ θ ^ J := pow_le_pow_of_le_one hθ hθ1 hf

/-- The polynomial `∑_a ∏_b x_ab`. -/
def poly {R N : ℕ} (x : Fin R → Fin N → Fin m → ℝ) : Fin m → ℝ := ∑ a, ∏ b, x a b

omit [Fintype F] [DecidableEq F] in
theorem poly_apply {R N : ℕ} (x : Fin R → Fin N → Fin m → ℝ) (i : Fin m) :
    poly x i = ∑ a, ∏ b, x a b i := by simp [poly]

theorem continuous_poly {R N : ℕ} :
    Continuous (poly : (Fin R → Fin N → Fin m → ℝ) → Fin m → ℝ) := by
  unfold poly; fun_prop

/-- The mass of a ball of radius `1/T` under the law of the polynomial. -/
theorem poly_ball {R N K J : ℕ} {L U θ T c₀ : ℝ} (hL : 1 ≤ L) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hU : L ^ N ≤ U) (hT : 0 < T) (hc₀ : 0 ≤ c₀) (hN : Fintype.card F * K ≤ N)
    (hR : Fintype.card F * J ≤ R) [Nonempty F]
    {μ : FiniteMeasure (Fin m → ℝ)} (hμ : μ.mass ≤ 1)
    (hsupp : ∀ i, (marg μ i : Measure ℝ) (Icc 1 L)ᶜ = 0) {A : F → Set (Fin m → ℝ)}
    (hcov : ∀ᵐ x ∂(μ : Measure (Fin m → ℝ)), ∃ f, x ∈ A f) (i : F → Fin m)
    (hdec : ∀ f, ∀ c, c₀ ≤ |c| → |c| ≤ T → ∃ k ≤ K, ∀ u ∈ Icc 1 U,
      ‖charP (List.replicate k (marg (μ.restrict (A f)) (i f))) (c * u)‖ ≤ θ) (z : Fin m → ℝ) :
    (Measure.pi fun _ : Fin R => Measure.pi fun _ : Fin N => (μ : Measure (Fin m → ℝ)))
      {x | poly x ∈ closedBall z T⁻¹} ≤
      Fintype.card (Fin R → Fin N → F) * ENNReal.ofReal (8 * c₀ / T + 4 * θ ^ J) := by
  set Pr := Measure.pi fun _ : Fin R => Measure.pi fun _ : Fin N => (μ : Measure (Fin m → ℝ))
    with hPr
  set E := {x : Fin R → Fin N → Fin m → ℝ | poly x ∈ closedBall z T⁻¹} with hE
  have hEm : MeasurableSet E := continuous_poly.measurable measurableSet_closedBall
  set box : (Fin R → Fin N → F) → Set (Fin R → Fin N → Fin m → ℝ) := fun w =>
    univ.pi fun a => univ.pi fun b => A (w a b) with hbox
  have hae : ∀ᵐ x ∂Pr, x ∈ ⋃ w, box w := by
    have h1 : ∀ᵐ x ∂Pr, ∀ a b, ∃ f, x a b ∈ A f := by
      refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
      have h2 : ∀ᵐ y ∂(Measure.pi fun _ : Fin N => (μ : Measure (Fin m → ℝ))), ∃ f, y b ∈ A f :=
        (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => (μ : Measure (Fin m → ℝ)))
          (i := b)).eventually hcov
      exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin R => Measure.pi fun _ : Fin N =>
        (μ : Measure (Fin m → ℝ))) (i := a)).eventually h2
    filter_upwards [h1] with x hx
    choose w hw using hx
    exact mem_iUnion.2 ⟨w, fun a _ b _ => hw a b⟩
  have hEle : Pr E ≤ ∑ w, Pr.restrict (box w) E := by
    calc Pr E ≤ Pr (⋃ w, E ∩ box w) := by
          refine measure_mono_ae ?_
          filter_upwards [hae] with x hx hxE
          obtain ⟨w, hw⟩ := mem_iUnion.1 hx
          exact mem_iUnion.2 ⟨w, hxE, hw⟩
      _ ≤ ∑ w, Pr (E ∩ box w) := measure_iUnion_fintype_le _ _
      _ = _ := Finset.sum_congr rfl fun w _ => (Measure.restrict_apply hEm).symm
  have hone : ∀ w, Pr.restrict (box w) E ≤ ENNReal.ofReal (8 * c₀ / T + 4 * θ ^ J) := by
    intro w
    set g : F → FiniteMeasure (Fin m → ℝ) := fun f => μ.restrict (A f) with hg
    have hres : Pr.restrict (box w) =
        Measure.pi fun a => Measure.pi fun b => (g (w a b) : Measure (Fin m → ℝ)) := by
      rw [hPr, hbox, Measure.restrict_pi_pi]
      congr 1; funext a
      rw [Measure.restrict_pi_pi]; rfl
    have hgle : ∀ f, (g f : Measure (Fin m → ℝ)) ≤ μ := fun f => Measure.restrict_le_self
    have hgm : ∀ f, (g f).mass ≤ 1 := fun f => by
      refine le_trans ?_ hμ
      rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass]
      exact hgle f univ
    have hgs : ∀ f i, (marg (g f) i : Measure ℝ) (Icc 1 L)ᶜ = 0 := fun f i => by
      refine le_antisymm ?_ zero_le
      rw [marg_apply _ _ measurableSet_Icc.compl, ← hsupp i, marg_apply _ _ measurableSet_Icc.compl]
      exact hgle f _
    obtain ⟨j, hj⟩ := rows_bound (S := {c | c₀ ≤ |c| ∧ |c| ≤ T}) hL hθ hθ1 hU hN hR g i w hgm hgs
      (fun f c hc => hdec f c hc.1 hc.2)
    rw [hres]
    set Q := Measure.pi fun a => Measure.pi fun b => (g (w a b) : Measure (Fin m → ℝ)) with hQ
    have hQu : Q.real univ ≤ 1 := by
      rw [Measure.real, Measure.pi_univ, ENNReal.toReal_prod]
      refine Finset.prod_le_one₀ (fun a _ => ENNReal.toReal_nonneg) fun a _ => ?_
      rw [Measure.pi_univ, ENNReal.toReal_prod]
      refine Finset.prod_le_one₀ (fun b _ => ENNReal.toReal_nonneg) fun b _ => ?_
      rw [← FiniteMeasure.ennreal_mass]
      exact_mod_cast hgm _
    have hX : Measurable fun x : Fin R → Fin N → Fin m → ℝ => ∑ a, ∏ b, x a b j := by fun_prop
    have key := measure_interval_le Q hX hT hc₀ (pow_nonneg hθ J) (fun c =>
      (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun x =>
        (Complex.norm_exp_ofReal_mul_I _).le)).trans (by rw [one_mul]; exact hQu))
      (fun c h1 h2 => hj c ⟨h1, h2⟩) (z j)
    have hsub : E ⊆ {x | |∑ a, ∏ b, x a b j - z j| ≤ T⁻¹} := by
      intro x hx
      have := (dist_le_pi_dist (poly x) z j).trans (show dist (poly x) z ≤ T⁻¹ from hx)
      rwa [Real.dist_eq, poly_apply] at this
    refine (measure_mono hsub).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q _)]
    exact ENNReal.ofReal_le_ofReal key
  calc Pr E ≤ _ := hEle
    _ ≤ ∑ _w : Fin R → Fin N → F, ENNReal.ofReal (8 * c₀ / T + 4 * θ ^ J) :=
        Finset.sum_le_sum fun w _ => hone w
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end

end MauldinMatrixSubrings
