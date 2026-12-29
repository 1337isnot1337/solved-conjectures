import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Dynamics.Ergodic.Ergodic

/-!
# The natural extension

For a measure preserving map `T` of a standard Borel probability space, a probability on sequences
`(x_0, x_{-1}, x_{-2}, …)` with `T x_{-n-1} = x_{-n}`, invariant under the extended map, and its
ergodicity.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory Preorder
open scoped ENNReal

namespace NormalityBeyondPisot

variable {X : Type*} [MeasurableSpace X]

/-- The extended map `(x_0, x_{-1}, …) ↦ (T x_0, x_0, x_{-1}, …)`. -/
def extMap (T : X → X) (ω : ℕ → X) : ℕ → X
  | 0 => T (ω 0)
  | n + 1 => ω n

lemma measurable_extMap {T : X → X} (hT : Measurable T) : Measurable (extMap T) := by
  refine measurable_pi_iff.2 fun n => ?_
  cases n with
  | zero => exact hT.comp (measurable_pi_apply 0)
  | succ n => exact measurable_pi_apply n

omit [MeasurableSpace X] in
lemma extMap_iterate_zero (T : X → X) (m : ℕ) (ω : ℕ → X) : (extMap T)^[m] ω 0 = T^[m] (ω 0) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', extMap, ih, Function.iterate_succ_apply']

omit [MeasurableSpace X] in
lemma extMap_iterate_add (T : X → X) (m n : ℕ) (ω : ℕ → X) : (extMap T)^[m] ω (n + m) = ω n := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ← add_assoc, extMap, ih]

/-- The first `n + 1` coordinates as a function of the last one. -/
def segment (T : X → X) (n : ℕ) (x : X) : (i : Finset.Iic n) → X := fun i => T^[n - i] x

lemma measurable_segment {T : X → X} (hT : Measurable T) (n : ℕ) : Measurable (segment T n) :=
  measurable_pi_iff.2 fun i => hT.iterate (n - i)

/-- **The natural extension.** -/
theorem exists_extension [StandardBorelSpace X] [Nonempty X] {T : X → X} {ν : Measure X}
    [IsProbabilityMeasure ν] (hT : MeasurePreserving T ν ν) :
    ∃ R : Measure (ℕ → X), IsProbabilityMeasure R ∧
      ∀ n, R.map (frestrictLe (π := fun _ => X) n) = ν.map (segment T n) := by
  set K : Kernel X X := condDistrib id T ν with hK
  have hKT : ν ⊗ₘ K = ν.map fun x => (T x, x) := by
    have := compProd_map_condDistrib (μ := ν) hT.measurable.aemeasurable aemeasurable_id
    rwa [hT.map_eq] at this
  set κ : (n : ℕ) → Kernel ((i : Finset.Iic n) → X) X := fun n =>
    K.comap (fun u => u ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _) with hκ
  set ν₀ : Measure ((i : Finset.Iic 0) → X) := ν.map (segment T 0) with hν₀
  have : IsProbabilityMeasure ν₀ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_segment hT.measurable 0).aemeasurable).2 inferInstance
  set R : Measure (ℕ → X) := Kernel.traj (X := fun _ => X) κ 0 ∘ₘ ν₀ with hR
  refine ⟨R, inferInstance, fun n => ?_⟩
  have hstep : ∀ n, (R.map (frestrictLe (π := fun _ => X) n)) ⊗ₘ κ n
      = R.map fun ω => (frestrictLe (π := fun _ => X) n ω, ω (n + 1)) := by
    intro n
    have hm1 : Measurable fun ω : ℕ → X => (frestrictLe (π := fun _ => X) n ω, ω (n + 1)) := by fun_prop
    have hm0 : Measurable (frestrictLe (π := fun _ => X) n) := by fun_prop
    refine Measure.ext fun A hA => ?_
    have hk := Kernel.measurable_kernel_prodMk_left (κ := κ n) hA
    rw [Measure.compProd_apply hA, Measure.map_apply hm1 hA, lintegral_map hk hm0, hR]
    refine (Measure.lintegral_bind (Kernel.aemeasurable _) (hk.comp hm0).aemeasurable).trans ?_
    rw [Measure.bind_apply (hm1 hA) (Kernel.aemeasurable _)]
    refine lintegral_congr fun u => ?_
    have h1 := Kernel.partialTraj_compProd_eq_map_traj (X := fun _ => X) (κ := κ) (Nat.zero_le n)
      (x₀ := u)
    have h2 := congrArg (fun m : Measure _ => m A) h1
    rw [Measure.map_apply hm1 hA, Measure.compProd_apply hA,
      ← Kernel.traj_map_frestrictLe_apply, lintegral_map hk hm0] at h2
    exact h2
  induction n with
  | zero =>
    rw [hR, Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe, Kernel.partialTraj_self,
      Measure.id_comp]
  | succ n ih =>
    have h1 := hstep n
    rw [ih] at h1
    -- glue the last coordinate
    set G : ((i : Finset.Iic n) → X) × X → ((i : Finset.Iic (n + 1)) → X) := fun q i =>
      if h : (i : ℕ) ≤ n then q.1 ⟨i, Finset.mem_Iic.2 h⟩ else q.2 with hG
    have hGm : Measurable G := by
      refine measurable_pi_iff.2 fun i => ?_
      by_cases h : (i : ℕ) ≤ n
      · simp only [hG, h, dite_true]; fun_prop
      · simp only [hG, h, dite_false]; fun_prop
    have h2 : (ν.map (segment T n)) ⊗ₘ κ n = ν.map fun x => (segment T n (T x), x) := by
      have hsm := measurable_segment hT.measurable n
      have hm2 : Measurable fun x => (segment T n (T x), x) := (hsm.comp hT.measurable).prodMk measurable_id
      have hm3 : Measurable fun x => (T x, x) := hT.measurable.prodMk measurable_id
      refine Measure.ext_prod fun {A B} hA hB => ?_
      rw [Measure.compProd_apply_prod hA hB, setLIntegral_map hA (Kernel.measurable_coe _ hB) hsm,
        Measure.map_apply hm2 (hA.prod hB)]
      have h3 := congrArg (fun m : Measure (X × X) => m ((segment T n ⁻¹' A) ×ˢ B)) hKT
      rw [Measure.compProd_apply_prod (hsm hA) hB,
        Measure.map_apply hm3 ((hsm hA).prod hB)] at h3
      refine Eq.trans ?_ h3
      refine lintegral_congr fun x => ?_
      rw [hκ, Kernel.comap_apply]
      simp [segment]
    rw [h2] at h1
    have h4 := congrArg (Measure.map G) h1
    have hm2 : Measurable fun x => (segment T n (T x), x) :=
      ((measurable_segment hT.measurable n).comp hT.measurable).prodMk measurable_id
    rw [Measure.map_map hGm hm2, Measure.map_map hGm (by fun_prop)] at h4
    refine Eq.trans ?_ (h4.symm.trans ?_)
    · congr 1; ext ω i
      have hi := Finset.mem_Iic.1 i.2
      by_cases h : (i : ℕ) ≤ n
      · simp [hG, h]
      · have : (i : ℕ) = n + 1 := by omega
        simp only [hG, Function.comp_apply, frestrictLe, Finset.restrict_def, this]
        rw [dite_eq_right (by omega)]
    · congr 1; ext x i
      have hi := Finset.mem_Iic.1 i.2
      by_cases h : (i : ℕ) ≤ n
      · simp only [hG, Function.comp_apply, h, dite_true, segment]
        rw [← Function.iterate_succ_apply, show n + 1 - (i : ℕ) = (n - i).succ by omega]
      · have : (i : ℕ) = n + 1 := by omega
        simp only [hG, Function.comp_apply, segment, this, Nat.sub_self, Function.iterate_zero, id]
        rw [dite_eq_right (by omega)]

section properties

variable {T : X → X} {ν : Measure X} [IsProbabilityMeasure ν] {R : Measure (ℕ → X)}
  [IsProbabilityMeasure R]

lemma ext_of_segments {R' : Measure (ℕ → X)} [IsProbabilityMeasure R']
    (h : ∀ n, R.map (frestrictLe (π := fun _ => X) n) = R'.map (frestrictLe (π := fun _ => X) n)) :
    R = R' := by
  have hP : IsProjectiveLimit R fun I : Finset ℕ => R.map I.restrict := fun I => rfl
  have hQ : IsProjectiveLimit R' fun I : Finset ℕ => R.map I.restrict := fun I => by
    have hI : I ⊆ Finset.Iic (I.sup id) := fun i hi => Finset.mem_Iic.2 (Finset.le_sup (f := id) hi)
    have e : ∀ R : Measure (ℕ → X), R.map I.restrict
        = (R.map (frestrictLe (π := fun _ => X) (I.sup id))).map (Finset.restrict₂ (π := fun _ => X) hI) :=
      fun R => by
        have h1 : Measurable (Finset.restrict₂ (π := fun _ => X) hI) := Finset.measurable_restrict₂ hI
        have h2 : Measurable (frestrictLe (π := fun _ => X) (I.sup id)) := by fun_prop
        exact (Measure.map_map (μ := R) h1 h2).symm
    rw [e, ← h, ← e]
  have : ∀ I : Finset ℕ, IsFiniteMeasure (R.map I.restrict) := fun I => inferInstance
  exact hP.unique hQ

variable (hR : ∀ n, R.map (frestrictLe (π := fun _ => X) n) = ν.map (segment T n))
include hR

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure R] in
lemma ext_map_apply (hT : Measurable T) (n : ℕ) : R.map (fun ω => ω n) = ν := by
  have h1 := congrArg (Measure.map fun u : (i : Finset.Iic n) → X => u ⟨n, Finset.mem_Iic.2 le_rfl⟩) (hR n)
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop)
    (measurable_segment hT n)] at h1
  refine Eq.trans ?_ (h1.trans ?_)
  · rfl
  · have : (fun u : (i : Finset.Iic n) → X => u ⟨n, Finset.mem_Iic.2 le_rfl⟩) ∘ segment T n = id := by
      ext x; simp [segment]
    rw [this, Measure.map_id]

omit [IsProbabilityMeasure ν] in
/-- The extended map preserves the extended measure. -/
lemma measurePreserving_extMap (hT : MeasurePreserving T ν ν) : MeasurePreserving (extMap T) R R := by
  have hm := measurable_extMap hT.measurable
  have hprob : IsProbabilityMeasure (R.map (extMap T)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine ⟨hm, ext_of_segments fun n => ?_⟩
  rw [Measure.map_map (by fun_prop) hm]
  set G : ((i : Finset.Iic n) → X) → ((i : Finset.Iic n) → X) := fun u i =>
    if (i : ℕ) = 0 then T (u ⟨0, by simp⟩) else u ⟨i - 1, by have := Finset.mem_Iic.1 i.2; simp; omega⟩
    with hG
  have hGm : Measurable G := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : (i : ℕ) = 0
    · simp only [hG, h, ite_true]; exact hT.measurable.comp (measurable_pi_apply _)
    · simp only [hG, h, ite_false]; exact measurable_pi_apply _
  have e1 : frestrictLe (π := fun _ => X) n ∘ extMap T = G ∘ frestrictLe (π := fun _ => X) n := by
    ext ω i
    obtain ⟨i, hi⟩ := i
    cases i with
    | zero => simp [hG, extMap]
    | succ i => simp [hG, extMap]
  rw [e1, ← Measure.map_map hGm (by fun_prop), hR, Measure.map_map hGm (measurable_segment hT.measurable n)]
  have e2 : G ∘ segment T n = segment T n ∘ T := by
    ext x i
    obtain ⟨i, hi⟩ := i
    have hi' := Finset.mem_Iic.1 hi
    cases i with
    | zero =>
      simp only [hG, segment, Function.comp_apply, ite_true, Nat.sub_zero]
      rw [← Function.iterate_succ_apply' (f := T), Function.iterate_succ_apply]
    | succ i =>
      simp only [hG, segment, Function.comp_apply, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [← Function.iterate_succ_apply, show n - i = (n - (i + 1)).succ by omega]
  rw [e2, ← Measure.map_map (measurable_segment hT.measurable n) hT.measurable, hT.map_eq]

/-- The σ-algebra of the zeroth coordinate. -/
@[instance_reducible] def zeroAlg (X : Type*) [MeasurableSpace X] : MeasurableSpace (ℕ → X) :=
  MeasurableSpace.comap (fun ω => ω 0) inferInstance

omit [IsProbabilityMeasure ν] in
/-- The natural extension of an ergodic map is ergodic. -/
theorem ergodic_extMap [StandardBorelSpace X] (hT : Ergodic T ν) : Ergodic (extMap T) R := by
  have hS := measurePreserving_extMap hR hT.toMeasurePreserving
  have hTm := hT.measurable
  refine Ergodic.of_preimage_eq hS fun A hA hinv => ?_
  -- approximate `A` by a function of the last coordinate
  set g : (ℕ → X) → ℝ := A.indicator fun _ => 1 with hg
  have hgi : Integrable g R := (integrable_const _).indicator hA
  have hgS : ∀ n ω, g ((extMap T)^[n] ω) = g ω := by
    intro n
    induction n with
    | zero => intro ω; rfl
    | succ n ih =>
      intro ω
      rw [Function.iterate_succ_apply, ih]
      have : extMap T ω ∈ A ↔ ω ∈ A := by rw [← mem_preimage, hinv]
      by_cases h : ω ∈ A
      · rw [hg, indicator_of_mem h, indicator_of_mem (this.2 h)]
      · rw [hg, indicator_of_notMem h, indicator_of_notMem fun h' => h (this.1 h')]
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → X)) := Filtration.piLE
  have hsup : (⨆ n, ℱ n : MeasurableSpace (ℕ → X)) = MeasurableSpace.pi := by
    refine le_antisymm (iSup_le ℱ.le) ?_
    refine iSup_le fun n => ?_
    refine le_trans ?_ (le_iSup (fun n => (ℱ n : MeasurableSpace (ℕ → X))) n)
    have : Measurable[ℱ n] fun ω : ℕ → X => ω n :=
      (measurable_pi_apply (⟨n, mem_Iic.2 le_rfl⟩ : Set.Iic n)).comp (comap_measurable (restrictLe n))
    exact this.comap_le
  have hgm : StronglyMeasurable g := stronglyMeasurable_const.indicator hA
  have hlim := hgi.tendsto_eLpNorm_condExp (μ := R) (ℱ := ℱ) (by rw [hsup]; exact hgm)
  -- functions of the zeroth coordinate that approximate `g`
  have happ : ∀ n, ∃ ψ : X → ℝ, Measurable ψ ∧
      eLpNorm (fun ω => ψ (ω 0) - g ω) 1 R = eLpNorm (R[g | ℱ n] - g) 1 R := by
    intro n
    have h1 : Measurable[MeasurableSpace.comap (frestrictLe (π := fun _ => X) n) inferInstance]
        (R[g | ℱ n]) := by
      have := Filtration.piLE_eq_comap_frestrictLe (X := fun _ : ℕ => X) n
      rw [← this]; exact stronglyMeasurable_condExp.measurable
    obtain ⟨φ, hφ, hφe⟩ := h1.exists_eq_measurable_comp
    have hsm := measurable_segment hTm n
    refine ⟨φ ∘ segment T n, hφ.comp hsm, ?_⟩
    have h2 : ∀ᵐ ω ∂R, frestrictLe (π := fun _ => X) n ω = segment T n (ω n) := by
      have hAm : MeasurableSet {u : (i : Finset.Iic n) → X |
          u = segment T n (u ⟨n, Finset.mem_Iic.2 le_rfl⟩)} :=
        measurableSet_eq_fun measurable_id (hsm.comp (measurable_pi_apply _))
      have h3 : ∀ᵐ u ∂(R.map (frestrictLe (π := fun _ => X) n)),
          u = segment T n (u ⟨n, Finset.mem_Iic.2 le_rfl⟩) := by
        rw [hR]
        refine (ae_map_iff hsm.aemeasurable hAm).2 (Eventually.of_forall fun x => ?_)
        congr 1
        simp [segment]
      exact ae_of_ae_map (by fun_prop) h3
    have h4 : (R[g | ℱ n] - g) =ᵐ[R] fun ω => (φ ∘ segment T n) (ω n) - g ω := by
      filter_upwards [h2] with ω h
      rw [Pi.sub_apply, hφe, Function.comp_apply, h]; rfl
    rw [eLpNorm_congr_ae h4]
    have h5 := (hS.iterate n).map_eq
    have h6 : AEStronglyMeasurable (fun ω : ℕ → X => (φ ∘ segment T n) (ω n) - g ω) R :=
      (((hφ.comp hsm).comp (measurable_pi_apply n)).sub hgm.measurable).aestronglyMeasurable
    conv_rhs => rw [← h5]
    rw [eLpNorm_map_measure (by rw [h5]; exact h6) (hS.iterate n).measurable.aemeasurable]
    congr 1; ext ω
    have := extMap_iterate_add T n 0 ω
    rw [zero_add] at this
    simp only [Function.comp_apply, hgS, this]
  choose ψ hψm hψ using happ
  -- hence `g` is a function of the zeroth coordinate
  have hσle : zeroAlg X ≤ MeasurableSpace.pi := (measurable_pi_apply 0).comap_le
  have hgσ : R[g | zeroAlg X] =ᵐ[R] g := by
    have hz : eLpNorm (R[g | zeroAlg X] - g) 1 R = 0 := by
      refine le_antisymm (ge_of_tendsto' (x := atTop) (b := eLpNorm (R[g | zeroAlg X] - g) 1 R)
        (f := fun n => 2 * eLpNorm (R[g | ℱ n] - g) 1 R) ?_ fun n => ?_) zero_le
      · simpa using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofNat_ne_top)
      · by_cases hinf : eLpNorm (R[g | ℱ n] - g) 1 R = ⊤
        · rw [hinf]; simp
        have hψσ : Measurable[zeroAlg X] fun ω : ℕ → X => ψ n (ω 0) := (hψm n).comp (comap_measurable _)
        have hψ' := (hψm n).comp (measurable_pi_apply (X := fun _ : ℕ => X) 0)
        have hdi : Integrable (fun ω => ψ n (ω 0) - g ω) R := by
          refine memLp_one_iff_integrable.1 ?_
          rw [MemLp, hψ]; exact lt_top_iff_ne_top.2 hinf
        have hψi : Integrable (fun ω => ψ n (ω 0)) R := by
          have := hdi.add hgi
          refine this.congr (Eventually.of_forall fun ω => ?_)
          simp
        have e1 : R[g | zeroAlg X] - g =ᵐ[R] (fun ω => ψ n (ω 0) - g ω) - R[fun ω => ψ n (ω 0) - g ω | zeroAlg X] := by
          have h1 := condExp_sub hψi hgi (zeroAlg X)
          have h2 := condExp_of_stronglyMeasurable hσle hψσ.stronglyMeasurable hψi
          filter_upwards [h1] with ω h1
          have h3 : (R[fun ω => ψ n (ω 0) - g ω | zeroAlg X]) ω = ψ n (ω 0) - (R[g | zeroAlg X]) ω := by
            rw [← congrFun h2 ω]; exact h1
          rw [Pi.sub_apply, Pi.sub_apply, h3]; ring
        rw [eLpNorm_congr_ae e1]
        refine (eLpNorm_sub_le le_rfl).trans ?_
        rw [two_mul]
        refine add_le_add (hψ n).le ((eLpNorm_condExp_le_eLpNorm _ le_rfl).trans (hψ n).le)
    have hz' := (eLpNorm_eq_zero_iff one_ne_zero).1 hz
    filter_upwards [hz'] with ω h
    exact sub_eq_zero.1 h
  obtain ⟨φ, hφ, hφe⟩ := (stronglyMeasurable_condExp (μ := R) (f := g) (m := zeroAlg X)).measurable.exists_eq_measurable_comp
  set B : Set X := φ ⁻¹' {1} with hB
  have hBm : MeasurableSet B := hφ (measurableSet_singleton 1)
  have hAB : A =ᵐ[R] (fun ω : ℕ → X => ω 0) ⁻¹' B := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [hgσ] with ω h
    rw [hφe] at h
    simp only [hB, mem_preimage, mem_singleton_iff]
    rw [Function.comp_apply] at h
    rw [h]
    by_cases hω : ω ∈ A <;> simp [hg, hω]
  have h0 : MeasurePreserving (fun ω : ℕ → X => ω 0) R ν :=
    ⟨measurable_pi_apply 0, ext_map_apply hR hTm 0⟩
  have hBinv : T ⁻¹' B =ᵐ[ν] B := by
    have h1 : (extMap T) ⁻¹' ((fun ω : ℕ → X => ω 0) ⁻¹' B) =ᵐ[R] (fun ω : ℕ → X => ω 0) ⁻¹' B := by
      have h2 := hS.quasiMeasurePreserving.preimage_ae_eq hAB
      rw [hinv] at h2
      exact h2.symm.trans hAB
    have h3 : (fun ω : ℕ → X => ω 0) ⁻¹' (T ⁻¹' B) =ᵐ[R] (fun ω : ℕ → X => ω 0) ⁻¹' B := h1
    rw [ae_eq_set] at h3 ⊢
    rw [← preimage_sdiff, ← preimage_sdiff, h0.measure_preimage ((hTm hBm).diff hBm).nullMeasurableSet,
      h0.measure_preimage (hBm.diff (hTm hBm)).nullMeasurableSet] at h3
    exact h3
  rcases hT.toPreErgodic.ae_empty_or_univ hBm.nullMeasurableSet hBinv with h | h
  · refine (eventuallyEmptyOrUniv_iff'.2 (Or.inl (hAB.trans ?_)))
    exact h0.quasiMeasurePreserving.preimage_ae_eq h
  · refine (eventuallyEmptyOrUniv_iff'.2 (Or.inr (hAB.trans ?_)))
    exact h0.quasiMeasurePreserving.preimage_ae_eq h

end properties

end NormalityBeyondPisot
