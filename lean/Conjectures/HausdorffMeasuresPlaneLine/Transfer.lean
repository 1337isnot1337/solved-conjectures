import Conjectures.HausdorffMeasuresPlaneLine.Arcs
import Conjectures.HausdorffMeasuresPlaneLine.Extract

/-!
# From the curves to the random sets

If the line has a small nonnull set, then a function `g` that is measurable in the sense of
Carathéodory agrees with one Borel function at almost all points of suitable random sets of finite
length.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

local notation "I" => unitInterval

/-- The product measure on the labels, or on the other choices, at all nodes of the tree. -/
noncomputable abbrev PL : Measure (List ℕ → I) := prodM volume (List ℕ)

/-- Almost every statement about pairs holds for almost all second coordinates, for almost all first
coordinates. -/
theorem ae_pairs {p : (List ℕ → U) → Prop} (h : ∀ᵐ ω ∂PO, p ω) :
    ∀ᵐ a ∂PL, ∀ᵐ b ∂PL, p fun σ => (a σ, b σ) := by
  obtain ⟨A, hA, hAm, hA0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 := lintegral_pairs (μ := (volume : Measure I)) (ι := List ℕ)
    (f := A.indicator 1) (measurable_one.indicator hAm)
  have h2 : ∫⁻ ω, A.indicator (1 : (List ℕ → U) → ℝ≥0∞) ω
      ∂(prodM ((volume : Measure I).prod volume) (List ℕ)) = 0 := by
    rw [lintegral_indicator_one hAm]; exact hA0
  have hj : Measurable fun q : (List ℕ → I) × (List ℕ → I) => fun σ => (q.1 σ, q.2 σ) :=
    measurable_pi_iff.2 fun σ => ((measurable_pi_apply σ).comp measurable_fst).prodMk
      ((measurable_pi_apply σ).comp measurable_snd)
  have h3 : Measurable fun q : (List ℕ → I) × (List ℕ → I) =>
      A.indicator (1 : (List ℕ → U) → ℝ≥0∞) fun σ => (q.1 σ, q.2 σ) :=
    (measurable_one.indicator hAm).comp hj
  rw [h2] at h1
  have h4 := (lintegral_eq_zero_iff (Sys.measurable_lintegral_right (ν := PL)
    (f := fun (a b : List ℕ → I) => A.indicator (1 : (List ℕ → U) → ℝ≥0∞) fun σ => (a σ, b σ)) h3)).1 h1.symm
  filter_upwards [h4] with a ha
  filter_upwards [(lintegral_eq_zero_iff (h3.comp measurable_prodMk_left)).1 ha] with b hb
  by_contra hc
  have h5 : (fun σ => (a σ, b σ)) ∈ A := hA hc
  simp only [Function.comp_apply, indicator_of_mem h5, Pi.one_apply, Pi.zero_apply] at hb
  exact one_ne_zero hb

/-- A set of pairs of positive measure has a section of positive measure outside a small union. -/
theorem exists_pair {T : Type} (hT : NoCover T) {A : Set (List ℕ → U)} (hA : MeasurableSet A)
    (hA0 : PO A ≠ 0) (N : T → Set (List ℕ → I)) (hN : ∀ t, PL (N t) = 0)
    (N' : T → (List ℕ → I) → Set (List ℕ → I))
    (hN' : ∀ a, (∀ t, a ∉ N t) → ∀ t, PL (N' t a) = 0) :
    ∃ a b, (fun σ => (a σ, b σ)) ∈ A ∧ ∀ t, b ∉ N' t a := by
  have hj : Measurable fun q : (List ℕ → I) × (List ℕ → I) => fun σ => (q.1 σ, q.2 σ) :=
    measurable_pi_iff.2 fun σ => ((measurable_pi_apply σ).comp measurable_fst).prodMk
      ((measurable_pi_apply σ).comp measurable_snd)
  have hAj := hj hA
  have hF : MeasurableSet {a | PL (Prod.mk a ⁻¹' ((fun q : (List ℕ → I) × (List ℕ → I) =>
      fun σ => (q.1 σ, q.2 σ)) ⁻¹' A)) ≠ 0} :=
    (measurable_measure_prodMk_left hAj) (measurableSet_singleton 0).compl
  have hF0 : PL {a | PL (Prod.mk a ⁻¹' ((fun q : (List ℕ → I) × (List ℕ → I) =>
      fun σ => (q.1 σ, q.2 σ)) ⁻¹' A)) ≠ 0} ≠ 0 := by
    intro h0
    apply hA0
    have h1 := lintegral_pairs (μ := (volume : Measure I)) (ι := List ℕ)
      (f := A.indicator 1) (measurable_one.indicator hA)
    have h2 : ∫⁻ ω, A.indicator (1 : (List ℕ → U) → ℝ≥0∞) ω
        ∂(prodM ((volume : Measure I).prod volume) (List ℕ)) = PO A :=
      lintegral_indicator_one hA
    rw [← h2, h1]
    refine (lintegral_congr_ae (g := 0) ?_).trans lintegral_zero
    have h3 : ∀ᵐ a ∂PL, PL (Prod.mk a ⁻¹' ((fun q : (List ℕ → I) × (List ℕ → I) =>
      fun σ => (q.1 σ, q.2 σ)) ⁻¹' A)) = 0 := by
      rw [ae_iff]; exact h0
    filter_upwards [h3] with a ha
    rw [Pi.zero_apply, ← ha, ← lintegral_indicator_one (measurable_prodMk_left hAj)]
    rfl
  obtain ⟨a, haF, haN⟩ := hT.exists_mem hF hF0 N hN
  obtain ⟨b, hbA, hbN⟩ := hT.exists_mem (measurable_prodMk_left hAj) haF (fun t => N' t a)
    (hN' a haN)
  exact ⟨a, b, hbA, hbN⟩

/-- On a set of branches whose image has finite length `g` is measurable. -/
theorem aemeasurable_branches {g : ℂ → ℝ}
    (hM : ∀ O : Set ℝ, MeasurableSet O → Cara 1 (g ⁻¹' O)) {ι : Type} {Ts : ι → Test} (S : Sys Ts)
    (ω : List ℕ → U) (hd : ∀ᵐ z ∂PZ, UpperDensityLE (S.mu ω) id unitSq 1 1 (S.pt ω z) ∧
      S.pt ω z ∈ unitSq) {Zs : Set (ℕ → I)} (hZs : MeasurableSet Zs)
    (hf : μH[1] (S.pt ω '' Zs) ≠ ∞) :
    AEMeasurable (fun z => g (S.pt ω z)) (PZ.restrict Zs) := by
  obtain ⟨g₁, hg₁, h0⟩ := exists_borel_version hM (measurableSet_toMeasurable μH[1] (S.pt ω '' Zs))
    (by rwa [measure_toMeasurable])
  refine ⟨fun z => g₁ (S.pt ω z), hg₁.comp (S.measurable_pt_right ω), ?_⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' hZs]
  let Z' : Set (ℕ → I) := {z | z ∈ Zs ∧ g (S.pt ω z) ≠ g₁ (S.pt ω z) ∧
    UpperDensityLE (S.mu ω) id unitSq 1 1 (S.pt ω z) ∧ S.pt ω z ∈ unitSq}
  have h1 : PZ Z' = 0 := by
    refine nonpos_iff_eq_zero.1 ((S.measure_branches_le ω Z').trans ?_)
    refine (le_hausdorff_of_density (f := id) (Y := unitSq) one_pos one_pos ?_ ?_).trans ?_
    · rintro _ ⟨z, hz, rfl⟩; exact hz.2.2.2
    · rintro _ ⟨z, hz, rfl⟩; exact hz.2.2.1
    · rw [image_id, ENNReal.ofReal_one, one_mul, ← h0]
      refine measure_mono ?_
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨subset_toMeasurable _ _ (mem_image_of_mem _ hz.1), hz.2.1⟩
  filter_upwards [hd, measure_eq_zero_iff_ae_notMem.1 h1] with z hz hz' hzs
  by_contra hc
  exact hz' ⟨hzs, hc, hz⟩

/-- **Agreement with a Borel function.** The index type `T` is assumed to be equinumerous with its
square, too small to index a covering by null sets, and large enough to index a set that meets every
Borel set of positive measure. -/
theorem exists_agrees {g : ℂ → ℝ} (hM : ∀ O : Set ℝ, MeasurableSet O → Cara 1 (g ⁻¹' O))
    {T : Type} (e : T ≃ T × T) (hT : NoCover T) {x : T → ℝ} (hx : Meets volume x) :
    ∃ G : ℂ → ℝ, Measurable G ∧ Agrees g G := by
  obtain ⟨G, hG, N, hN, hGN⟩ := exists_borel_on_lines hM hT hx
  obtain ⟨v₀, hv₀, hvN⟩ := hx.exists_translate e hT N hN
  refine ⟨G, hG, ?_⟩
  intro ι Ts S hid Γ hΓ 𝒢 h𝒢 h𝒢0 hfin
  obtain ⟨N₂, hN₂, hcrv⟩ := S.toCore.ae_crv hM hG hv₀ fun t ht => hGN _ ht (hvN t)
  obtain ⟨z₀, hz₀⟩ := hx.exists_of_real PZ
  -- typical branches
  let Pz : (ℕ → I) → Prop := fun z => ∀ᵐ ω ∂PO, ∀ i, S.pt ω z ∈ cell (S.n i) (S.sta ω z i).1
  have hPz : ∀ᵐ z ∂PZ, Pz z :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae S.ae_mem_cell)
  -- typical trees
  have hω : ∀ᵐ ω ∂PO, ∀ᵐ z ∂PZ, UpperDensityLE (S.mu ω) id unitSq 1 1 (S.pt ω z) ∧
      S.pt ω z ∈ unitSq :=
    Measure.ae_ae_of_ae_prod (hid.and S.ae_mem_unitSq)
  obtain ⟨X, hX, hXm, hX0⟩ := exists_measurable_superset_of_null (ae_iff.1 hω)
  let lb : (List ℕ → I) → (ℕ → I) → ℕ → I := fun a z k => a (S.pre z (k + 1))
  have hlb : ∀ z, MeasurePreserving (fun a => lb a z) PL PS := fun z =>
    measurePreserving_reindex (volume : Measure I) (S.pre_injective z)
  let cellp : (List ℕ → I) → (List ℕ → I) → (ℕ → I) → Prop := fun a b z =>
    ∀ i, S.pt (fun σ => (a σ, b σ)) z ∈ cell (S.n i) (S.sta (fun σ => (a σ, b σ)) z i).1
  have hcellp : ∀ t, Pz (z₀ t) → ∀ᵐ a ∂PL, ∀ᵐ b ∂PL, cellp a b (z₀ t) := fun t ht => ae_pairs ht
  obtain ⟨a, b, hab, hbad⟩ := exists_pair hT (h𝒢.diff hXm)
    (by rwa [measure_sdiff_null hX0])
    (fun t => (fun a => lb a (z₀ (e t).1)) ⁻¹' N₂ (e t).2 ∪
      {a | Pz (z₀ t) ∧ ¬ ∀ᵐ b ∂PL, cellp a b (z₀ t)})
    (fun t => measure_union_null ((hlb _).quasiMeasurePreserving.preimage_null (hN₂ _)) (by
      by_cases ht : Pz (z₀ t)
      · simpa only [ht, true_and] using ae_iff.1 (hcellp t ht)
      · simp [ht]))
    (fun t a => {b | Pz (z₀ t) ∧ g (S.pt (fun σ => (a σ, b σ)) (z₀ t)) ≠
      G (S.pt (fun σ => (a σ, b σ)) (z₀ t))}) (fun a ha t => by
      by_cases ht : Pz (z₀ t)
      swap
      · simp [ht]
      have h1 : ∀ᵐ b ∂PL, cellp a b (z₀ t) := by
        by_contra hc
        exact ha t (Or.inr ⟨ht, hc⟩)
      have h2 : ∀ s, lb a (z₀ t) ∉ N₂ s := fun s hs => by
        refine ha (e.symm (t, s)) (Or.inl ?_)
        simpa only [mem_preimage, Equiv.apply_symm_apply] using hs
      have h3 := hcrv _ h2
      rw [ae_restrict_iff' measurableSet_Ico] at h3
      obtain ⟨A, hA, hAm, hA0⟩ := exists_measurable_superset_of_null (ae_iff.1 h3)
      have h4 : PS {b' | (S.run 0 Core.st0 (fun k => (lb a (z₀ t) k, b' k))).im ∈ A} = 0 := by
        refine nonpos_iff_eq_zero.1 ((S.law_height _ hAm).trans ?_)
        rw [Measure.restrict_apply hAm, measure_mono_null inter_subset_left hA0, mul_zero]
      have h5 := (hlb (z₀ t)).quasiMeasurePreserving.preimage_null h4
      refine measure_mono_null (fun b hb => ?_) (measure_union_null h5 (ae_iff.1 h1))
      by_contra hc
      simp only [mem_union, not_or, mem_ofPred_eq, not_not, mem_preimage] at hc
      obtain ⟨hc1, hc2⟩ := hc
      have h6 : ∀ i, S.sta (fun σ => (a σ, b σ)) (z₀ t) i =
          S.tr (lb a (z₀ t)) (lb b (z₀ t)) i := fun i => S.sta_eq _ _ i
      have h7 : S.pt (fun σ => (a σ, b σ)) (z₀ t) =
          S.run 0 Core.st0 (fun k => (lb a (z₀ t) k, lb b (z₀ t) k)) := rfl
      have h8 := S.run_eq_crv (lb a (z₀ t)) (lb b (z₀ t)) fun i => by
        rw [← h6, ← h7]; exact hc2 i
      have h9 := hc2 0
      rw [h6, S.n_zero] at h9
      have h10 : S.pt (fun σ => (a σ, b σ)) (z₀ t) ∈ unitSq := h9
      have h11 := (mem_unitSq.1 h10).2
      refine hc1 (hA ?_)
      simp only [mem_ofPred_eq, Classical.not_imp]
      rw [← h8, ← h7]
      exact ⟨h11, hb.2⟩)
  -- the chosen tree
  set ω : List ℕ → U := fun σ => (a σ, b σ)
  have hω' : ∀ᵐ z ∂PZ, UpperDensityLE (S.mu ω) id unitSq 1 1 (S.pt ω z) ∧
      S.pt ω z ∈ unitSq := by
    by_contra hc; exact hab.2 (hX hc)
  refine ⟨ω, hab.1, ?_⟩
  have hZs : MeasurableSet {z | (ω, z) ∈ Γ} := measurable_prodMk_left hΓ
  have h1 := aemeasurable_branches hM S ω hω' hZs (hfin ω hab.1)
  have h2 := hz₀.null hZs (nullMeasurableSet_eq_fun h1
    (hG.comp (S.measurable_pt_right ω)).aemeasurable).compl (ae_restrict_of_ae hPz)
    fun t _ ht h => hbad t ⟨ht, h⟩
  have h3 : ∀ᵐ z ∂(PZ.restrict {z | (ω, z) ∈ Γ}), g (S.pt ω z) = G (S.pt ω z) := h2
  exact (ae_restrict_iff' hZs).1 h3

end HausdorffMeasuresPlaneLine
