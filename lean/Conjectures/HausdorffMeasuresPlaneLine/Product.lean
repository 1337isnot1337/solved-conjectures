import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Infinite products of a probability measure

Fubini's theorem for splitting off some coordinates of an infinite product.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- The product of copies of `μ` over the index type `ι`. -/
noncomputable abbrev prodM (ι : Type*) : Measure (ι → X) := Measure.infinitePi fun _ => μ

variable {ι κ : Type*}

theorem measurable_extend {g : κ → ι} :
    Measurable fun p : (ι → X) × (κ → X) => Function.extend g p.2 p.1 := by
  classical
  refine measurable_pi_iff.2 fun a => ?_
  by_cases h : ∃ k, g k = a
  · simp only [Function.extend_def, h, dite_true]
    exact (measurable_pi_apply _).comp measurable_snd
  · simp only [Function.extend_def, h, dite_false]
    exact (measurable_pi_apply _).comp measurable_fst

/-- Replacing the coordinates in the range of an injection by independent ones preserves the
product measure. -/
theorem measurePreserving_extend {g : κ → ι} (hg : Function.Injective g) :
    MeasurePreserving (fun p : (ι → X) × (κ → X) => Function.extend g p.2 p.1)
      ((prodM μ ι).prod (prodM μ κ)) (prodM μ ι) := by
  classical
  refine ⟨measurable_extend, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply measurable_extend
    (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  set s₁ := s.filter (fun a => a ∉ range g)
  set s₂ := s.preimage g hg.injOn
  have h1 : (fun p : (ι → X) × (κ → X) => Function.extend g p.2 p.1) ⁻¹' (Set.pi s t) =
      (Set.pi s₁ t) ×ˢ (Set.pi s₂ fun k => t (g k)) := by
    ext ⟨ω, u⟩
    simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.mem_coe, s₁, s₂, Finset.mem_filter,
      Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨fun a ha => ?_, fun k hk => ?_⟩
      · have := h a ha.1
        rwa [Function.extend_apply' _ _ _ ha.2] at this
      · have := h _ hk
        rwa [hg.extend_apply] at this
    · rintro ⟨h1, h2⟩ a ha
      by_cases hr : a ∈ range g
      · obtain ⟨k, rfl⟩ := hr
        rw [hg.extend_apply]; exact h2 k ha
      · rw [Function.extend_apply' _ _ _ hr]; exact h1 a ⟨ha, hr⟩
  rw [h1, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i,
    Measure.infinitePi_pi _ fun i _ => ht _]
  have h2 : ∏ k ∈ s₂, μ (t (g k)) = ∏ a ∈ s.filter (fun a => a ∈ range g), μ (t a) :=
    Finset.prod_preimage' g s hg.injOn fun a => μ (t a)
  rw [h2, mul_comm]
  exact Finset.prod_filter_mul_prod_filter_not s (fun a => a ∈ range g) fun a => μ (t a)

/-- Fubini: coordinates in the range of `g` are independent of anything that does not depend on
them. -/
theorem lintegral_split {β : Type*} [MeasurableSpace β] {g : κ → ι} (hg : Function.Injective g)
    {F : (ι → X) → β} (hF : Measurable F)
    (hdep : ∀ ω ω', (∀ a ∉ range g, ω a = ω' a) → F ω = F ω')
    {H : β → (κ → X) → ℝ≥0∞} (hH : Measurable fun p : β × (κ → X) => H p.1 p.2) :
    ∫⁻ ω, H (F ω) (fun k => ω (g k)) ∂(prodM μ ι) =
      ∫⁻ ω, ∫⁻ u, H (F ω) u ∂(prodM μ κ) ∂(prodM μ ι) := by
  have hm : Measurable fun ω : ι → X => H (F ω) (fun k => ω (g k)) :=
    hH.comp (hF.prodMk (measurable_pi_iff.2 fun k => measurable_pi_apply _))
  rw [← (measurePreserving_extend μ hg).lintegral_comp hm, lintegral_prod]
  · refine lintegral_congr fun ω => lintegral_congr fun u => ?_
    congr 1
    · exact hdep _ _ fun a ha => Function.extend_apply' _ _ _ ha
    · ext k; exact hg.extend_apply _ _ _
  · exact (hm.comp measurable_extend).aemeasurable

/-- Reindexing by an injection preserves the product measure. -/
theorem measurePreserving_reindex {g : κ → ι} (hg : Function.Injective g) :
    MeasurePreserving (fun (ω : ι → X) k => ω (g k)) (prodM μ ι) (prodM μ κ) := by
  have hm : Measurable fun (ω : ι → X) k => ω (g k) :=
    measurable_pi_iff.2 fun k => measurable_pi_apply _
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, ← lintegral_indicator_one (hm hs)]
  have := lintegral_split μ hg (F := fun _ => ()) measurable_const (fun _ _ _ => rfl)
    (H := fun _ u => s.indicator 1 u) ((measurable_one.indicator hs).comp measurable_snd)
  simp only [lintegral_const, measure_univ, mul_one, lintegral_indicator_one hs] at this
  exact this

/-- The sequence with first term `a` and tail `u`. -/
def cons (a : X) (u : ℕ → X) : ℕ → X
  | 0 => a
  | k + 1 => u k

omit [MeasurableSpace X] in
@[simp] theorem cons_zero (a : X) (u : ℕ → X) : cons a u 0 = a := rfl
omit [MeasurableSpace X] in
@[simp] theorem cons_succ (a : X) (u : ℕ → X) (k : ℕ) : cons a u (k + 1) = u k := rfl

theorem measurable_cons : Measurable fun p : X × (ℕ → X) => cons p.1 p.2 := by
  refine measurable_pi_iff.2 fun k => ?_
  cases k
  · exact measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

/-- Splitting off the first coordinate. -/
theorem lintegral_cons {f : (ℕ → X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f u ∂(prodM μ ℕ) = ∫⁻ a, ∫⁻ u, f (cons a u) ∂(prodM μ ℕ) ∂μ := by
  have h := lintegral_split μ (g := Nat.succ) Nat.succ_injective (F := fun ω : ℕ → X => ω 0)
    (measurable_pi_apply 0) (fun ω ω' h => h 0 (by simp)) (H := fun a u => f (cons a u))
    (hf.comp measurable_cons)
  have h1 : ∀ ω : ℕ → X, cons (ω 0) (fun k => ω k.succ) = ω := fun ω => by
    ext k; cases k <;> rfl
  simp only [h1] at h
  rw [h]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 0).lintegral_comp
    (Measurable.lintegral_prod_right' (f := fun p : X × (ℕ → X) => f (cons p.1 p.2))
      (hf.comp measurable_cons))

/-- An integral over the product of pairs is an iterated integral. -/
theorem lintegral_pairs {f : (ι → X × X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(prodM (μ.prod μ) ι) =
      ∫⁻ a, ∫⁻ b, f (fun i => (a i, b i)) ∂(prodM μ ι) ∂(prodM μ ι) := by
  have h1 : MeasurePreserving (fun (ω : ι × Fin 2 → X) (i : ι) => (ω (i, 0), ω (i, 1)))
      (prodM μ (ι × Fin 2)) (prodM (μ.prod μ) ι) := by
    have hm : Measurable fun (ω : ι × Fin 2 → X) (i : ι) => (ω (i, 0), ω (i, 1)) :=
      measurable_pi_iff.2 fun i => (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    refine ⟨hm, ?_⟩
    have h2 := Measure.infinitePi_map_curry (ι := ι) (κ := Fin 2) (fun _ _ => μ)
    have h3 := measurePreserving_finTwoArrow μ
    have h4 := Measure.infinitePi_map_pi (fun _ : ι => Measure.infinitePi fun _ : Fin 2 => μ)
      (f := fun _ => MeasurableEquiv.finTwoArrow) fun _ => MeasurableEquiv.measurable _
    simp only [Measure.infinitePi_eq_pi, h3.map_eq] at h2 h4
    refine Eq.trans ?_ h4
    have hc : Measurable fun (x : ι → Fin 2 → X) i => MeasurableEquiv.finTwoArrow (x i) :=
      measurable_pi_iff.2 fun i => (MeasurableEquiv.measurable _).comp (measurable_pi_apply i)
    rw [← h2, Measure.map_map hc (MeasurableEquiv.measurable _)]
    rfl
  rw [← h1.lintegral_comp hf]
  have hinj : ∀ j : Fin 2, Function.Injective fun i : ι => (i, j) := fun j a b h => by
    simpa using h
  have hH : Measurable fun p : (ι → X) × (ι → X) => f fun i => (p.1 i, p.2 i) :=
    hf.comp (measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  have h5 := lintegral_split μ (hinj 1) (F := fun (ω : ι × Fin 2 → X) i => ω (i, 0))
    (measurable_pi_iff.2 fun i => measurable_pi_apply _)
    (fun ω ω' h => by ext i; exact h _ (by simp)) (H := fun a b => f fun i => (a i, b i)) hH
  rw [h5]
  exact (measurePreserving_reindex μ (hinj 0)).lintegral_comp
    (Measurable.lintegral_prod_right' (f := fun p : (ι → X) × (ι → X) =>
      f fun i => (p.1 i, p.2 i)) hH)

end HausdorffMeasuresPlaneLine
