import Conjectures.PlaneRigidity.OAI.MeasureTheory.CompactFactors.Stationary

/-!
# Stationary laws on label arrays

For a countable abelian group `V` the arrays `V → [0,1]` form a compact metrizable space. We
construct laws on it from positive normalized functionals. An array of averages over an abelian
group of symmetries gives an invariant law, and finite multisets with dense admissible subsets give
a stationary law with the same density.
-/

noncomputable section

open Filter Topology MeasureTheory
open scoped BoundedContinuousFunction
open OAI.PlaneFiveColor.InvariantMean

namespace BukhRate

section Riesz

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X]

/-- A positive normalized functional on the continuous functions is a probability measure. -/
theorem exists_measure (Λ : C(X, ℝ) → ℝ) (hadd : ∀ f g, Λ (f + g) = Λ f + Λ g)
    (hsmul : ∀ (c : ℝ) f, Λ (c • f) = c * Λ f) (hpos : ∀ f, (∀ x, 0 ≤ f x) → 0 ≤ Λ f)
    (hone : Λ (ContinuousMap.const X 1) = 1) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ.Regular ∧ ∀ f : C(X, ℝ), ∫ x, f x ∂μ = Λ f := by
  let F : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun f => Λ f.toContinuousMap
      map_add' := fun f g => hadd f.toContinuousMap g.toContinuousMap
      map_smul' := fun c f => hsmul c f.toContinuousMap
      monotone' := fun f g h => by
        have h1 := hpos (g.toContinuousMap - f.toContinuousMap) fun x => sub_nonneg.mpr (h x)
        have h2 : Λ (g.toContinuousMap - f.toContinuousMap) =
            Λ g.toContinuousMap - Λ f.toContinuousMap := by
          rw [sub_eq_add_neg, hadd, ← neg_one_smul ℝ f.toContinuousMap, hsmul]; ring
        change Λ f.toContinuousMap ≤ Λ g.toContinuousMap
        linarith }
  have hint (f : C(X, ℝ)) : ∫ x, f x ∂RealRMK.rieszMeasure F = Λ f :=
    RealRMK.integral_rieszMeasure F (CompactlySupportedContinuousMap.continuousMapEquiv f)
  refine ⟨RealRMK.rieszMeasure F, ⟨?_⟩, inferInstance, hint⟩
  have he := hint (ContinuousMap.const X 1)
  rw [hone] at he
  change (∫ _ : X, (1 : ℝ) ∂RealRMK.rieszMeasure F) = 1 at he
  simp only [integral_const, smul_eq_mul, mul_one] at he
  exact (ENNReal.toReal_eq_one_iff _).mp he

/-- A homeomorphism that preserves the integrals of continuous functions preserves the measure. -/
theorem preserving_of_integral (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] (s : X ≃ₜ X)
    (h : ∀ f : C(X, ℝ), ∫ x, f (s x) ∂μ = ∫ x, f x ∂μ) : MeasurePreserving s μ μ := by
  refine ⟨s.continuous.measurable, ?_⟩
  have : (Measure.map s μ).Regular := Measure.Regular.map s
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  change (∫ x, f.toContinuousMap x ∂μ.map s) = ∫ x, f.toContinuousMap x ∂μ
  rw [integral_map s.continuous.measurable.aemeasurable
    f.continuous.measurable.aestronglyMeasurable]
  exact h f.toContinuousMap

end Riesz

section Mean

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]

/-- A bounded function on a discrete space. -/
def bdd (f : G → ℝ) (C : ℝ) (h : ∀ g, |f g| ≤ C) : G →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup f continuous_of_discreteTopology C h

omit [AddCommGroup G] in
@[simp] theorem bdd_apply (f : G → ℝ) (C : ℝ) (h : ∀ g, |f g| ≤ C) (g : G) : bdd f C h g = f g := rfl

/-- On an infinite group the mean of a nonnegative function with finite support is zero. -/
theorem mean_eq_zero_of_finite [Infinite G] (f : G →ᵇ ℝ) (h0 : ∀ g, 0 ≤ f g)
    (hf : {g | f g ≠ 0}.Finite) : mean f = 0 := by
  have key : ∀ (n : ℕ) (C : ℝ) (f : G →ᵇ ℝ), (∀ g, 0 ≤ f g) → (∀ g, f g ≤ C) →
      {g | f g ≠ 0}.Finite → mean f ≤ C / 2 ^ n := by
    intro n
    induction n with
    | zero =>
      intro C f _ hC _
      have h1 := mean_nonneg (BoundedContinuousFunction.const G C - f)
        fun g => sub_nonneg.mpr (hC g)
      have h2 : mean (BoundedContinuousFunction.const G C) =
          mean (BoundedContinuousFunction.const G C - f) + mean f := by
        rw [← mean_add, sub_add_cancel]
      rw [mean_const] at h2
      simp only [pow_zero, div_one]
      linarith
    | succ n ih =>
      intro C f h0 hC hf
      obtain ⟨g, hg⟩ : ∃ g, g ∉ (Set.image2 (fun a b => a - b) {g | f g ≠ 0} {g | f g ≠ 0}) :=
        (hf.image2 _ hf).infinite_compl.nonempty
      have hd (x : G) : f x = 0 ∨ f (x + g) = 0 := by
        by_contra! hx
        exact hg ⟨x + g, hx.2, x, hx.1, by simp⟩
      have hC0 : 0 ≤ C := (h0 0).trans (hC 0)
      have h1 := ih (C / 2) ((1 / 2 : ℝ) • (f + shift g f))
        (fun x => by
          change 0 ≤ (1 / 2 : ℝ) * (f x + f (x + g))
          have := h0 x; have := h0 (x + g); positivity)
        (fun x => by
          change (1 / 2 : ℝ) * (f x + f (x + g)) ≤ C / 2
          rcases hd x with h | h <;> rw [h]
          · linarith [hC (x + g)]
          · linarith [hC x])
        ((hf.union (hf.preimage (add_left_injective g).injOn)).subset fun x hx => by
          by_contra hn
          simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or, not_not] at hn
          apply hx
          change (1 / 2 : ℝ) * (f x + f (x + g)) = 0
          rw [hn.1, hn.2]; ring)
      rw [mean_smul, mean_add, mean_shift] at h1
      calc mean f = 1 / 2 * (mean f + mean f) := by ring
        _ ≤ C / 2 / 2 ^ n := h1
        _ = C / 2 ^ (n + 1) := by rw [pow_succ]; field_simp
  apply le_antisymm _ (mean_nonneg f h0)
  have hlim : Tendsto (fun n : ℕ => ‖f‖ / 2 ^ n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).const_mul ‖f‖
  exact ge_of_tendsto' hlim fun n => key n ‖f‖ f h0
    (fun g => (le_abs_self _).trans (f.norm_coe_le_norm g)) hf

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X]

omit [T2Space X] [BorelSpace X] in
theorem abs_integral_le (μ : Measure X) [IsProbabilityMeasure μ] (f : C(X, ℝ)) (s : X → X) :
    |∫ x, f (s x) ∂μ| ≤ ‖f‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f (s x))
    (.of_forall fun x => f.norm_coe_le_norm (s x))
  simpa using h

/-- Averaging a law over an abelian group of homeomorphisms. -/
theorem exists_average (μ : Measure X) [IsProbabilityMeasure μ] (r : G → X ≃ₜ X)
    (hr : ∀ a b x, r a (r b x) = r (a + b) x) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ (∀ g, MeasurePreserving (r g) ν ν) ∧ ν.Regular ∧
      ∀ f : C(X, ℝ), ∫ x, f x ∂ν =
        mean (bdd (fun g => ∫ x, f (r g x) ∂μ) ‖f‖ fun g => abs_integral_le μ f (r g)) := by
  have hint (f : C(X, ℝ)) (g : G) : Integrable (fun x => f (r g x)) μ :=
    (f.continuous.comp (r g).continuous).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  obtain ⟨ν, h1, h2, h3⟩ := exists_measure
    (fun f : C(X, ℝ) =>
      mean (bdd (fun g => ∫ x, f (r g x) ∂μ) ‖f‖ fun g => abs_integral_le μ f (r g)))
    (fun f g => by
      rw [← mean_add]
      congr 1
      ext a
      exact integral_add (hint f a) (hint g a))
    (fun c f => by
      rw [← mean_smul]
      congr 1
      ext a
      exact integral_const_mul c _)
    (fun f hf => mean_nonneg _ fun g => integral_nonneg fun x => hf _)
    (by
      refine Eq.trans (congrArg mean ?_) (mean_const (G := G) 1)
      ext a
      simp)
  refine ⟨ν, h1, fun g => preserving_of_integral ν (r g) fun f => ?_, h2, h3⟩
  have h4 := h3 (f.comp ⟨r g, (r g).continuous⟩)
  have h5 : bdd (fun a => ∫ x, (f.comp ⟨r g, (r g).continuous⟩) (r a x) ∂μ)
      ‖f.comp ⟨r g, (r g).continuous⟩‖ (fun a => abs_integral_le μ _ (r a)) =
      shift g (bdd (fun a => ∫ x, f (r a x) ∂μ) ‖f‖ fun a => abs_integral_le μ f (r a)) := by
    ext a
    change ∫ x, f (r g (r a x)) ∂μ = ∫ x, f (r (a + g) x) ∂μ
    simp only [hr, add_comm g a]
  rw [h5, mean_shift, ← h3 f] at h4
  exact h4

end Mean

/-- Label arrays. -/
abbrev Arr (V : Type*) := V → Set.Icc (0 : ℝ) 1

section Arrays

variable {V : Type*} [AddCommGroup V] [Countable V]

/-- Translation of arrays. -/
def move (w : V) : Arr V ≃ₜ Arr V :=
  Homeomorph.piCongrLeft (Y := fun _ => Set.Icc (0 : ℝ) 1) (Equiv.subRight w)

omit [Countable V] in
@[simp] theorem move_apply (w v : V) (ω : Arr V) : move w ω v = ω (v + w) := by
  have h : v = Equiv.subRight w (v + w) := by simp
  conv_lhs => rw [h]
  exact Equiv.piCongrLeft_apply_apply (fun _ => Set.Icc (0 : ℝ) 1) (Equiv.subRight w) ω (v + w)

omit [Countable V] in
theorem move_add (a b : V) (ω : Arr V) : move a (move b ω) = move (a + b) ω := by
  funext v
  simp [add_assoc]

omit [Countable V] in
theorem move_zero (ω : Arr V) : move 0 ω = ω := by
  funext v
  simp

/-- A label as a continuous real function on arrays. -/
def label (v : V) : C(Arr V, ℝ) := ⟨fun ω => ω v, continuous_subtype_val.comp (continuous_apply v)⟩

omit [Countable V] [AddCommGroup V] in
@[simp] theorem label_apply (v : V) (ω : Arr V) : label v ω = ω v := rfl

/-- A translation invariant probability law on arrays. -/
structure Stationary (μ : Measure (Arr V)) : Prop where
  prob : IsProbabilityMeasure μ
  move : ∀ w, MeasurePreserving (move w) μ μ

/-- The correlation of two labels. -/
def corr (μ : Measure (Arr V)) (v : V) : ℝ := ∫ ω, (ω 0 * ω v : ℝ) ∂μ

/-- The mean squared difference of two labels. -/
def diff (μ : Measure (Arr V)) (v : V) : ℝ := ∫ ω, ((ω v : ℝ) - ω 0) ^ 2 ∂μ

/-- The mean label. -/
def level (μ : Measure (Arr V)) : ℝ := ∫ ω, (ω 0 : ℝ) ∂μ

omit [Countable V] in
theorem corr_nonneg (μ : Measure (Arr V)) (v : V) : 0 ≤ corr μ v :=
  integral_nonneg fun ω => mul_nonneg (ω 0).2.1 (ω v).2.1

omit [Countable V] in
theorem corr_le_one (μ : Measure (Arr V)) [IsProbabilityMeasure μ] (v : V) : corr μ v ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
    (f := fun ω : Arr V => (ω 0 * ω v : ℝ)) (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (mul_nonneg (ω 0).2.1 (ω v).2.1)]
      exact (mul_le_of_le_one_left (ω v).2.1 (ω 0).2.2).trans (ω v).2.2)
  rw [probReal_univ, mul_one] at h
  exact (le_abs_self _).trans h

end Arrays

section Limit

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]

/-- The averages used to define the mean are averages over finite families. -/
theorem cube_eq_average (L : List V) (n : ℕ) :
    ∃ (m : ℕ) (_ : 0 < m) (q : Fin m → V), ∀ (f : V →ᵇ ℝ) (x : V),
      cube L n f x = (m : ℝ)⁻¹ * ∑ i, f (x + q i) := by
  induction L with
  | nil => exact ⟨1, one_pos, fun _ => 0, fun f x => by simp [cube]⟩
  | cons g L ih =>
    obtain ⟨m, hm, q, hq⟩ := ih
    refine ⟨(n + 1) * m, by positivity,
      fun i => ((finProdFinEquiv.symm i).1 : ℕ) • g + q (finProdFinEquiv.symm i).2, fun f x => ?_⟩
    rw [cube, single_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, hq, ← Finset.mul_sum, ← add_assoc]
    rw [Finset.sum_range (fun k => ∑ i, f (x + k • g + q i)), ← mul_assoc]
    push_cast
    rw [mul_inv]

/-- A continuous function along the orbit of an array. -/
def orb (f : C(Arr V, ℝ)) (η : Arr V) : V →ᵇ ℝ := bdd (fun v => f (move v η)) ‖f‖
  fun v => f.norm_coe_le_norm (move v η)

theorem norm_orb_le (f : C(Arr V, ℝ)) (η : Arr V) : ‖orb f η‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun v => f.norm_coe_le_norm (move v η)

omit [TopologicalSpace V] [DiscreteTopology V] in
theorem exists_ultralimit (u : Finset V × ℕ → ℝ) (C : ℝ) (h : ∀ i, |u i| ≤ C) :
    ∃ r : ℝ, Tendsto u (averagingUF V : Filter _) (𝓝 r) := by
  have hb : (Ultrafilter.map u (averagingUF V) : Filter ℝ) ≤ 𝓟 (Set.Icc (-C) C) := by
    rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
    exact Filter.Eventually.of_forall fun i => abs_le.mp (h i)
  obtain ⟨r, _, hr⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc _ hb
  exact ⟨r, hr⟩

theorem abs_approx_orb_le (f : C(Arr V, ℝ)) (η : Finset V × ℕ → Arr V) (i : Finset V × ℕ) :
    |approx i (orb f (η i))| ≤ ‖f‖ :=
  (approx_norm_le i _).trans (norm_orb_le f _)

variable [Countable V]

/-- Averages of a net of arrays over growing boxes converge to a stationary law. -/
theorem exists_limit_law (η : Finset V × ℕ → Arr V) :
    ∃ μ : Measure (Arr V), Stationary μ ∧ ∀ f : C(Arr V, ℝ),
      Tendsto (fun i => approx i (orb f (η i))) (averagingUF V : Filter _) (𝓝 (∫ ω, f ω ∂μ)) := by
  choose Λ hΛ using fun f : C(Arr V, ℝ) =>
    exists_ultralimit (fun i => approx i (orb f (η i))) ‖f‖ (abs_approx_orb_le f η)
  obtain ⟨μ, h1, h2, h3⟩ := exists_measure Λ
    (fun f g => tendsto_nhds_unique (hΛ (f + g)) (((hΛ f).add (hΛ g)).congr fun i => by
      have h : orb (f + g) (η i) = orb f (η i) + orb g (η i) := by ext; rfl
      rw [h, approx, approx, approx, cube_add]
      rfl))
    (fun c f => tendsto_nhds_unique (hΛ (c • f)) (((hΛ f).const_mul c).congr fun i => by
      have h : orb (c • f) (η i) = c • orb f (η i) := by ext; rfl
      rw [h, approx, approx, cube_smul]
      rfl))
    (fun f hf => ge_of_tendsto' (hΛ f) fun i => cube_nonneg _ _ _ (fun v => hf _) _)
    (tendsto_nhds_unique (hΛ _) (tendsto_const_nhds.congr fun i => by
      have h : orb (ContinuousMap.const _ 1) (η i) = BoundedContinuousFunction.const V (1 : ℝ) := by
        ext; rfl
      rw [h, approx, cube_const]
      rfl))
  refine ⟨μ, ⟨h1, fun w => preserving_of_integral μ (move w) fun f => ?_⟩, fun f => by
    rw [h3 f]; exact hΛ f⟩
  have h4 := h3 (f.comp ⟨move w, (move w).continuous⟩)
  have h5 : ∫ ω, f (move w ω) ∂μ = Λ (f.comp ⟨move w, (move w).continuous⟩) := h4
  rw [h5, h3 f, ← sub_eq_zero]
  refine tendsto_nhds_unique ((hΛ _).sub (hΛ f)) ?_
  have hlim : Tendsto (fun i : Finset V × ℕ => 2 * ‖f‖ / (i.2 + 1 : ℕ))
      (averagingUF V : Filter _) (𝓝 0) := by
    have h6 : Tendsto (fun n : ℕ => 2 * ‖f‖ / (n + 1 : ℕ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (2 * ‖f‖)).comp (tendsto_add_atTop_nat 1)
    refine (h6.comp ?_).mono_left averagingUF_le
    rw [← Filter.prod_atTop_atTop_eq]
    exact Filter.tendsto_snd
  have hev : ∀ᶠ i : Finset V × ℕ in (averagingUF V : Filter _), w ∈ i.1 := by
    refine averagingUF_le ?_
    filter_upwards [Filter.eventually_ge_atTop (({w} : Finset V), 0)] with i hi
    exact hi.1 (Finset.mem_singleton_self w)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hev] with i hi
  have h7 : orb (f.comp ⟨move w, (move w).continuous⟩) (η i) = shift w (orb f (η i)) := by
    ext v
    change f (move w (move v (η i))) = f (move (v + w) (η i))
    rw [move_add, add_comm]
  have h8 : approx i (orb (f.comp ⟨move w, (move w).continuous⟩) (η i)) - approx i (orb f (η i)) =
      cube i.1.toList i.2 (shift w (orb f (η i)) - orb f (η i)) 0 := by
    rw [h7, approx, approx, cube_sub]
    rfl
  rw [h8]
  calc _ ≤ ‖cube i.1.toList i.2 (shift w (orb f (η i)) - orb f (η i))‖ :=
        BoundedContinuousFunction.norm_coe_le_norm _ _
    _ ≤ 2 * ‖orb f (η i)‖ / (i.2 + 1 : ℕ) :=
        cube_coboundary_norm _ w (Finset.mem_toList.mpr hi) _ _
    _ ≤ _ := by gcongr; exact norm_orb_le f _

end Limit

/-- If every finite family of points has a subfamily of density at least `a` inside a set which
contains no two points differing by an element of `Z`, then some stationary law has mean label at
least `a` and vanishing correlations on `Z`. -/
theorem exists_stationary {V : Type*} [AddCommGroup V] [Countable V] (Z : Set V) (a : ℝ)
    (h : ∀ (m : ℕ) (q : Fin m → V), ∃ S : Set V, (∀ x ∈ S, ∀ v ∈ Z, x + v ∉ S) ∧
      a * m ≤ {i | q i ∈ S}.ncard) :
    ∃ μ : Measure (Arr V), Stationary μ ∧ a ≤ level μ ∧ ∀ v ∈ Z, corr μ v = 0 := by
  classical
  let _ : TopologicalSpace V := ⊥
  have : DiscreteTopology V := ⟨rfl⟩
  choose m hm q hq using fun i : Finset V × ℕ => cube_eq_average i.1.toList i.2
  choose S hS hd using fun i => h (m i) (q i)
  let η : Finset V × ℕ → Arr V := fun i v =>
    ⟨(S i).indicator (fun _ => 1) v, by by_cases hv : v ∈ S i <;> simp [hv]⟩
  obtain ⟨μ, h1, h2⟩ := exists_limit_law η
  refine ⟨μ, h1, ?_, fun v hv => ?_⟩
  · refine ge_of_tendsto' (h2 (label 0)) fun i => ?_
    rw [approx, hq]
    have h3 : ∑ j, orb (label 0) (η i) (0 + q i j) = ({j | q i j ∈ S i}.ncard : ℝ) := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      change (((move (0 + q i j) (η i)) 0 : Set.Icc (0 : ℝ) 1) : ℝ) = _
      simp [η, Set.indicator_apply]
    rw [h3, ← div_eq_inv_mul, le_div_iff₀ (by exact_mod_cast hm i)]
    exact hd i
  · refine tendsto_nhds_unique (h2 (label 0 * label v)) (tendsto_const_nhds.congr fun i => ?_)
    have h3 : orb (label 0 * label v) (η i) = 0 := by
      ext x
      change (((move x (η i)) 0 : Set.Icc (0 : ℝ) 1) : ℝ) * ((move x (η i)) v : Set.Icc (0 : ℝ) 1) = 0
      by_cases hx : x ∈ S i
      · have := hS i x hx v hv
        simp [η, add_comm v x, this]
      · simp [η, hx]
    rw [h3, approx, hq]
    simp

end BukhRate
