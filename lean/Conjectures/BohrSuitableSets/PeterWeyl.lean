import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UrysohnsLemma

/-!
# Finite-dimensional representations of compact groups

Mathlib has no Peter–Weyl theorem. This file proves the part of it that is needed
(`exists_finiteDimensional_ker_subset`): every neighborhood of `1` in a compact Hausdorff group
contains the kernel of a homomorphism to the group of invertible linear maps of a
finite-dimensional real vector space. The space is a finite sum of eigenspaces of a compact
self-adjoint operator on `L²` of the group which commutes with the left translations.
-/

universe u

open Set Filter Topology MeasureTheory Module
open scoped ENNReal InnerProductSpace Pointwise

namespace BohrSuitableSets

section Kernel

variable {X H : Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- The operator `h ↦ (x ↦ ⟪κ x, h⟫)`. -/
noncomputable def kernelOp (κ : C(X, H)) : H →L[ℝ] C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun h => ⟨fun x => ⟪κ x, h⟫_ℝ, by fun_prop⟩
      map_add' := fun a b => by ext x; simp [inner_add_right]
      map_smul' := fun c a => by ext x; simp [inner_smul_right] } ‖κ‖ fun h => by
    rw [ContinuousMap.norm_le _ (by positivity)]
    exact fun x => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (κ.norm_coe_le_norm x) (norm_nonneg _))

@[simp] theorem kernelOp_apply (κ : C(X, H)) (h : H) (x : X) : kernelOp κ h x = ⟪κ x, h⟫_ℝ := rfl

/-- The operator `kernelOp κ` is compact by the theorem of Arzelà and Ascoli. -/
theorem isCompactOperator_kernelOp (κ : C(X, H)) : IsCompactOperator (kernelOp κ) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (kernelOp κ).toLinearMap one_pos).2 ?_
  let e := ContinuousMap.equivBoundedOfCompact X ℝ
  have he : IsHomeomorph e :=
    (ContinuousMap.isometryEquivBoundedOfCompact X ℝ).toHomeomorph.isHomeomorph
  have hc : IsCompact (closure (e '' (kernelOp κ '' Metric.closedBall 0 1))) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) ‖κ‖)
      (isCompact_closedBall _ _) _ ?_ ?_
    · rintro _ x ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      rw [mem_closedBall_zero_iff] at hh ⊢
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (κ.norm_coe_le_norm x) hh
        (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _))
    · intro x U hU
      obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
      have := Metric.continuousAt_iff'.1 (κ.continuous.continuousAt (x := x)) ε hε
      filter_upwards [this] with y hy
      rintro ⟨_, _, ⟨h, hh, rfl⟩, rfl⟩
      rw [mem_closedBall_zero_iff] at hh
      refine hεU ?_
      change dist ⟪κ x, h⟫_ℝ ⟪κ y, h⟫_ℝ < ε
      rw [dist_comm, Real.dist_eq, ← inner_sub_left]
      refine (abs_real_inner_le_norm _ _).trans_lt (lt_of_le_of_lt ?_ hy)
      rw [dist_eq_norm]
      exact mul_le_of_le_one_right (norm_nonneg _) hh
  rw [he.isClosedMap.closure_image_eq_of_continuous he.continuous] at hc
  exact (he.isEmbedding.isCompact_iff).2 hc

end Kernel

section Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The range of a compact self-adjoint operator is in the closure of the span of the
eigenspaces for nonzero eigenvalues. For every `ε` finitely many of them suffice. -/
theorem exists_finset_eigenspaces {T : H →L[ℝ] H} (hT : IsCompactOperator T)
    (hs : T.IsSymmetric) (v : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset ℝ, (∀ μ ∈ t, μ ≠ 0) ∧
      ∃ w ∈ ⨆ μ ∈ t, End.eigenspace (T : End ℝ H) μ, ‖T v - w‖ < ε := by
  have hd : (⨆ μ, End.eigenspace (T : End ℝ H) μ).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff]
    exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT hs
  have hv : v ∈ closure ((⨆ μ, End.eigenspace (T : End ℝ H) μ : Submodule ℝ H) : Set H) := by
    rw [← Submodule.topologicalClosure_coe, hd]; trivial
  obtain ⟨u, hu, huv⟩ := Metric.mem_closure_iff.1
    (mem_closure_image T.continuous.continuousAt hv) ε hε
  obtain ⟨w, hw, rfl⟩ := hu
  obtain ⟨t, ht⟩ := (Submodule.mem_iSup_iff_exists_finset).1 hw
  refine ⟨t.erase 0, fun μ hμ => Finset.ne_of_mem_erase hμ, T w, ?_, by rwa [← dist_eq_norm]⟩
  have hle : (⨆ μ ∈ t, End.eigenspace (T : End ℝ H) μ) ≤
      (⨆ μ ∈ t.erase 0, End.eigenspace (T : End ℝ H) μ).comap (T : H →ₗ[ℝ] H) := by
    refine iSup₂_le fun μ hμ x hx => ?_
    rw [Submodule.mem_comap]
    rw [End.mem_eigenspace_iff] at hx
    by_cases h0 : μ = 0
    · rw [hx, h0, zero_smul]; exact Submodule.zero_mem _
    · rw [hx]
      exact Submodule.smul_mem _ _ ((le_iSup₂ (f := fun μ (_ : μ ∈ t.erase 0) =>
        End.eigenspace (T : End ℝ H) μ) μ (Finset.mem_erase.2 ⟨h0, hμ⟩))
        (End.mem_eigenspace_iff.2 hx))
  exact hle ht

/-- If the operator commutes with a linear action of `C`, then a finite sum of eigenspaces is a
representation. -/
theorem exists_rep_of_commute {C : Type*} [Group C] (L : C →* (H →ₗ[ℝ] H)) {T : H →L[ℝ] H}
    (hT : IsCompactOperator T) (hL : ∀ c x, T (L c x) = L c (T x)) (t : Finset ℝ)
    (ht : ∀ μ ∈ t, μ ≠ 0) :
    ∃ W : Submodule ℝ H, W = (⨆ μ ∈ t, End.eigenspace (T : End ℝ H) μ) ∧ FiniteDimensional ℝ W ∧
      ∃ π : C →* (W →ₗ[ℝ] W), ∀ c w, (π c w : H) = L c w := by
  refine ⟨_, rfl, ?_, ?_⟩
  · have (μ : t) : FiniteDimensional ℝ (End.eigenspace (T : End ℝ H) (μ : ℝ)) :=
      ContinuousLinearMap.finite_dimensional_eigenspace hT _ (ht _ μ.2)
    rw [iSup_subtype']
    infer_instance
  · set W := ⨆ μ ∈ t, End.eigenspace (T : End ℝ H) μ with hW
    have hinv (c : C) : W ≤ W.comap (L c) := by
      refine iSup₂_le fun μ hμ x hx => ?_
      refine (le_iSup₂ (f := fun μ (_ : μ ∈ t) => End.eigenspace (T : End ℝ H) μ) μ hμ) ?_
      rw [End.mem_eigenspace_iff] at hx ⊢
      exact (hL c x).trans ((congrArg (L c) hx).trans (map_smul _ _ _))
    refine ⟨⟨⟨fun c => (L c).restrict fun x hx => hinv c hx, ?_⟩, ?_⟩, fun c w => rfl⟩
    · ext w; simp
    · intro a b; ext w; simp

/-- If the compact operator `A` commutes with an isometric action, then so does `A* A`. -/
theorem exists_symmetric_of_commute {C : Type*} [Group C] (L : C →* (H →ₗ[ℝ] H))
    (hL : ∀ c a b, ⟪L c a, L c b⟫_ℝ = ⟪a, b⟫_ℝ) {A : H →L[ℝ] H} (hA : IsCompactOperator A)
    (hAL : ∀ c x, A (L c x) = L c (A x)) :
    ∃ T : H →L[ℝ] H, IsCompactOperator T ∧ T.IsSymmetric ∧
      (∀ p q, ⟪T p, q⟫_ℝ = ⟪A p, A q⟫_ℝ) ∧ ∀ c x, T (L c x) = L c (T x) := by
  have hLa (c : C) (a b : H) : ⟪L c a, b⟫_ℝ = ⟪a, L c⁻¹ b⟫_ℝ := by
    rw [← hL c a, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]
  have hTi (p q : H) : ⟪(A.adjoint ∘L A) p, q⟫_ℝ = ⟪A p, A q⟫_ℝ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  refine ⟨A.adjoint ∘L A, hA.clm_comp A.adjoint, fun p q => ?_, hTi, fun c p => ?_⟩
  · exact (hTi p q).trans ((real_inner_comm _ _).trans ((hTi q p).symm.trans
      (real_inner_comm _ _)))
  · refine ext_inner_right ℝ fun q => ?_
    rw [hTi, hAL, hLa, hLa, hTi, hAL]

/-- Let `L` be an isometric action of `C` which commutes with the compact operator `A`, and let
`A v ≠ 0`. There is a finite-dimensional subrepresentation such that no element which acts
trivially on it can move `A v` to an orthogonal vector. -/
theorem exists_rep_of_orthogonal {C : Type*} [Group C] (L : C →* (H →ₗ[ℝ] H))
    (hL : ∀ c a b, ⟪L c a, L c b⟫_ℝ = ⟪a, b⟫_ℝ) {A : H →L[ℝ] H} (hA : IsCompactOperator A)
    (hAL : ∀ c x, A (L c x) = L c (A x)) (v : H) (hv : A v ≠ 0) :
    ∃ (W : Submodule ℝ H) (_ : FiniteDimensional ℝ W) (π : C →* (W →ₗ[ℝ] W)),
      ∀ c, π c = 1 → ⟪L c (A v), A v⟫_ℝ ≠ 0 := by
  have hLn (c : C) (a : H) : ‖L c a‖ = ‖a‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, hL,
      real_inner_self_eq_norm_sq]
  have ha0 : 0 < ‖A v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
  have hv1 : 0 < 2 * (‖v‖ + 1) := by positivity
  obtain ⟨T, hTc, hTs, hTi, hTt⟩ := exists_symmetric_of_commute L hL hA hAL
  obtain ⟨t, ht, w, hw, hwε⟩ := exists_finset_eigenspaces hTc hTs v (div_pos ha0 hv1)
  obtain ⟨W, hW, hfd, π, hπ⟩ := exists_rep_of_commute L hTc hTt t ht
  refine ⟨W, hfd, π, fun c hc h0 => ?_⟩
  have hwW : w ∈ W := by rw [hW]; exact hw
  have hcw : L c w = w := by
    have := hπ c ⟨w, hwW⟩
    rw [hc] at this
    exact this.symm
  have h1 : ⟪L c (T v) - T v, v⟫_ℝ = - ‖A v‖ ^ 2 := by
    rw [inner_sub_left, ← hTt, hTi, hTi, hAL, h0, real_inner_self_eq_norm_sq, zero_sub]
  have h2 : ‖L c (T v) - T v‖ ≤ 2 * ‖T v - w‖ := by
    have : L c (T v) - T v = L c (T v - w) - (T v - w) := by
      rw [map_sub, hcw]; abel
    rw [this, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hLn c _).le le_rfl)
  have h3 := abs_real_inner_le_norm (L c (T v) - T v) v
  rw [h1, abs_neg, abs_of_pos ha0] at h3
  rw [lt_div_iff₀ hv1] at hwε
  have h4 := mul_le_mul_of_nonneg_right h2 (norm_nonneg v)
  have h5 := norm_nonneg (T v - w)
  linarith

end Spectral

section Group

variable {C : Type u} [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
  [MeasurableSpace C] [BorelSpace C]

/-- The Hilbert space `L²(C)` for Haar measure. -/
abbrev HaarL2 (C : Type u) [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
    [MeasurableSpace C] [BorelSpace C] : Type u :=
  Lp ℝ 2 (Measure.haar : Measure C)

/-- Continuous functions as elements of `L²(C)`. -/
noncomputable abbrev incl : C(C, ℝ) →L[ℝ] HaarL2 C := ContinuousMap.toLp 2 Measure.haar ℝ

/-- The left translation `h ↦ (y ↦ h (c⁻¹ y))`, as an isometry of `L²(C)`. -/
noncomputable def transIso (c : C) : HaarL2 C →ₗᵢ[ℝ] HaarL2 C :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun y => c⁻¹ * y) (measurePreserving_mul_left _ c⁻¹)

theorem transIso_incl (c : C) (g : C(C, ℝ)) :
    transIso c (incl g) = incl (g.comp ⟨fun y => c⁻¹ * y, by fun_prop⟩) := by
  have hm := measurePreserving_mul_left (Measure.haar : Measure C) c⁻¹
  have h1 : transIso c (incl g) =ᵐ[Measure.haar] (incl g : C → ℝ) ∘ fun y => c⁻¹ * y :=
    Lp.coeFn_compMeasurePreserving (incl g) hm
  have h0 : (incl g : C → ℝ) =ᵐ[Measure.haar] g := ContinuousMap.coeFn_toLp _ g
  have h2 : (incl g : C → ℝ) ∘ (fun y => c⁻¹ * y) =ᵐ[Measure.haar] g ∘ fun y => c⁻¹ * y :=
    hm.quasiMeasurePreserving.ae_eq_comp h0
  have h3 : (incl (g.comp ⟨fun y => c⁻¹ * y, by fun_prop⟩) : C → ℝ) =ᵐ[Measure.haar]
      g ∘ fun y => c⁻¹ * y := ContinuousMap.coeFn_toLp _ _
  exact Lp.ext ((h1.trans h2).trans h3.symm)

/-- The left regular representation on `L²(C)`. -/
noncomputable def trans : C →* (HaarL2 C →ₗ[ℝ] HaarL2 C) where
  toFun c := (transIso c).toLinearMap
  map_one' := by
    ext1 h
    change Lp.compMeasurePreserving _ _ h = h
    simp only [inv_one, one_mul]
    exact Lp.compMeasurePreserving_id_apply h
  map_mul' a b := by
    ext1 h
    change Lp.compMeasurePreserving _ _ h =
      Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ h)
    rw [← Lp.compMeasurePreserving_comp_apply]
    congr 1
    simp [Function.comp_def, mul_assoc]

theorem inner_trans (c : C) (a b : HaarL2 C) : ⟪trans c a, trans c b⟫_ℝ = ⟪a, b⟫_ℝ :=
  (transIso c).inner_map_map a b

theorem inner_trans_left (c : C) (a b : HaarL2 C) :
    ⟪trans c a, b⟫_ℝ = ⟪a, trans c⁻¹ b⟫_ℝ := by
  rw [← inner_trans c a, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_apply]

/-- The translates `x ↦ (y ↦ f (x⁻¹ y))` of a continuous function, as elements of `L²(C)`. -/
noncomputable def orbitMap (f : C(C, ℝ)) : C(C, HaarL2 C) where
  toFun x := incl (f.comp ⟨fun y => x⁻¹ * y, by fun_prop⟩)
  continuous_toFun := by
    have := (ContinuousMap.curry (⟨fun p : C × C => f (p.1⁻¹ * p.2), by fun_prop⟩)).continuous
    exact (incl (C := C)).continuous.comp this

theorem trans_orbitMap (f : C(C, ℝ)) (c x : C) :
    trans c (orbitMap f x) = orbitMap f (c * x) := by
  refine (transIso_incl c _).trans ?_
  change incl _ = incl _
  congr 1
  ext y
  simp [mul_assoc]

/-- Convolution with `f`, as an operator on `L²(C)`. -/
noncomputable def convOp (f : C(C, ℝ)) : HaarL2 C →L[ℝ] HaarL2 C :=
  incl ∘L kernelOp (orbitMap f)

theorem convOp_trans (f : C(C, ℝ)) (c : C) (h : HaarL2 C) :
    convOp f (trans c h) = trans c (convOp f h) := by
  refine Eq.trans ?_ (transIso_incl c _).symm
  change incl _ = incl _
  congr 1
  ext x
  change ⟪orbitMap f x, trans c h⟫_ℝ = ⟪orbitMap f (c⁻¹ * x), h⟫_ℝ
  rw [real_inner_comm, inner_trans_left, real_inner_comm, trans_orbitMap]

theorem inner_incl_eq_zero {g h : C(C, ℝ)} (H : ∀ x, h x * g x = 0) :
    ⟪incl g, incl h⟫_ℝ = 0 := by
  rw [ContinuousMap.inner_toLp]
  exact integral_eq_zero_of_ae (Eventually.of_forall fun y => by simpa using H y)

theorem incl_ne_zero {g : C(C, ℝ)} (hg : g ≠ 0) : incl g ≠ 0 := fun h =>
  hg ((ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (Measure.haar : Measure C))
    (h.trans (map_zero _).symm))

/-- There are continuous functions `f` and `g ≠ 0` such that `g` is the convolution of `f` with
itself and the supports of `g` and of its translates by elements outside `V` are disjoint. -/
theorem exists_bump [T2Space C] {V : Set C} (hV : V ∈ 𝓝 1) :
    ∃ f g : C(C, ℝ), g ≠ 0 ∧ convOp f (incl f) = incl g ∧
      ∀ c ∉ V, ∀ x, g x * g (c⁻¹ * x) = 0 := by
  obtain ⟨V₁, hV₁, hV₁V⟩ := exists_nhds_split_inv hV
  obtain ⟨V₂, hV₂, hV₂V⟩ := exists_nhds_split_inv hV₁
  obtain ⟨U, hUV, hU, h1U⟩ := mem_nhds_iff.1 hV₂
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
    (isClosed_singleton (x := (1 : C))) (by simpa using h1U)
  have hfU {y : C} (hy : f y ≠ 0) : y ∈ V₂ := hUV (by_contra fun h => hy (hf0 h))
  have hgx (x : C) (hx : kernelOp (orbitMap f) (incl f) x ≠ 0) : x ∈ V₁ := by
    by_contra hx'
    refine hx (inner_incl_eq_zero fun y => ?_)
    by_contra hy
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hy
    have := hV₂V y (hfU h1) (x⁻¹ * y) (hfU h2)
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_inv_cancel_left] at this
    exact hx' this
  refine ⟨f, kernelOp (orbitMap f) (incl f), fun h => ?_, rfl, fun c hc x => ?_⟩
  · have h1 : kernelOp (orbitMap f) (incl f) 1 = ⟪incl f, incl f⟫_ℝ := by
      have : orbitMap f 1 = incl f := by
        change incl _ = incl _
        congr 1
        ext y; simp
      rw [kernelOp_apply, this]
    rw [h] at h1
    refine incl_ne_zero (fun h0 => ?_) (inner_self_eq_zero.1 h1.symm)
    have := hf1 (mem_singleton (1 : C))
    simp [h0] at this
  · by_contra hy
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hy
    have := hV₁V x (hgx x h1) (c⁻¹ * x) (hgx _ h2)
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_inv_cancel_left] at this
    exact hc this

/-- Every neighborhood of `1` in a compact Hausdorff group contains the kernel of a
finite-dimensional real representation. -/
theorem exists_finiteDimensional_ker_subset [T2Space C] {V : Set C} (hV : V ∈ 𝓝 1) :
    ∃ (W : Submodule ℝ (HaarL2 C)) (_ : FiniteDimensional ℝ W) (π : C →* (W →ₗ[ℝ] W)),
      ∀ c, π c = 1 → c ∈ V := by
  obtain ⟨f, g, hg, hfg, hgV⟩ := exists_bump hV
  obtain ⟨W, hfd, π, hπ⟩ := exists_rep_of_orthogonal trans inner_trans
    ((isCompactOperator_kernelOp (orbitMap f)).clm_comp incl : IsCompactOperator (convOp f))
    (convOp_trans f) (incl f) (hfg ▸ incl_ne_zero hg)
  refine ⟨W, hfd, π, fun c hc => by_contra fun hcV => hπ c hc ?_⟩
  rw [hfg]
  have : trans c (incl g) = incl (g.comp ⟨fun y => c⁻¹ * y, by fun_prop⟩) := transIso_incl c g
  rw [this]
  exact inner_incl_eq_zero fun x => hgV c hcV x

end Group

end BohrSuitableSets
