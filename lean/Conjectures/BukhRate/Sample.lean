import Conjectures.BukhRate.Iterate
import Conjectures.PlaneRigidity.OAI.Geometry.PlaneColoring.BorelTransfer

/-!
# The stationary random field on Euclidean space

A stationary law on the points with coordinates in the field that is continuous along all axes
extends to a jointly measurable random field on `ℝᵈ`. Its autocorrelation is continuous and
vanishes at every displacement whose length is forbidden.
-/

noncomputable section

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace BukhRate

/-- A measurable random field with values in the unit interval, constant mean `a` and
autocorrelation `φ`. -/
structure IsField {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (X : Eu d → Ω → ℝ)
    (φ : Eu d → ℝ) (a : ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  meas : Measurable fun p : Eu d × Ω => X p.1 p.2
  nonneg : ∀ x ω, 0 ≤ X x ω
  le_one : ∀ x ω, X x ω ≤ 1
  cov : ∀ x y, ∫ ω, X x ω * X y ω ∂ν = φ (y - x)
  cont : Continuous φ
  mean : ∀ x, ∫ ω, X x ω ∂ν = a

namespace PlaneField

variable {P : PlaneField} {d : ℕ}

theorem dense_F : Dense (P.F : Set ℝ) := by
  refine Rat.denseRange_cast.mono ?_
  rintro _ ⟨q, rfl⟩
  exact SubfieldClass.ratCast_mem P.F q

/-- The points without zero coordinates are dense. -/
theorem dense_pt : Dense {x : Eu d | ∃ v : P.Pts d, (∀ i, v i ≠ 0) ∧ pt v = x} := by
  have h1 : Dense (Set.pi Set.univ fun _ : Fin d => (P.F : Set ℝ) \ {0}) :=
    dense_pi _ fun _ _ => (dense_F (P := P)).sdiff_singleton 0
  have h2 := (WithLp.toLp_surjective 2 : Function.Surjective
    (WithLp.toLp 2 : (Fin d → ℝ) → Eu d)).denseRange.dense_image (PiLp.continuous_toLp 2 _) h1
  refine h2.mono ?_
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨fun i => (⟨y i, (hy i trivial).1⟩ : P.F), fun i h => (hy i trivial).2 ?_, rfl⟩
  exact congrArg (fun t : P.F => (t : ℝ)) h

theorem dense_range_pt : Dense (Set.range (pt : P.Pts d → Eu d)) :=
  (dense_pt (P := P)).mono fun _ h => ⟨h.choose, h.choose_spec.2⟩

/-- Rescaling a point to a prescribed length in the field. -/
theorem exists_scaled (v : P.Pts d) {r : ℝ} (hr : r ∈ P.F) :
    ∃ w : P.Pts d, pt w = (r / ‖pt v‖) • pt v ∧ ∀ i, r / ‖pt v‖ ≠ 0 → v i ≠ 0 → w i ≠ 0 := by
  have hn : ‖pt v‖ ∈ P.F := by
    rw [EuclideanSpace.norm_eq]
    refine P.sqrt_mem_F (sum_mem fun i _ => ?_)
    rw [Real.norm_eq_abs, sq_abs]
    exact pow_mem (v i).2 2
  let c : P.F := ⟨r / ‖pt v‖, div_mem hr hn⟩
  refine ⟨fun i => c * v i, ?_, fun i h1 h2 => mul_ne_zero (fun h => h1 (congrArg Subtype.val h)) h2⟩
  ext i
  simp [c]

/-- A continuous function that vanishes at the points of the field of a prescribed length without
zero coordinates vanishes on the sphere. -/
theorem eq_zero_on_sphere {φ : Eu d → ℝ} (hφ : Continuous φ) {r : ℝ} (hr0 : 0 < r) (hr : r ∈ P.F)
    (h : ∀ v : P.Pts d, ‖pt v‖ = r → (∀ i, v i ≠ 0) → φ (pt v) = 0) (z : Eu d) (hz : ‖z‖ = r) :
    φ z = 0 := by
  obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp (dense_pt (P := P) z)
  have hz0 : ‖z‖ ≠ 0 := by rw [hz]; exact hr0.ne'
  have h1 : Tendsto (fun n => φ ((r / ‖s n‖) • s n)) atTop (𝓝 (φ z)) := by
    have h2 : Tendsto (fun n => (r / ‖s n‖) • s n) atTop (𝓝 ((r / ‖z‖) • z)) :=
      (tendsto_const_nhds.div ht.norm hz0).smul ht
    rw [hz, div_self hr0.ne', one_smul] at h2
    exact (hφ.tendsto z).comp h2
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [ht.norm.eventually_ne hz0] with n hn
  obtain ⟨v, hv, hvs⟩ := hs n
  obtain ⟨w, hw, hw0⟩ := exists_scaled v hr
  rw [← hvs] at hn ⊢
  have hne : r / ‖pt v‖ ≠ 0 := div_ne_zero hr0.ne' hn
  rw [← hw]
  refine (h w ?_ fun i => hw0 i hne (hv i)).symm
  rw [hw, norm_smul, norm_div, Real.norm_of_nonneg hr0.le, norm_norm, div_mul_cancel₀ _ hn]

section Extend

variable (μ : Measure (Arr (P.Pts d))) (hμ : Stationary μ) (f : Plane.Hil μ)

/-- The orbit of a vector as a function on the dense set of field points. -/
def orbit (s : Set.range (pt : P.Pts d → Eu d)) : Plane.Hil μ :=
  (Plane.tr μ hμ s.2.choose : Plane.Hil μ →L[ℂ] Plane.Hil μ) f

theorem orbit_pt (v : P.Pts d) :
    orbit μ hμ f ⟨pt v, v, rfl⟩ = (Plane.tr μ hμ v : Plane.Hil μ →L[ℂ] Plane.Hil μ) f := by
  have h : (⟨pt v, v, rfl⟩ : Set.range (pt : P.Pts d → Eu d)).2.choose = v :=
    pt_injective (⟨pt v, v, rfl⟩ : Set.range (pt : P.Pts d → Eu d)).2.choose_spec
  rw [orbit, h]

variable (hf : f =ᵐ[μ] fun ω => ((ω 0 : ℝ) : ℂ))
  (hgap : ∀ ε > 0, ∃ δ > 0, ∀ v : P.Pts d, ‖pt v‖ < δ → gap μ v < ε)

include hf hgap in
theorem orbit_uniformContinuous : UniformContinuous (orbit μ hμ f) := by
  refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := hgap ε hε
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨_, v, rfl⟩ ⟨_, w, rfl⟩ hvw
  rw [orbit_pt, orbit_pt, dist_eq_norm]
  have h1 : (Plane.tr μ hμ v : Plane.Hil μ →L[ℂ] Plane.Hil μ) f =
      (Plane.tr μ hμ w : Plane.Hil μ →L[ℂ] Plane.Hil μ)
        ((Plane.tr μ hμ (v - w) : Plane.Hil μ →L[ℂ] Plane.Hil μ) f) := by
    rw [Plane.tr_tr, add_sub_cancel]
  rw [h1, ← map_sub]
  refine (Unitary.norm_map (Plane.tr μ hμ w) _).trans_lt ?_
  rw [← gap_eq μ hμ hf]
  refine h _ ?_
  rwa [pt_sub, ← dist_eq_norm]

/-- The extension of the orbit. -/
def ext : Eu d → Plane.Hil μ := (dense_range_pt (P := P)).extend (orbit μ hμ f)

include hf hgap in
theorem ext_continuous : Continuous (ext μ hμ f) :=
  (dense_range_pt.uniformContinuous_extend (orbit_uniformContinuous μ hμ f hf hgap)).continuous

include hf hgap in
theorem ext_pt (v : P.Pts d) :
    ext μ hμ f (pt v) = (Plane.tr μ hμ v : Plane.Hil μ →L[ℂ] Plane.Hil μ) f := by
  rw [← orbit_pt]
  exact dense_range_pt.extend_eq (orbit_uniformContinuous μ hμ f hf hgap).continuous ⟨pt v, v, rfl⟩

include hf hgap in
theorem ext_inner (x y : Eu d) :
    ⟪ext μ hμ f x, ext μ hμ f (x + y)⟫_ℂ = ⟪ext μ hμ f 0, ext μ hμ f y⟫_ℂ := by
  have hc := ext_continuous μ hμ f hf hgap
  have hd : DenseRange (pt : P.Pts d → Eu d) := dense_range_pt
  refine hd.induction_on₂ (p := fun x y : Eu d =>
    ⟪ext μ hμ f x, ext μ hμ f (x + y)⟫_ℂ = ⟪ext μ hμ f 0, ext μ hμ f y⟫_ℂ) ?_ ?_ x y
  · exact isClosed_eq ((hc.comp continuous_fst).inner
      (hc.comp (continuous_fst.add continuous_snd))) (continuous_const.inner (hc.comp continuous_snd))
  · intro v w
    rw [← pt_add, ← pt_zero (P := P) (d := d), ext_pt μ hμ f hf hgap, ext_pt μ hμ f hf hgap,
      ext_pt μ hμ f hf hgap, ext_pt μ hμ f hf hgap, ← Plane.tr_tr, Plane.inner_tr, Plane.tr_zero]

theorem tr_origin (hf : f =ᵐ[μ] fun ω => ((ω 0 : ℝ) : ℂ)) (v : P.Pts d) :
    (Plane.tr μ hμ v : Plane.Hil μ →L[ℂ] Plane.Hil μ) f =ᵐ[μ] fun ω => ((ω v : ℝ) : ℂ) := by
  filter_upwards [Plane.tr_ae μ hμ hf v] with ω h
  rw [h, move_apply, zero_add]

end Extend

open OAI.EuclideanFiveColor OAI.EuclideanFiveColor.ContinuousVectors in
/-- The random field of a continuous stationary law. -/
theorem exists_isField (μ : Measure (Arr (P.Pts d))) (hμ : Stationary μ)
    (hgap : ∀ ε > 0, ∃ δ > 0, ∀ v : P.Pts d, ‖pt v‖ < δ → gap μ v < ε) :
    ∃ (X : Eu d → Arr (P.Pts d) → ℝ) (φ : Eu d → ℝ), IsField μ X φ (level μ) ∧
      ∀ v : P.Pts d, φ (pt v) = corr μ v := by
  have := hμ.prob
  obtain ⟨f, hf⟩ := Plane.exists_origin μ
  have hc := ext_continuous μ hμ f hf hgap
  have hd : DenseRange (pt : P.Pts d → Eu d) := dense_range_pt
  obtain ⟨F, hF, hFae⟩ := exists_measurable_field μ (ext μ hμ f) hc
  let X : Eu d → Arr (P.Pts d) → ℝ := fun x ω => Set.projIcc (0 : ℝ) 1 zero_le_one (F (x, ω)).re
  have hrange (x : Eu d) : ∀ᵐ ω ∂μ, (ext μ hμ f x ω).im = 0 ∧ 0 ≤ (ext μ hμ f x ω).re ∧
      (ext μ hμ f x ω).re ≤ 1 := by
    have he : clamp_lipschitz.compLp clamp_zero (ext μ hμ f x) = ext μ hμ f x := by
      refine hd.induction_on (p := fun x => clamp_lipschitz.compLp clamp_zero (ext μ hμ f x) =
        ext μ hμ f x) x (isClosed_eq ((clamp_lipschitz.continuous_compLp clamp_zero).comp hc) hc) ?_
      intro v
      rw [ext_pt μ hμ f hf hgap]
      apply Lp.ext
      filter_upwards [clamp_lipschitz.coeFn_compLp clamp_zero
        ((Plane.tr μ hμ v : Plane.Hil μ →L[ℂ] Plane.Hil μ) f), tr_origin μ hμ f hf v] with ω h1 h2
      rw [h1, Function.comp_apply, h2]
      exact clamp_eq ⟨Complex.ofReal_im _, (ω v).2.1, (ω v).2.2⟩
    have ha := clamp_lipschitz.coeFn_compLp clamp_zero (ext μ hμ f x)
    rw [he] at ha
    filter_upwards [ha] with ω hω
    exact hω.symm ▸ clamp_range _
  have hX (x : Eu d) : ext μ hμ f x =ᵐ[μ] fun ω => (X x ω : ℂ) := by
    filter_upwards [hFae x, hrange x] with ω h1 h2
    have h3 : X x ω = (ext μ hμ f x ω).re := by
      change ((Set.projIcc (0 : ℝ) 1 zero_le_one (F (x, ω)).re : Set.Icc (0 : ℝ) 1) : ℝ) = _
      rw [h1, Set.projIcc_of_mem zero_le_one ⟨h2.2.1, h2.2.2⟩]
    rw [h3]
    exact Complex.ext (by simp) (by simpa using h2.1)
  let φ : Eu d → ℝ := fun z => ∫ ω, X 0 ω * X z ω ∂μ
  have hφ (z : Eu d) : ((φ z : ℝ) : ℂ) = ⟪ext μ hμ f 0, ext μ hμ f z⟫_ℂ :=
    (Plane.inner_real μ (hX 0) (hX z)).symm
  have hmean (x : Eu d) : ∫ ω, X x ω ∂μ = level μ := by
    have hone : MemLp (fun _ : Arr (P.Pts d) => ((1 : ℝ) : ℂ)) 2 μ := memLp_const _
    have hu : hone.toLp _ =ᵐ[μ] fun _ => ((1 : ℝ) : ℂ) := hone.coeFn_toLp
    have h1 : ⟪hone.toLp _, ext μ hμ f x⟫_ℂ = ((level μ : ℝ) : ℂ) := by
      refine hd.induction_on (p := fun x => ⟪hone.toLp _, ext μ hμ f x⟫_ℂ = ((level μ : ℝ) : ℂ)) x
        (isClosed_eq (continuous_const.inner hc) continuous_const) ?_
      intro v
      rw [ext_pt μ hμ f hf hgap, Plane.inner_real μ hu (tr_origin μ hμ f hf v)]
      congr 1
      simp only [one_mul]
      have h2 := (hμ.move v).integral_comp (move v).measurableEmbedding (fun ω => (ω 0 : ℝ))
      simp only [move_apply, zero_add] at h2
      exact h2
    rw [Plane.inner_real μ hu (hX x)] at h1
    simpa only [one_mul] using Complex.ofReal_injective h1
  refine ⟨X, φ, ⟨hμ.prob, ?_, fun x ω => (Set.projIcc (0 : ℝ) 1 zero_le_one _).2.1,
    fun x ω => (Set.projIcc (0 : ℝ) 1 zero_le_one _).2.2, fun x y => ?_, ?_, hmean⟩, fun v => ?_⟩
  · exact (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one))).measurable.comp
      (Complex.measurable_re.comp hF)
  · apply Complex.ofReal_injective
    rw [hφ, ← Plane.inner_real μ (hX x) (hX y), ← ext_inner μ hμ f hf hgap x (y - x),
      add_sub_cancel]
  · have h : φ = fun z => (⟪ext μ hμ f 0, ext μ hμ f z⟫_ℂ).re := by
      funext z
      rw [← hφ, Complex.ofReal_re]
    rw [h]
    exact Complex.continuous_re.comp (continuous_const.inner hc)
  · apply Complex.ofReal_injective
    have h := Plane.corr_field μ hμ Plane.measurable_origin hf v
    rw [Plane.map_field_origin] at h
    rw [hφ, h, ext_pt μ hμ f hf hgap, ← pt_zero (P := P) (d := d), ext_pt μ hμ f hf hgap,
      Plane.tr_zero]

end PlaneField

/-- A set avoids a set of distances. -/
def Avoids {d : ℕ} (D : Set ℝ) (S : Set (Eu d)) : Prop := ∀ x ∈ S, ∀ y ∈ S, dist x y ∉ D

/-- The finite density bound: a finite family of points in which every avoiding set occupies a
proportion at most `c`. -/
def Bound (d : ℕ) (D : Set ℝ) (c : ℝ) : Prop :=
  ∃ (n : ℕ) (q : Fin n → Eu d), 0 < n ∧
    ∀ S : Set (Eu d), Avoids D S → ({i | q i ∈ S}.ncard : ℝ) ≤ c * n

open PlaneField in
/-- **Finite configurations against random fields.** If no finite family gives the bound `c`, then
there is a random field with mean at least `c` whose autocorrelation vanishes at all forbidden
distances. -/
theorem exists_field_of_not_bound {d : ℕ} (hd : 2 ≤ d) (D : Set ℝ) (hD : ∀ r ∈ D, 0 < r) (c : ℝ)
    (h : ¬ Bound d D c) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (X : Eu d → Ω → ℝ) (φ : Eu d → ℝ) (a : ℝ),
      IsField ν X φ a ∧ c ≤ a ∧ ∀ z : Eu d, ‖z‖ ∈ D → φ z = 0 := by
  obtain ⟨D₀, hsub, hcount, hdense⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace D).exists_countable_dense_subset
  obtain ⟨P, hP⟩ := PlaneField.exists_containing D₀ hcount
  obtain ⟨μ, hμ, hlev, hcorr⟩ := exists_stationary {v : P.Pts d | ‖pt v‖ ∈ D} c fun m q => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨∅, by simp, by simp⟩
    · have h1 : ¬ ∀ S : Set (Eu d), Avoids D S →
          ({i | pt (q i) ∈ S}.ncard : ℝ) ≤ c * m := fun h2 => h ⟨m, fun i => pt (q i), hm, h2⟩
      push Not at h1
      obtain ⟨S, hS, hlt⟩ := h1
      refine ⟨pt ⁻¹' S, fun x hx v hv hxv => hS _ hxv _ hx ?_, hlt.le⟩
      rw [pt_add, dist_eq_norm, add_sub_cancel_left]
      exact hv
  obtain ⟨ρ, h1, h2, h3, h4⟩ := exists_iterated D μ hμ hcorr (d - 2) (by omega)
  obtain ⟨X, φ, hX, hφ⟩ := exists_isField ρ h1
    (fun ε hε => exists_gap_lt ρ h1 (fun i => h4 i (by have := i.2; omega)) ε hε)
  refine ⟨_, inferInstance, ρ, X, φ, level ρ, hX, hlev.trans_eq h2.symm, fun z hz => ?_⟩
  have hsphere (r : ℝ) (hr : r ∈ D₀) (y : Eu d) (hy : ‖y‖ = r) : φ y = 0 := by
    refine eq_zero_on_sphere hX.cont (hD r (hsub hr)) (hP r hr) (fun v hv hne => ?_) y hy
    rw [hφ]
    exact h3 v (hv ▸ hsub hr) (Or.inl (hne _))
  have hz0 : ‖z‖ ≠ 0 := (hD _ hz).ne'
  have hclosed : IsClosed {r : ℝ | φ ((r / ‖z‖) • z) = 0} :=
    isClosed_eq (hX.cont.comp (by fun_prop)) continuous_const
  have hin : ‖z‖ ∈ {r : ℝ | φ ((r / ‖z‖) • z) = 0} := by
    refine hclosed.closure_subset_iff.mpr (fun r hr => hsphere r hr _ ?_) (hdense hz)
    rw [norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ hz0,
      Real.norm_of_nonneg (hD r (hsub hr)).le]
  simpa [div_self hz0] using hin

end BukhRate
