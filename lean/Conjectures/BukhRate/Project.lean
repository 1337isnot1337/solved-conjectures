import Conjectures.BukhRate.Step

/-!
# Projecting a law to the continuous vectors of a plane
-/

noncomputable section

open Filter Topology MeasureTheory
open scoped InnerProductSpace
open OAI.EuclideanFiveColor OAI.EuclideanFiveColor.ContinuousVectors

namespace BukhRate

variable {P : PlaneField}

namespace Plane

open PlaneField

variable {V : Type*} [AddCommGroup V] [Countable V] (Q : Plane P V)

section Law

variable (ν : Measure (Arr V)) (hν : Stationary ν) (hspin : ∀ k, MeasurePreserving (Q.spin k) ν ν)

/-- The Hilbert space of a law. -/
abbrev Hil := Lp ℂ 2 ν

/-- Translation operators. -/
def tr (w : V) : unitary (Hil ν →L[ℂ] Hil ν) :=
  Koopman.unitary ν (move w).toMeasurableEquiv (hν.move w)

theorem tr_apply (w : V) (f : Hil ν) :
    (tr ν hν w : Hil ν →L[ℂ] Hil ν) f = Lp.compMeasurePreserving (move w) (hν.move w) f := rfl

theorem tr_tr (a b : V) (f : Hil ν) : (tr ν hν a : Hil ν →L[ℂ] Hil ν) ((tr ν hν b : Hil ν →L[ℂ] Hil ν) f) =
    (tr ν hν (a + b) : Hil ν →L[ℂ] Hil ν) f := by
  simp only [tr_apply, ← Lp.compMeasurePreserving_comp_apply]
  congr 2
  funext ω
  rw [Function.comp_apply, move_add, add_comm]

theorem tr_zero (f : Hil ν) : (tr ν hν 0 : Hil ν →L[ℂ] Hil ν) f = f := by
  have h : (move (0 : V) : Arr V → Arr V) = id := funext move_zero
  simp only [tr_apply, h, Lp.compMeasurePreserving_id_apply]

/-- Rotation operators. -/
def ro (k : P.Unit) : unitary (Hil ν →L[ℂ] Hil ν) :=
  Koopman.unitary ν (Q.spin k).toMeasurableEquiv (hspin k)

theorem ro_apply (k : P.Unit) (f : Hil ν) :
    (Q.ro ν hspin k : Hil ν →L[ℂ] Hil ν) f = Lp.compMeasurePreserving (Q.spin k) (hspin k) f := rfl

theorem ro_tr (k : P.Unit) (w : V) (f : Hil ν) :
    (Q.ro ν hspin k : Hil ν →L[ℂ] Hil ν) ((tr ν hν w : Hil ν →L[ℂ] Hil ν) f) =
      (tr ν hν (Q.turn k w) : Hil ν →L[ℂ] Hil ν) ((Q.ro ν hspin k : Hil ν →L[ℂ] Hil ν) f) := by
  simp only [tr_apply, ro_apply, ← Lp.compMeasurePreserving_comp_apply]
  congr 2
  funext ω
  exact Q.move_spin k w ω

/-- The representation of the plane. -/
def rep : Multiplicative P.E →* unitary (Hil ν →L[ℂ] Hil ν) where
  toFun a := tr ν hν (Q.inc a.toAdd)
  map_one' := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro f
    change (tr ν hν (Q.inc 0) : Hil ν →L[ℂ] Hil ν) f = f
    rw [map_zero, tr_zero]
  map_mul' a b := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro f
    change (tr ν hν (Q.inc (a.toAdd + b.toAdd)) : Hil ν →L[ℂ] Hil ν) f = _
    rw [map_add, ← tr_tr]
    rfl

theorem op_rep (a : P.E) (f : Hil ν) :
    op (Q.rep ν hν) a f = (tr ν hν (Q.inc a) : Hil ν →L[ℂ] Hil ν) f := rfl

theorem tr_mem (y : V) {f : Hil ν} (hf : f ∈ space (Q.rep ν hν)) :
    (tr ν hν y : Hil ν →L[ℂ] Hil ν) f ∈ space (Q.rep ν hν) := by
  rw [mem_space] at hf ⊢
  have h := ((tr ν hν y : Hil ν →L[ℂ] Hil ν).continuous.tendsto f).comp hf
  refine h.congr fun a => ?_
  simp only [Function.comp_apply, op_rep, tr_tr, add_comm]

theorem inner_tr (y : V) (f g : Hil ν) :
    ⟪(tr ν hν y : Hil ν →L[ℂ] Hil ν) f, (tr ν hν y : Hil ν →L[ℂ] Hil ν) g⟫_ℂ = ⟪f, g⟫_ℂ :=
  Unitary.inner_map_map (tr ν hν y) f g

theorem tr_orthogonal (y : V) {f : Hil ν} (hf : f ∈ (space (Q.rep ν hν))ᗮ) :
    (tr ν hν y : Hil ν →L[ℂ] Hil ν) f ∈ (space (Q.rep ν hν))ᗮ := by
  rw [Submodule.mem_orthogonal'] at hf ⊢
  intro g hg
  have h := hf _ (Q.tr_mem ν hν (-y) hg)
  rw [← inner_tr ν hν y, tr_tr, add_neg_cancel, tr_zero] at h
  exact h

/-- The projection commutes with all translations. -/
theorem projection_tr (y : V) (f : Hil ν) :
    (space (Q.rep ν hν)).starProjection ((tr ν hν y : Hil ν →L[ℂ] Hil ν) f) =
      (tr ν hν y : Hil ν →L[ℂ] Hil ν) ((space (Q.rep ν hν)).starProjection f) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (Q.tr_mem ν hν y ((space (Q.rep ν hν)).starProjection_apply_mem f)) ?_
  rw [← map_sub]
  exact Q.tr_orthogonal ν hν y ((space (Q.rep ν hν)).sub_starProjection_mem_orthogonal f)

include hspin in
theorem hcov (k : P.Unit) (a : P.E) (f : Hil ν) :
    (Q.ro ν hspin k : Hil ν →L[ℂ] Hil ν) (op (Q.rep ν hν) a f) =
      op (Q.rep ν hν) (coeff k * a) ((Q.ro ν hspin k : Hil ν →L[ℂ] Hil ν) f) := by
  rw [op_rep, op_rep, ro_tr, turn_inc]

include hspin in
/-- The projection of a rotation invariant vector is rotation invariant. -/
theorem projection_ro (f : Hil ν) (hf : ∀ k, (Q.ro ν hspin k : Hil ν →L[ℂ] Hil ν) f = f)
    (k : P.Unit) : (Q.ro ν hspin k : Hil ν →L[ℂ] Hil ν) ((space (Q.rep ν hν)).starProjection f) =
      (space (Q.rep ν hν)).starProjection f :=
  projection_covariance_fixed (Q.rep ν hν) (Q.ro ν hspin k)
    (Homeomorph.mulLeft₀ (coeff k) (coeff_ne_zero k)) (mul_zero _)
    (fun a w => Q.hcov ν hν hspin k a w) f (hf k)

include hspin in
/-- The projection keeps the coefficients at displacements with a nonzero component in the
plane. -/
theorem projection_inner (f : Hil ν) (hf : ∀ k, (Q.ro ν hspin k : Hil ν →L[ℂ] Hil ν) f = f)
    (v : V) (hv : Q.pr v ≠ 0) :
    ⟪(space (Q.rep ν hν)).starProjection f,
      (tr ν hν v : Hil ν →L[ℂ] Hil ν) ((space (Q.rep ν hν)).starProjection f)⟫_ℂ =
      ⟪f, (tr ν hν v : Hil ν →L[ℂ] Hil ν) f⟫_ℂ := by
  let S := space (Q.rep ν hν)
  let T : Hil ν → Hil ν := (tr ν hν v : Hil ν →L[ℂ] Hil ν)
  let p := S.starProjection f
  let w := f - p
  have hp : p ∈ S := S.starProjection_apply_mem f
  have hw : w ∈ Sᗮ := S.sub_starProjection_mem_orthogonal f
  have hwfix (k : P.Unit) : (Q.ro ν hspin k : Hil ν →L[ℂ] Hil ν) w = w := by
    rw [map_sub, hf, Q.projection_ro ν hν hspin f hf]
  let y := v - Q.inc (Q.pr v)
  have hy : Q.pr y = 0 := by simp [y, Q.pr_inc]
  let w' := (tr ν hν y : Hil ν →L[ℂ] Hil ν) w
  have hw' : w' ∈ Sᗮ := Q.tr_orthogonal ν hν y hw
  have hw'fix (k : P.Unit) : (Q.ro ν hspin k : Hil ν →L[ℂ] Hil ν) w' = w' := by
    rw [ro_tr, Q.turn_of_pr_eq_zero k hy, hwfix]
  have hres (u : Hil ν) (hu : u ∈ Sᗮ) (hfix : ∀ k, (Q.ro ν hspin k : Hil ν →L[ℂ] Hil ν) u = u) :
      ⟪u, op (Q.rep ν hν) (Q.pr v) u⟫_ℂ = 0 :=
    residual (Q.rep ν hν) (Q.ro ν hspin) (Q.hcov ν hν hspin) u hu hfix _ hv
  -- polarization
  have hcross : ⟪w, op (Q.rep ν hν) (Q.pr v) w'⟫_ℂ = 0 := by
    have h0 := hres w hw hwfix
    have h1 := hres w' hw' hw'fix
    have h2 := hres (w + w') (Sᗮ.add_mem hw hw') fun k => by rw [map_add, hwfix, hw'fix]
    have h3 := hres (w + Complex.I • w') (Sᗮ.add_mem hw (Sᗮ.smul_mem _ hw'))
      fun k => by rw [map_add, map_smul, hwfix, hw'fix]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, h0, h1, Complex.conj_I, mul_zero, add_zero, zero_add] at h2 h3
    have h4 : Complex.I * (⟪w, op (Q.rep ν hν) (Q.pr v) w'⟫_ℂ -
        ⟪w', op (Q.rep ν hν) (Q.pr v) w⟫_ℂ) = 0 := by linear_combination h3
    have h5 := (mul_eq_zero.mp h4).resolve_left Complex.I_ne_zero
    linear_combination (h2 + h5) / 2
  have hT : op (Q.rep ν hν) (Q.pr v) w' = T w := by
    rw [op_rep, tr_tr]
    change (tr ν hν (Q.inc (Q.pr v) + (v - Q.inc (Q.pr v))) : Hil ν →L[ℂ] Hil ν) w = _
    rw [add_sub_cancel]
  rw [hT] at hcross
  have hTp : T p ∈ S := Q.tr_mem ν hν v hp
  have hTw : T w ∈ Sᗮ := Q.tr_orthogonal ν hν v hw
  have h1 : ⟪w, T p⟫_ℂ = 0 := (Submodule.mem_orthogonal' _ _).mp hw _ hTp
  have h2 : ⟪p, T w⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hTw _ hp
  have he : f = p + w := by simp [w]
  have hTf : T f = T p + T w := by rw [he]; exact map_add _ _ _
  change ⟪p, T p⟫_ℂ = ⟪f, T f⟫_ℂ
  rw [hTf, inner_add_right]
  conv_rhs => rw [he]
  rw [inner_add_left, inner_add_left, h1, h2, hcross]
  simp

end Law

/-- The law of the translates of a measurable label. -/
def field (g : Arr V → Set.Icc (0 : ℝ) 1) (ω : Arr V) : Arr V := fun v => g (move v ω)

theorem measurable_field {g : Arr V → Set.Icc (0 : ℝ) 1} (hg : Measurable g) :
    Measurable (field g) :=
  measurable_pi_iff.mpr fun v => hg.comp (move v).continuous.measurable

omit [Countable V] in
theorem move_field (g : Arr V → Set.Icc (0 : ℝ) 1) (w : V) (ω : Arr V) :
    move w (field g ω) = field g (move w ω) := by
  funext v
  simp only [move_apply, field, move_add]

section Represent

variable (ν : Measure (Arr V)) (hν : Stationary ν)

omit [AddCommGroup V] [Countable V] in
theorem inner_real {u w : Hil ν} {α β : Arr V → ℝ} (hα : u =ᵐ[ν] fun ω => (α ω : ℂ))
    (hβ : w =ᵐ[ν] fun ω => (β ω : ℂ)) : ⟪u, w⟫_ℂ = ((∫ ω, α ω * β ω ∂ν : ℝ) : ℂ) := by
  rw [L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hα, hβ] with ω h1 h2
  rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]

omit [AddCommGroup V] [Countable V] in
theorem norm_sub_real {u w : Hil ν} {α β : Arr V → ℝ} (hα : u =ᵐ[ν] fun ω => (α ω : ℂ))
    (hβ : w =ᵐ[ν] fun ω => (β ω : ℂ)) : ∫ ω, (α ω - β ω) ^ 2 ∂ν = ‖u - w‖ ^ 2 := by
  have h : (u - w : Hil ν) =ᵐ[ν] fun ω => ((α ω - β ω : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_sub u w, hα, hβ] with ω h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, Complex.ofReal_sub]
  have h1 := inner_real ν h h
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : ((‖u - w‖ ^ 2 : ℝ) : ℂ) = ((∫ ω, (α ω - β ω) * (α ω - β ω) ∂ν : ℝ) : ℂ) := by
    rw [← h1]; push_cast; rfl
  rw [Complex.ofReal_injective h2]
  simp only [sq]

theorem tr_ae {u : Hil ν} {α : Arr V → ℝ} (hα : u =ᵐ[ν] fun ω => (α ω : ℂ)) (v : V) :
    (tr ν hν v : Hil ν →L[ℂ] Hil ν) u =ᵐ[ν] fun ω => (α (move v ω) : ℂ) := by
  rw [tr_apply]
  filter_upwards [Lp.coeFn_compMeasurePreserving u (hν.move v),
    (hν.move v).quasiMeasurePreserving.ae hα] with ω h1 h2
  rw [h1, Function.comp_apply, h2]

variable {g : Arr V → Set.Icc (0 : ℝ) 1} (hg : Measurable g) {p : Hil ν}
  (hp : p =ᵐ[ν] fun ω => ((g ω : ℝ) : ℂ))

include hg in
theorem integral_field (v : V) (F : ℝ → ℝ → ℝ) (hF : Continuous fun q : ℝ × ℝ => F q.1 q.2) :
    ∫ ω, F (ω 0) (ω v) ∂ν.map (field g) = ∫ ω, F (g ω) (g (move v ω)) ∂ν := by
  rw [integral_map (measurable_field hg).aemeasurable]
  · simp only [field, move_zero]
  · exact (hF.comp ((label 0).continuous.prodMk (label v).continuous)).aestronglyMeasurable

include hg hp in
theorem corr_field (v : V) : (corr (ν.map (field g)) v : ℂ) =
    ⟪p, (tr ν hν v : Hil ν →L[ℂ] Hil ν) p⟫_ℂ := by
  rw [inner_real ν hp (tr_ae ν hν hp v), corr, integral_field ν hg v (fun x y => x * y) (by fun_prop)]

include hg hp in
theorem diff_field (v : V) : diff (ν.map (field g)) v =
    ‖(tr ν hν v : Hil ν →L[ℂ] Hil ν) p - p‖ ^ 2 := by
  rw [← norm_sub_real ν (tr_ae ν hν hp v) hp, diff,
    integral_field ν hg v (fun x y => (y - x) ^ 2) (by fun_prop)]

include hg in
theorem level_field : level (ν.map (field g)) = ∫ ω, (g ω : ℝ) ∂ν :=
  integral_field ν hg 0 (fun x _ => x) (by fun_prop)

include hν hg in
theorem stationary_field : Stationary (ν.map (field g)) := by
  have := hν.prob
  have hΦ := measurable_field hg
  refine ⟨⟨by rw [Measure.map_apply hΦ .univ, Set.preimage_univ, measure_univ]⟩, fun w =>
    ⟨(move w).continuous.measurable, ?_⟩⟩
  rw [Measure.map_map (move w).continuous.measurable hΦ]
  have h : (move w : Arr V → Arr V) ∘ field g = field g ∘ move w :=
    funext fun ω => move_field g w ω
  rw [h, ← Measure.map_map hΦ (move w).continuous.measurable, (hν.move w).map_eq]

omit [Countable V] in
theorem field_origin : field (fun ω : Arr V => ω 0) = id := by
  funext ω v
  simp [field]

omit [Countable V] in
theorem measurable_origin : Measurable (fun ω : Arr V => ω 0) := measurable_pi_apply 0

omit [Countable V] in
theorem map_field_origin : ν.map (field (fun ω : Arr V => ω 0)) = ν := by
  rw [field_origin, Measure.map_id]

/-- The label of the origin as a vector. -/
theorem exists_origin [IsProbabilityMeasure ν] :
    ∃ f : Hil ν, f =ᵐ[ν] fun ω => ((ω 0 : ℝ) : ℂ) := by
  have hmem : MemLp (fun ω : Arr V => ((ω 0 : ℝ) : ℂ)) 2 ν := by
    refine MemLp.of_bound ?_ 1 (.of_forall fun ω => ?_)
    · exact (Complex.continuous_ofReal.comp (label 0).continuous).aestronglyMeasurable
    · rw [Complex.norm_real, Real.norm_of_nonneg (ω 0).2.1]
      exact (ω 0).2.2
  exact ⟨hmem.toLp _, hmem.coeFn_toLp⟩

/-- The projection of the origin label is represented by a measurable label. -/
theorem exists_projected_label {f : Hil ν} (hf : f =ᵐ[ν] fun ω => ((ω 0 : ℝ) : ℂ)) :
    ∃ g : Arr V → Set.Icc (0 : ℝ) 1, Measurable g ∧
      (space (Q.rep ν hν)).starProjection f =ᵐ[ν] fun ω => ((g ω : ℝ) : ℂ) := by
  have hrange := projection_range ν (Q.rep ν hν) (fun a => move (Q.inc a))
    (fun a => hν.move (Q.inc a)) (fun a v => rfl) f (by
      filter_upwards [hf] with ω h
      rw [h, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, (ω 0).2.1, (ω 0).2.2⟩)
  generalize (space (Q.rep ν hν)).starProjection f = p at hrange ⊢
  refine ⟨fun ω => Set.projIcc 0 1 zero_le_one (p ω).re, continuous_projIcc.measurable.comp
    (Complex.measurable_re.comp (Lp.stronglyMeasurable p).measurable), ?_⟩
  filter_upwards [hrange] with ω h
  rw [Set.projIcc_of_mem zero_le_one ⟨h.2.1, h.2.2⟩]
  exact Complex.ext (by simp) (by simpa using h.1)

/-- The projection keeps the mean. -/
theorem integral_projected [IsProbabilityMeasure ν] {f : Hil ν}
    (hf : f =ᵐ[ν] fun ω => ((ω 0 : ℝ) : ℂ))
    (hgp : (space (Q.rep ν hν)).starProjection f =ᵐ[ν] fun ω => ((g ω : ℝ) : ℂ)) :
    ∫ ω, (g ω : ℝ) ∂ν = level ν := by
  have hone : MemLp (fun _ : Arr V => ((1 : ℝ) : ℂ)) 2 ν := memLp_const _
  let u : Hil ν := hone.toLp _
  have hu : u =ᵐ[ν] fun _ => ((1 : ℝ) : ℂ) := hone.coeFn_toLp
  have huS : u ∈ space (Q.rep ν hν) := by
    have h (a : P.E) : op (Q.rep ν hν) a u = u := by
      rw [op_rep]
      apply Lp.ext
      filter_upwards [tr_ae ν hν hu (Q.inc a), hu] with ω h1 h2
      rw [h1, h2]
    rw [mem_space]
    simp only [h]
    exact tendsto_const_nhds
  have h1 := (Submodule.mem_orthogonal _ _).mp
    ((space (Q.rep ν hν)).sub_starProjection_mem_orthogonal f) u huS
  rw [inner_sub_right, sub_eq_zero, inner_real ν hu hf, inner_real ν hu hgp] at h1
  have h2 := Complex.ofReal_injective h1
  simp only [one_mul] at h2
  exact h2.symm

end Represent

/-- The projection step. A stationary rotation invariant law has a companion with the same mean
label and the same correlations off the kernel of `Q.pr`, whose labels are continuous in the
plane. -/
theorem exists_projected (ν : Measure (Arr V)) (hν : Stationary ν)
    (hspin : ∀ k, MeasurePreserving (Q.spin k) ν ν) :
    ∃ ρ : Measure (Arr V), Stationary ρ ∧ level ρ = level ν ∧
      (∀ v, Q.pr v ≠ 0 → corr ρ v = corr ν v) ∧
      (∀ v, diff ρ v ≤ diff ν v) ∧
      Tendsto (fun a : P.E => diff ρ (Q.inc a)) (𝓝 0) (𝓝 0) := by
  have := hν.prob
  obtain ⟨f, hf⟩ := exists_origin ν
  obtain ⟨g, hg, hgp⟩ := Q.exists_projected_label ν hν hf
  have hfix (k : P.Unit) : (Q.ro ν hspin k : Hil ν →L[ℂ] Hil ν) f = f := by
    rw [ro_apply]
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving f (hspin k),
      (hspin k).quasiMeasurePreserving.ae hf, hf] with ω h1 h2 h3
    rw [h1, Function.comp_apply, h2, h3, spin_apply, turn_zero]
  have hcf (v : V) := corr_field ν hν measurable_origin hf v
  have hdf (v : V) := diff_field ν hν measurable_origin hf v
  rw [map_field_origin] at hcf hdf
  refine ⟨ν.map (field g), stationary_field ν hν hg, ?_, fun v hv => ?_, fun v => ?_, ?_⟩
  · rw [level_field ν hg, Q.integral_projected ν hν hf hgp]
  · apply Complex.ofReal_injective
    rw [corr_field ν hν hg hgp, hcf]
    exact Q.projection_inner ν hν hspin f hfix v hv
  · rw [diff_field ν hν hg hgp, hdf, ← Q.projection_tr ν hν, ← map_sub]
    gcongr
    exact Submodule.norm_starProjection_apply_le _ _
  · simp only [diff_field ν hν hg hgp]
    have h : Tendsto (fun a : P.E => op (Q.rep ν hν) a ((space (Q.rep ν hν)).starProjection f))
        (𝓝 0) (𝓝 ((space (Q.rep ν hν)).starProjection f)) :=
      (space (Q.rep ν hν)).starProjection_apply_mem f
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp h).pow 2
    simpa [op_rep] using h2

/-- One full step in a plane. -/
theorem exists_step (μ : Measure (Arr V)) (hμ : Stationary μ) :
    ∃ ρ : Measure (Arr V), Stationary ρ ∧ level ρ = level μ ∧
      (∀ v, Q.pr v ≠ 0 → {k | corr μ (Q.turn k v) ≠ 0}.Finite → corr ρ v = 0) ∧
      (∀ v, Q.pr v = 0 → diff ρ v ≤ diff μ v) ∧
      Tendsto (fun a : P.E => diff ρ (Q.inc a)) (𝓝 0) (𝓝 0) := by
  obtain ⟨ν, h1, h2, h3, h4, h5⟩ := Q.exists_spin_invariant μ hμ
  obtain ⟨ρ, k1, k2, k3, k4, k5⟩ := Q.exists_projected ν h1 h2
  exact ⟨ρ, k1, k2.trans h3, fun v hv hf => (k3 v hv).trans (h4 v hf),
    fun v hv => (k4 v).trans_eq (h5 v hv), k5⟩

end Plane

end BukhRate
