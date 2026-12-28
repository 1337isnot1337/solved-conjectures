import Conjectures.RigidFunctions.Basic
import Conjectures.RigidFunctions.OneParameter
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The group of affine similarities that preserve a graph

A similarity `x ↦ M x + p` of `Z` and an affine map `z ↦ a z + τ` of `ℝ` are encoded by one linear
map of `Z × ℝ × ℝ`, namely `(x, u, z) ↦ (M x + u p, u, a z + u τ)`. The maps that preserve the graph
of `g` form a closed submonoid, to which the one-parameter theorem applies.
-/

open Filter Topology NormedSpace
open scoped RealInnerProductSpace

namespace RigidFunctions

section ODE

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- A solution of `γ' = X γ` is `exp (t X) γ(0)`. -/
lemma exp_smul_apply_eq (X : W →L[ℝ] W) (γ : ℝ → W) (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) (t : ℝ) :
    exp (t • X) (γ 0) = γ t := by
  have h1 : ∀ s, HasDerivAt (fun s : ℝ => exp ((-s) • X) (γ s)) 0 s := fun s => by
    have h2 : HasDerivAt (fun s : ℝ => exp ((-s) • X)) (-(exp ((-s) • X) * X)) s := by
      have := (hasDerivAt_exp_smul_const X (-s)).scomp s (hasDerivAt_neg s)
      simpa [Function.comp_def] using this
    have h3 := h2.clm_apply (hγ s)
    convert h3 using 1
    simp
  have h4 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) t 0
  simp only [neg_zero, zero_smul, exp_zero, one_apply_eq_self] at h4
  rw [← h4]
  exact DFunLike.congr_fun (exp_smul_mul_neg X t) (γ t)

/-- `exp` is compatible with intertwining maps. -/
lemma exp_intertwine {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (X : W →L[ℝ] W) (Ω : V →L[ℝ] V) (ι : V →L[ℝ] W) (h : ∀ v, X (ι v) = ι (Ω v)) (t : ℝ) (v : V) :
    exp (t • X) (ι v) = ι (exp (t • Ω) v) := by
  have h1 := exp_smul_apply_eq X (fun s => ι (exp (s • Ω) v)) (fun s => by
    have h2 := (hasDerivAt_exp_smul_const' Ω s).clm_apply (hasDerivAt_const s v)
    have h3 := ι.hasFDerivAt.comp_hasDerivAt s h2
    have h4 : ι ((Ω * exp (s • Ω)) v + exp (s • Ω) 0) = X (ι (exp (s • Ω) v)) := by
      rw [map_zero, add_zero, h]; rfl
    exact h4 ▸ h3) t
  simpa using h1

lemma hasDerivAt_exp_apply_zero (X : W →L[ℝ] W) (w : W) :
    HasDerivAt (fun t : ℝ => exp (t • X) w) (X w) 0 := by
  have h := (hasDerivAt_exp_smul_const X (0 : ℝ)).clm_apply (hasDerivAt_const (0 : ℝ) w)
  simpa using h

end ODE

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- The linear map `(x, u, z) ↦ (M x + u p, u, a z + u τ)`. -/
noncomputable def lift (M : Z →L[ℝ] Z) (p : Z) (a τ : ℝ) : (Z × ℝ × ℝ) →L[ℝ] (Z × ℝ × ℝ) :=
  let π₁ := ContinuousLinearMap.fst ℝ Z (ℝ × ℝ)
  let π₂ := ContinuousLinearMap.snd ℝ Z (ℝ × ℝ)
  let u := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp π₂
  let z := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp π₂
  (M.comp π₁ + u.smulRight p).prod (u.prod (a • z + τ • u))

@[simp] lemma lift_apply (M : Z →L[ℝ] Z) (p : Z) (a τ : ℝ) (w : Z × ℝ × ℝ) :
    lift M p a τ w = (M w.1 + w.2.1 • p, w.2.1, a * w.2.2 + τ * w.2.1) := rfl

/-- The closed monoid of the linear maps of `Z × ℝ × ℝ` that encode a similarity of `Z` and an affine
map of `ℝ` which together preserve the graph of `g`. Here `z₀` is a unit vector, used to read off the
ratio. If `iso` holds, only isometries of `Z` are admitted. -/
def graphMonoid (g : Z → ℝ) (z₀ : Z) (hz : ‖z₀‖ = 1) (iso : Prop) :
    Submonoid ((Z × ℝ × ℝ) →L[ℝ] (Z × ℝ × ℝ)) where
  carrier := {T | (∀ w, (T w).2.1 = w.2.1) ∧ (T (0, 0, 1)).1 = 0 ∧ (∀ x, (T (x, 0, 0)).2.2 = 0) ∧
    (∀ x, ‖(T (x, 0, 0)).1‖ = ‖(T (z₀, 0, 0)).1‖ * ‖x‖) ∧
    (∀ x, g (T (x, 1, g x)).1 = (T (x, 1, g x)).2.2) ∧ (iso → ‖(T (z₀, 0, 0)).1‖ = 1)}
  one_mem' := ⟨fun _ => rfl, rfl, fun _ => rfl, fun x => by simp [hz], fun _ => rfl, fun _ => hz⟩
  mul_mem' := by
    rintro S T ⟨s1, s2, s3, s4, s5, s6⟩ ⟨t1, t2, t3, t4, t5, t6⟩
    have hx : ∀ x, T (x, 0, 0) = ((T (x, 0, 0)).1, 0, 0) := fun x =>
      Prod.ext rfl (Prod.ext (t1 _) (t3 x))
    have hy : T (0, 0, 1) = (T (0, 0, 1)).2.2 • ((0, 0, 1) : Z × ℝ × ℝ) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [t2]
      · simp [t1]
      · simp
    have hg : ∀ x, T (x, 1, g x) = ((T (x, 1, g x)).1, 1, g (T (x, 1, g x)).1) := fun x =>
      Prod.ext rfl (Prod.ext (t1 _) (t5 x).symm)
    refine ⟨fun w => ?_, ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun h => ?_⟩
    · rw [mul_apply_eq_comp, s1, t1]
    · rw [mul_apply_eq_comp, hy, map_smul, Prod.smul_fst, s2, smul_zero]
    · rw [mul_apply_eq_comp, hx, s3]
    · rw [mul_apply_eq_comp, mul_apply_eq_comp, hx x, hx z₀, s4, t4 x,
        s4 (T (z₀, 0, 0)).1]
      ring
    · rw [mul_apply_eq_comp, hg, s5]
    · rw [mul_apply_eq_comp, hx, s4, s6 h, t6 h, one_mul]

lemma isClosed_graphMonoid {g : Z → ℝ} (hg : Continuous g) (z₀ : Z) (hz : ‖z₀‖ = 1) (iso : Prop) :
    IsClosed (graphMonoid g z₀ hz iso : Set ((Z × ℝ × ℝ) →L[ℝ] (Z × ℝ × ℝ))) := by
  have hev : ∀ w : Z × ℝ × ℝ, Continuous fun T : (Z × ℝ × ℝ) →L[ℝ] (Z × ℝ × ℝ) => T w :=
    fun w => (ContinuousLinearMap.apply ℝ _ w).continuous
  change IsClosed {T : (Z × ℝ × ℝ) →L[ℝ] (Z × ℝ × ℝ) | _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _}
  refine IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ ?_))))
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun w => isClosed_eq (hev w).snd.fst continuous_const
  · exact isClosed_eq (hev _).fst continuous_const
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (hev _).snd.snd continuous_const
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (hev _).fst.norm ((hev _).fst.norm.mul continuous_const)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (hg.comp (hev _).fst) (hev _).snd.snd
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (hev _).fst.norm continuous_const

/-- A similarity `x ↦ r ρ x + p` with `g (r ρ x + p) = a g x + τ` gives an invertible element. -/
lemma isUnitIn_lift {g : Z → ℝ} {z₀ : Z} (hz : ‖z₀‖ = 1) {iso : Prop} (ρ : Z ≃ₗᵢ[ℝ] Z) {r a : ℝ}
    (hr : 0 < r) (ha : a ≠ 0) (hiso : iso → r = 1) (p : Z) (τ : ℝ)
    (h : ∀ x, g (r • ρ x + p) = a * g x + τ) :
    IsUnitIn (graphMonoid g z₀ hz iso)
      (lift (r • (ρ.toContinuousLinearEquiv : Z →L[ℝ] Z)) p a τ) := by
  have mem : ∀ (ρ : Z ≃ₗᵢ[ℝ] Z) (r a : ℝ), 0 < r → (iso → r = 1) → ∀ (p : Z) (τ : ℝ),
      (∀ x, g (r • ρ x + p) = a * g x + τ) →
      lift (r • (ρ.toContinuousLinearEquiv : Z →L[ℝ] Z)) p a τ ∈ graphMonoid g z₀ hz iso := by
    intro ρ r a hr hiso p τ h
    refine ⟨fun w => rfl, ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun hi => ?_⟩
    · simp
    · simp
    · simp [norm_smul, hz]
    · simpa using h x
    · simp [hz, hiso hi]
  refine ⟨mem ρ r a hr hiso p τ h, lift (r⁻¹ • (ρ.symm.toContinuousLinearEquiv : Z →L[ℝ] Z))
    (-(r⁻¹ • ρ.symm p)) a⁻¹ (-(a⁻¹ * τ)), mem ρ.symm r⁻¹ a⁻¹ (inv_pos.2 hr)
      (fun hi => by rw [hiso hi, inv_one]) _ _ (fun x => ?_), ?_, ?_⟩
  · have h1 := h (r⁻¹ • ρ.symm x + -(r⁻¹ • ρ.symm p))
    have h2 : r • ρ (r⁻¹ • ρ.symm x + -(r⁻¹ • ρ.symm p)) + p = x := by
      rw [map_add, map_neg, map_smul, map_smul, ρ.apply_symm_apply, ρ.apply_symm_apply, smul_add,
        smul_neg, smul_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, one_smul,
        neg_add_cancel_right]
    rw [h2] at h1
    rw [h1]
    field_simp
    ring
  · ext w
    all_goals simp [smul_smul, hr.ne', ha]
  · ext w
    all_goals simp [smul_smul, hr.ne', ha]

lemma isTopologicalRing_clm (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    IsTopologicalRing (W →L[ℝ] W) := inferInstance

/-- Instance search does not see through the product structure here. -/
local instance : IsTopologicalRing ((Z × ℝ × ℝ) →L[ℝ] (Z × ℝ × ℝ)) :=
  isTopologicalRing_clm (Z × ℝ × ℝ)

variable [FiniteDimensional ℝ Z]

/-- The shape of the generator of a one-parameter group in `graphMonoid`. -/
theorem generator_shape {g : Z → ℝ} {z₀ : Z} {hz : ‖z₀‖ = 1} {iso : Prop}
    {X : (Z × ℝ × ℝ) →L[ℝ] (Z × ℝ × ℝ)} (hX : ∀ t : ℝ, exp (t • X) ∈ graphMonoid g z₀ hz iso) :
    ∃ (Ω : Z →L[ℝ] Z) (p : Z) (α τ : ℝ), (∀ x, ⟪Ω x, x⟫ = ⟪Ω z₀, z₀⟫ * ‖x‖ ^ 2) ∧
      (iso → ⟪Ω z₀, z₀⟫ = 0) ∧ ∀ x u z, X (x, u, z) = (Ω x + u • p, 0, α * z + τ * u) := by
  have hd := hasDerivAt_exp_apply_zero X
  have hu : ∀ w, (X w).2.1 = 0 := fun w => by
    have h1 : HasDerivAt (fun t : ℝ => (exp (t • X) w).2.1) (X w).2.1 0 := (hd w).snd.fst
    have h2 : (fun t : ℝ => (exp (t • X) w).2.1) = fun _ => w.2.1 := funext fun t => (hX t).1 w
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const _ _)
  have hz1 : (X (0, 0, 1)).1 = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (exp (t • X) (0, 0, 1)).1) (X (0, 0, 1)).1 0 := (hd _).fst
    have h2 : (fun t : ℝ => (exp (t • X) ((0, 0, 1) : Z × ℝ × ℝ)).1) = fun _ => 0 :=
      funext fun t => (hX t).2.1
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const _ _)
  have hx2 : ∀ x, (X (x, 0, 0)).2.2 = 0 := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => (exp (t • X) (x, 0, 0)).2.2) (X (x, 0, 0)).2.2 0 :=
      (hd _).snd.snd
    have h2 : (fun t : ℝ => (exp (t • X) ((x, 0, 0) : Z × ℝ × ℝ)).2.2) = fun _ => 0 :=
      funext fun t => (hX t).2.2.1 x
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const _ _)
  let Ω : Z →L[ℝ] Z :=
    (ContinuousLinearMap.fst ℝ Z (ℝ × ℝ)).comp (X.comp (ContinuousLinearMap.inl ℝ Z (ℝ × ℝ)))
  have hΩ : ∀ x, Ω x = (X (x, 0, 0)).1 := fun x => rfl
  have hns : ∀ x, HasDerivAt (fun t : ℝ => ‖(exp (t • X) (x, 0, 0)).1‖ ^ 2) (2 * ⟪x, Ω x⟫) 0 :=
    fun x => by
      have h1 : HasDerivAt (fun t : ℝ => (exp (t • X) (x, 0, 0)).1) (Ω x) 0 := (hd _).fst
      have h2 := h1.norm_sq
      simpa using h2
  refine ⟨Ω, (X (0, 1, 0)).1, (X (0, 0, 1)).2.2, (X (0, 1, 0)).2.2, fun x => ?_, fun hi => ?_,
    fun x u z => ?_⟩
  · have h1 := (hns z₀).mul_const (‖x‖ ^ 2)
    have h2 : (fun t : ℝ => ‖(exp (t • X) (z₀, 0, 0)).1‖ ^ 2 * ‖x‖ ^ 2) =
        fun t : ℝ => ‖(exp (t • X) (x, 0, 0)).1‖ ^ 2 := funext fun t => by
      rw [(hX t).2.2.2.1 x, mul_pow]
    rw [h2] at h1
    have h3 := (hns x).unique h1
    rw [real_inner_comm, real_inner_comm z₀]
    linarith
  · have h2 : (fun t : ℝ => ‖(exp (t • X) (z₀, 0, 0)).1‖ ^ 2) = fun _ => 1 := funext fun t => by
      rw [(hX t).2.2.2.2.2 hi, one_pow]
    have h1 := hns z₀
    rw [h2] at h1
    have h3 := h1.unique (hasDerivAt_const _ _)
    rw [real_inner_comm]
    linarith
  · have h1 : ((x, u, z) : Z × ℝ × ℝ) = (x, 0, 0) + u • (0, 1, 0) + z • (0, 0, 1) := by simp
    refine Prod.ext ?_ (Prod.ext (hu _) ?_)
    · rw [h1]
      simp only [map_add, map_smul, Prod.fst_add, Prod.smul_fst, hz1, smul_zero, add_zero]
      rfl
    · rw [h1]
      simp only [map_add, map_smul, Prod.snd_add, Prod.smul_snd, hx2, smul_eq_mul]
      ring

/-- The one-parameter group in coordinates centred at `(x₀, κ)`. -/
theorem flow_apply {X : (Z × ℝ × ℝ) →L[ℝ] (Z × ℝ × ℝ)} {Ω : Z →L[ℝ] Z} {p : Z} {α τ : ℝ}
    (hX : ∀ x u z, X (x, u, z) = (Ω x + u • p, 0, α * z + τ * u)) {x₀ q : Z} {κ σ : ℝ}
    (h1 : Ω x₀ + p = q) (h2 : Ω q = 0) (h3 : α * κ + τ = σ) (h4 : α * σ = 0) (t : ℝ) (x : Z)
    (z : ℝ) : exp (t • X) (x₀ + x, 1, κ + z) =
      (x₀ + t • q + exp (t • Ω) x, 1, κ + t * σ + Real.exp (α * t) * z) := by
  have h := exp_smul_apply_eq X (fun t : ℝ => ((x₀ + t • q + exp (t • Ω) x, 1,
    κ + t * σ + Real.exp (α * t) * z) : Z × ℝ × ℝ)) (fun s => by
      have a1 : HasDerivAt (fun t : ℝ => x₀ + t • q + exp (t • Ω) x)
          (q + Ω (exp (s • Ω) x)) s := by
        have b1 := (hasDerivAt_exp_smul_const' Ω s).clm_apply (hasDerivAt_const s x)
        rw [map_zero, add_zero] at b1
        have b2 := ((hasDerivAt_id s).smul_const q).const_add x₀
        rw [one_smul] at b2
        exact b2.add b1
      have a2 : HasDerivAt (fun t : ℝ => κ + t * σ + Real.exp (α * t) * z)
          (σ + Real.exp (α * s) * α * z) s := by
        have b1 := ((hasDerivAt_id s).mul_const σ).const_add κ
        rw [one_mul] at b1
        have b2 := (((hasDerivAt_id s).const_mul α).exp).mul_const z
        rw [mul_one] at b2
        exact b1.add b2
      have a3 := a1.prodMk ((hasDerivAt_const s (1 : ℝ)).prodMk a2)
      have a4 : X (x₀ + s • q + exp (s • Ω) x, 1, κ + s * σ + Real.exp (α * s) * z) =
          (q + Ω (exp (s • Ω) x), 0, σ + Real.exp (α * s) * α * z) := by
        rw [hX]
        refine Prod.ext ?_ (Prod.ext rfl ?_)
        · simp only [map_add, map_smul, h2, smul_zero, add_zero, one_smul]
          rw [← h1]; abel
        · simp only
          linear_combination h3 + s * h4
      rw [a4]
      exact a3) t
  simpa using h

/-- The functional equation of `g` along the one-parameter group. -/
theorem flow_graph {g : Z → ℝ} {z₀ : Z} {hz : ‖z₀‖ = 1} {iso : Prop}
    {X : (Z × ℝ × ℝ) →L[ℝ] (Z × ℝ × ℝ)} (hmem : ∀ t : ℝ, exp (t • X) ∈ graphMonoid g z₀ hz iso)
    {Ω : Z →L[ℝ] Z} {p : Z} {α τ : ℝ}
    (hX : ∀ x u z, X (x, u, z) = (Ω x + u • p, 0, α * z + τ * u)) {x₀ q : Z} {κ σ : ℝ}
    (h1 : Ω x₀ + p = q) (h2 : Ω q = 0) (h3 : α * κ + τ = σ) (h4 : α * σ = 0) (t : ℝ) (x : Z) :
    g (x₀ + t • q + exp (t • Ω) x) = κ + t * σ + Real.exp (α * t) * (g (x₀ + x) - κ) := by
  have h := (hmem t).2.2.2.2.1 (x₀ + x)
  have h5 := flow_apply hX h1 h2 h3 h4 t x (g (x₀ + x) - κ)
  rw [add_sub_cancel] at h5
  rw [h5] at h
  exact h

/-- `exp (t Ω)` multiplies norms by `e^{ρ t}` if `⟨Ω x, x⟩ = ρ ‖x‖²`. -/
lemma norm_exp_apply {Ω : Z →L[ℝ] Z} {ρ : ℝ} (h : ∀ x, ⟪Ω x, x⟫ = ρ * ‖x‖ ^ 2) (t : ℝ) (x : Z) :
    ‖exp (t • Ω) x‖ = Real.exp (ρ * t) * ‖x‖ := by
  have h1 : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ => Real.exp (-(2 * ρ) * s) * ‖exp (s • Ω) x‖ ^ 2) 0 s := fun s => by
    have b1 := (hasDerivAt_exp_smul_const' Ω s).clm_apply (hasDerivAt_const s x)
    rw [map_zero, add_zero] at b1
    have b2 := b1.norm_sq
    have b3 := ((hasDerivAt_id s).const_mul (-(2 * ρ))).exp
    have b4 := b3.mul b2
    have h2 : ⟪exp (s • Ω) x, (Ω * exp (s • Ω)) x⟫ = ρ * ‖exp (s • Ω) x‖ ^ 2 := by
      rw [real_inner_comm]; exact h _
    rw [h2] at b4
    have b5 : Real.exp (-(2 * ρ) * id s) * (-(2 * ρ) * 1) * ‖exp (s • Ω) x‖ ^ 2 +
        Real.exp (-(2 * ρ) * id s) * (2 * (ρ * ‖exp (s • Ω) x‖ ^ 2)) = 0 := by ring
    rw [b5] at b4
    exact b4
  have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) t 0
  simp only [mul_zero, Real.exp_zero, one_mul, zero_smul, exp_zero, one_apply_eq_self] at h2
  have h3 : ‖exp (t • Ω) x‖ ^ 2 = (Real.exp (ρ * t) * ‖x‖) ^ 2 := by
    rw [mul_pow, ← h2, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
    have : ((2 : ℕ) : ℝ) * (ρ * t) + -(2 * ρ) * t = 0 := by push_cast; ring
    rw [this, Real.exp_zero, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h3

end RigidFunctions
