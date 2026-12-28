import Conjectures.KrooNonsymmetricBodies.Balls
import Conjectures.KrooNonsymmetricBodies.Polytopes
import Conjectures.KrooNonsymmetricBodies.Smooth
import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-!
# Examples: balls that are not symmetric, boxes, triangles and half balls

The box `[-1, 2] ^ d` is a polytope as in Theorem 2, in every dimension `d ≥ 2`. Every triangle in
the plane with the origin in its interior also satisfies the hypotheses of Theorem 2. Every half
ball with the origin in its interior has a corner at a point `v` of the edge of its flat face with
`-v` outside the half ball, so Theorem 3 applies.
-/

open Filter Topology Set
open scoped RealInnerProductSpace

namespace KrooNonsymmetricBodies

variable {d : ℕ}

/-! ## Balls -/

lemma convex_unitBall (a : EuclideanSpace ℝ (Fin d)) : Convex ℝ (unitBall a) :=
  (convex_closedBall a 1).linear_preimage (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap

lemma isCompact_unitBall (a : EuclideanSpace ℝ (Fin d)) : IsCompact (unitBall a) := by
  rw [unitBall_eq_ellipsoid]; exact isCompact_ellipsoid _ _

lemma interior_unitBall_nonempty (a : EuclideanSpace ℝ (Fin d)) :
    (interior (unitBall a)).Nonempty := by
  refine ⟨a, mem_interior_iff_mem_nhds.2 ?_⟩
  exact (PiLp.continuous_toLp 2 _).continuousAt.preimage_mem_nhds
    (Metric.closedBall_mem_nhds a one_pos)

/-- A ball of radius one is symmetric about the origin only if its centre is the origin. -/
lemma neg_unitBall_ne {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) :
    -unitBall a ≠ unitBall a := by
  intro h
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  set x : EuclideanSpace ℝ (Fin d) := (1 + ‖a‖⁻¹) • a with hx
  have h1 : (x : Fin d → ℝ) ∈ unitBall a := by
    change x ∈ Metric.closedBall a 1
    rw [mem_closedBall_iff_norm, hx, add_smul, one_smul, add_sub_cancel_left, norm_smul, norm_inv,
      norm_norm, inv_mul_cancel₀ hn.ne']
  rw [← h, Set.mem_neg] at h1
  have h2 : -x ∈ Metric.closedBall a 1 := h1
  rw [mem_closedBall_iff_norm, show -x - a = -((2 + ‖a‖⁻¹) • a) by rw [hx]; module, norm_neg,
    norm_smul, Real.norm_of_nonneg (by positivity), add_mul, inv_mul_cancel₀ hn.ne'] at h2
  linarith

/-! ## A box -/

/-- The box `[-1, 2] ^ d` is the convex hull of its vertices. -/
lemma convexHull_boxVertices : convexHull ℝ (univ.pi fun _ : Fin d ↦ ({-1, 2} : Set ℝ)) =
    univ.pi fun _ ↦ Icc (-1) 2 := by
  rw [convexHull_pi]
  congr 1
  funext _
  rw [convexHull_pair, segment_eq_Icc (by norm_num)]

lemma zero_mem_interior_box : (0 : Fin d → ℝ) ∈ interior (univ.pi fun _ ↦ Icc (-1 : ℝ) 2) := by
  rw [interior_pi_set finite_univ]
  intro i _
  rw [interior_Icc]
  constructor <;> norm_num

lemma neg_box_ne (hd : 0 < d) : -(univ.pi fun _ : Fin d ↦ Icc (-1 : ℝ) 2) ≠
    univ.pi fun _ ↦ Icc (-1 : ℝ) 2 := by
  intro h
  have h1 : (fun _ ↦ 2 : Fin d → ℝ) ∈ univ.pi fun _ : Fin d ↦ Icc (-1 : ℝ) 2 :=
    fun i _ ↦ by constructor <;> norm_num
  rw [← h, Set.mem_neg] at h1
  have := (h1 ⟨0, hd⟩ trivial).1
  norm_num at this

/-! ## Triangles -/

/-- A triangle in the plane with an interior point at the origin is not symmetric. -/
lemma neg_triangle_ne {a b c : Fin 2 → ℝ}
    (h0 : (0 : Fin 2 → ℝ) ∈ interior (convexHull ℝ {a, b, c})) :
    -convexHull ℝ {a, b, c} ≠ convexHull ℝ {a, b, c} := by
  classical
  intro hsymm
  set K := convexHull ℝ {a, b, c} with hKdef
  have hfin : ({a, b, c} : Set (Fin 2 → ℝ)).Finite := by simp
  have hK : IsCompact K := hfin.isCompact_convexHull (𝕜 := ℝ)
  have hc : Convex ℝ K := convex_convexHull ℝ _
  obtain ⟨x, hx⟩ := hK.extremePoints_nonempty ⟨0, interior_subset h0⟩
  have hneg : ∀ y ∈ K.extremePoints ℝ, -y ∈ K.extremePoints ℝ := by
    intro y hy
    have h1 := image_extremePoints (LinearEquiv.neg ℝ : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) K
    have h2 : (LinearEquiv.neg ℝ : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) '' K = K := by
      conv_rhs => rw [← hsymm, ← image_neg_eq_neg]
      rfl
    rw [h2] at h1
    rw [← h1]
    exact ⟨y, hy, rfl⟩
  have hker : ∀ z : Fin 2 → ℝ, ∃ w : Fin 2 → ℝ, w ≠ 0 ∧ w ∉ Submodule.span ℝ {z} := by
    intro z
    by_contra! hcon
    have h1 : Submodule.span ℝ {z} = ⊤ := by
      refine Submodule.eq_top_iff'.2 fun w ↦ ?_
      rcases eq_or_ne w 0 with rfl | hw
      · exact zero_mem _
      · exact hcon w hw
    have h2 := finrank_span_le_card (R := ℝ) ({z} : Set (Fin 2 → ℝ))
    rw [h1, finrank_top, Module.finrank_fin_fun] at h2
    simp at h2
  have hne : ∀ y ∈ K.extremePoints ℝ, y ≠ -y := by
    intro y hy h
    have hy0 : y = 0 := self_eq_neg.1 h
    subst hy0
    obtain ⟨w, hw, -⟩ := hker 0
    have hx : ∀ u : Fin 2 → ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), t • u ∈ K := fun u ↦ by
      have h1 : ContinuousAt (fun t : ℝ ↦ t • u) 0 := by fun_prop
      exact h1.eventually_mem (by simpa using mem_interior_iff_mem_nhds.1 h0)
    obtain ⟨t, ⟨h1, h2⟩, ht⟩ := (((hx w).and (hx (-w))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin |>.exists
    have h3 := hy.2 h1 h2 ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    exact (smul_ne_zero (ne_of_gt ht) hw) h3
  have hE : ∀ y ∈ K.extremePoints ℝ, y = x ∨ y = -x := by
    intro y hy
    by_contra! hcon
    have hsub : ({x, -x, y, -y} : Finset (Fin 2 → ℝ)) ⊆ {a, b, c} := by
      intro z hz
      have : z ∈ K.extremePoints ℝ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        exacts [hx, hneg _ hx, hy, hneg _ hy]
      simpa using extremePoints_convexHull_subset this
    have h1 := Finset.card_le_card hsub
    have h2 : ({x, -x, y, -y} : Finset (Fin 2 → ℝ)).card = 4 := by
      have hx1 := hne x hx
      have hy1 := hne y hy
      have hxy : x ≠ -y := fun h ↦ hcon.2 (by rw [h, neg_neg])
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hy1]
      · simpa using ⟨fun h ↦ hcon.2 h.symm, fun h ↦ hcon.1 h.symm⟩
      · simpa using ⟨hx1, hcon.1.symm, hxy⟩
    have h3 : ({a, b, c} : Finset (Fin 2 → ℝ)).card ≤ 3 := Finset.card_le_three
    omega
  have hKspan : K ⊆ Submodule.span ℝ {x} := by
    rw [← closure_convexHull_extremePoints hK hc]
    refine closure_minimal (convexHull_min (fun y hy ↦ ?_) (Submodule.convex _))
      (Submodule.closed_of_finiteDimensional _)
    rcases hE y hy with rfl | rfl
    · exact Submodule.mem_span_singleton_self _
    · exact neg_mem (Submodule.mem_span_singleton_self _)
  obtain ⟨w, -, hw⟩ := hker x
  have h1 : ContinuousAt (fun t : ℝ ↦ t • w) 0 := by fun_prop
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), t • w ∈ K :=
    h1.eventually_mem (by simpa using mem_interior_iff_mem_nhds.1 h0)
  obtain ⟨t, h3, ht⟩ := ((h2.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    self_mem_nhdsWithin).exists
  exact hw ((Submodule.smul_mem_iff _ (ne_of_gt ht)).1 (hKspan h3))

/-- The boundary of a triangle in the plane with the origin in its interior does not have the
homogeneous approximation property. -/
theorem triangle_not_hasHomogeneousApproximation {a b c : Fin 2 → ℝ}
    (h0 : (0 : Fin 2 → ℝ) ∈ interior (convexHull ℝ {a, b, c})) :
    ¬ HasHomogeneousApproximation (frontier (convexHull ℝ {a, b, c})) :=
  polytope_not_hasHomogeneousApproximation le_rfl (by simp) h0 (neg_triangle_ne h0)

/-! ## Half balls -/

/-- The half ball `{x | |x - c| ≤ 1, ⟪u, x - c⟫ ≥ 0}` with centre `c` and inner normal `u` of its
flat face. The normal is a unit vector in the theorems below. -/
def halfBall (c u : EuclideanSpace ℝ (Fin d)) : Set (Fin d → ℝ) :=
  WithLp.toLp 2 ⁻¹' (Metric.closedBall c 1 ∩ {x | 0 ≤ ⟪u, x - c⟫})

/-- Every half ball with the origin in its interior, in dimension `d ≥ 2`, has a corner at a point
`v` with `-v` outside the half ball. So the constant `1` is not a limit of sums of homogeneous
polynomials of degrees `n` and `n + 1` on its boundary. -/
theorem halfBall_not_isPairLimit_one (hd : 2 ≤ d) {c u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (h0 : (0 : Fin d → ℝ) ∈ interior (halfBall c u)) :
    ¬ IsPairLimit (frontier (halfBall c u)) (fun n ↦ n) fun _ ↦ 1 := by
  set K := halfBall c u with hKdef
  have hconv : Convex ℝ K := by
    refine Convex.linear_preimage (𝕜 := ℝ) ?_
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
    refine (convex_closedBall c 1).inter fun x hx y hy a b ha hb hab ↦ ?_
    have h1 : a • x + b • y - c = a • (x - c) + b • (y - c) := by
      obtain rfl : b = 1 - a := by linarith
      module
    change 0 ≤ ⟪u, a • x + b • y - c⟫
    rw [h1, inner_add_right, inner_smul_right, inner_smul_right]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hcomp : IsCompact K := by
    refine (isCompact_unitBall c).of_isClosed_subset ?_ fun x hx ↦ hx.1
    refine IsClosed.preimage (PiLp.continuous_toLp 2 _) (Metric.isClosed_closedBall.inter ?_)
    exact isClosed_le continuous_const (by fun_prop)
  -- small multiples of every vector lie in `K`
  have hsmall : ∀ w : EuclideanSpace ℝ (Fin d), ∃ t : ℝ, 0 < t ∧
      ‖t • w - c‖ ≤ 1 ∧ 0 ≤ ⟪u, t • w - c⟫ := by
    intro w
    have h1 : ContinuousAt (fun t : ℝ ↦ t • (w : Fin d → ℝ)) 0 := by fun_prop
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), t • (w : Fin d → ℝ) ∈ K :=
      h1.eventually_mem (by simpa using mem_interior_iff_mem_nhds.1 h0)
    obtain ⟨t, h3, ht⟩ := ((h2.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
      self_mem_nhdsWithin).exists
    exact ⟨t, ht, mem_closedBall_iff_norm.1 h3.1, h3.2⟩
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hα : 0 < -⟪u, c⟫ := by
    obtain ⟨t, ht, -, h2⟩ := hsmall (-u)
    rw [inner_sub_right, inner_smul_right, inner_neg_right, huu] at h2
    linarith
  have hc0 : c ≠ 0 := by rintro rfl; simp at hα
  -- a unit vector `e` orthogonal to `u` with `⟪c, e⟫ ≥ 0`
  obtain ⟨e, he, hue, hce⟩ : ∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 ∧ ⟪u, e⟫ = 0 ∧ 0 ≤ ⟪c, e⟫ := by
    obtain ⟨w, hw, hw0⟩ : ∃ w : EuclideanSpace ℝ (Fin d), ⟪u, w⟫ = 0 ∧ w ≠ 0 := by
      by_contra! hcon
      have h1 := (innerSL ℝ u).toLinearMap.finrank_range_add_finrank_ker
      have h2 : (innerSL ℝ u).toLinearMap.ker = ⊥ :=
        (Submodule.eq_bot_iff _).2 fun w hw ↦ hcon w hw
      have h3 := Submodule.finrank_le (innerSL ℝ u).toLinearMap.range
      rw [h2, finrank_bot, finrank_euclideanSpace_fin] at h1
      rw [Module.finrank_self] at h3
      omega
    have hn := norm_ne_zero_iff.2 hw0
    have h1 : ‖‖w‖⁻¹ • w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    rcases le_total 0 ⟪c, ‖w‖⁻¹ • w⟫ with h | h
    · exact ⟨_, h1, by rw [inner_smul_right, hw, mul_zero], h⟩
    · exact ⟨-(‖w‖⁻¹ • w), by rwa [norm_neg], by rw [inner_neg_right, inner_smul_right, hw]; simp,
        by rw [inner_neg_right]; linarith⟩
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hcs : ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ 1 → ⟪e, y⟫ ≤ 1 := fun y hy ↦
    (real_inner_le_norm e y).trans (by rw [he, one_mul]; exact hy)
  have hβ : 0 < 1 + ⟪e, c⟫ := by
    obtain ⟨t, ht, h1, -⟩ := hsmall e
    have := hcs _ h1
    rw [inner_sub_right, inner_smul_right, hee] at this
    linarith
  -- the two supporting functionals
  set T : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((EuclideanSpace.equiv (Fin d) ℝ).symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))
  set l₁ : (Fin d → ℝ) →L[ℝ] ℝ := (-(-⟪u, c⟫)⁻¹) • (innerSL ℝ u).comp T
  set l₂ : (Fin d → ℝ) →L[ℝ] ℝ := (1 + ⟪e, c⟫)⁻¹ • (innerSL ℝ e).comp T
  have hl₁a : ∀ x : Fin d → ℝ, l₁ x = -(-⟪u, c⟫)⁻¹ * ⟪u, WithLp.toLp 2 x⟫ := fun x ↦ rfl
  have hl₂a : ∀ x : Fin d → ℝ, l₂ x = (1 + ⟪e, c⟫)⁻¹ * ⟪e, WithLp.toLp 2 x⟫ := fun x ↦ rfl
  set v : Fin d → ℝ := ((c + e : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ)
  have hvT : WithLp.toLp 2 v = c + e := rfl
  refine not_isPairLimit_one_of_corner (v := v) (l₁ := l₁) (l₂ := l₂) hconv hcomp h0
    ⟨?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hvT, mem_closedBall_iff_norm, add_sub_cancel_left, he]
  · change 0 ≤ ⟪u, WithLp.toLp 2 v - c⟫
    rw [hvT, add_sub_cancel_left, hue]
  · intro h
    have h1 : WithLp.toLp 2 (-v) ∈ Metric.closedBall c 1 := h.1
    rw [WithLp.toLp_neg, hvT, mem_closedBall_iff_norm,
      show -(c + e) - c = -((2 : ℝ) • c + e) by module, norm_neg] at h1
    have h2 : ‖(2 : ℝ) • c + e‖ ^ 2 ≤ 1 := by
      have := norm_nonneg ((2 : ℝ) • c + e)
      nlinarith
    rw [norm_add_sq_real, inner_smul_left, norm_smul, he] at h2
    have h3 := norm_pos_iff.2 hc0
    norm_num at h2
    nlinarith
  · intro h
    have h1 := congrArg (fun l : (Fin d → ℝ) →L[ℝ] ℝ ↦ l (u : Fin d → ℝ)) h
    simp only [hl₁a, hl₂a, WithLp.toLp_ofLp, huu, real_inner_comm u e, hue] at h1
    have := inv_pos.2 hα
    linarith
  · rw [hl₁a, hvT, inner_add_right, hue, add_zero, neg_mul, ← mul_neg, inv_mul_cancel₀ hα.ne']
  · rw [hl₂a, hvT, inner_add_right, hee, add_comm ⟪e, c⟫, inv_mul_cancel₀ hβ.ne']
  · intro x hx
    have h1 : 0 ≤ ⟪u, WithLp.toLp 2 x - c⟫ := hx.2
    rw [inner_sub_right] at h1
    rw [hl₁a, neg_mul, ← mul_neg, inv_mul_le_one₀ hα]
    linarith
  · intro x hx
    have h1 := hcs _ (mem_closedBall_iff_norm.1 hx.1)
    rw [inner_sub_right] at h1
    rw [hl₂a, inv_mul_le_one₀ hβ]
    linarith

/-- The boundary of a half ball with the origin in its interior, in dimension `d ≥ 2`, does not have
the homogeneous approximation property. -/
theorem halfBall_not_hasHomogeneousApproximation (hd : 2 ≤ d) {c u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (h0 : (0 : Fin d → ℝ) ∈ interior (halfBall c u)) :
    ¬ HasHomogeneousApproximation (frontier (halfBall c u)) :=
  fun h ↦ halfBall_not_isPairLimit_one hd hu h0 (h _ continuousOn_const)

/-- If two different linear functionals attain their maximum over a closed set `K` at `v`, with
value one, then the boundary of `K` is not a `C^∞` hypersurface near `v`. -/
theorem not_isSmoothHypersurfaceNear_of_corner {K : Set (Fin d → ℝ)} (hK : IsClosed K)
    {v : Fin d → ℝ} {l₁ l₂ : (Fin d → ℝ) →L[ℝ] ℝ} (hne : l₁ ≠ l₂) (h1 : l₁ v = 1) (h2 : l₂ v = 1)
    (hl₁ : ∀ x ∈ K, l₁ x ≤ 1) (hl₂ : ∀ x ∈ K, l₂ x ≤ 1) :
    ¬ IsSmoothHypersurfaceNear (frontier K) v := by
  rintro ⟨hv, U, hU, hvU, φ, hφ, hφ', hS⟩
  have hφv : φ v = 0 := (hS v hvU).1 hv
  have hstrict : HasStrictFDerivAt φ (fderiv ℝ φ v) v :=
    (hφ.contDiffAt (hU.mem_nhds hvU)).hasStrictFDerivAt (by simp)
  have key : ∀ l : (Fin d → ℝ) →L[ℝ] ℝ, l v = 1 → (∀ x ∈ K, l x ≤ 1) →
      ∃ a : ℝ, l = a • fderiv ℝ φ v := by
    intro l hlv hl
    have hmax : IsLocalMaxOn l {x | φ x = φ v} v := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hvU)]
        with x hx hxU
      rw [hlv]
      exact hl x (hK.frontier_subset ((hS x hxU).2 (hx.trans hφv)))
    obtain ⟨a, b, hab, h⟩ := IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt_1d
      (Or.inr hmax) hstrict l.hasStrictFDerivAt
    have hb : b ≠ 0 := by
      rintro rfl
      rw [zero_smul, add_zero, smul_eq_zero] at h
      exact h.elim (fun ha ↦ hab (by rw [ha]; rfl)) (hφ' v hvU)
    refine ⟨-(b⁻¹ * a), ?_⟩
    ext x
    have h3 : a * fderiv ℝ φ v x + b * l x = 0 := congrArg (fun m : (Fin d → ℝ) →L[ℝ] ℝ ↦ m x) h
    change l x = -(b⁻¹ * a) * fderiv ℝ φ v x
    field_simp
    linarith
  obtain ⟨a, ha⟩ := key l₁ h1 hl₁
  obtain ⟨b, hb⟩ := key l₂ h2 hl₂
  have ha1 : a * fderiv ℝ φ v v = 1 := by rw [← h1, ha]; rfl
  have hb1 : b * fderiv ℝ φ v v = 1 := by rw [← h2, hb]; rfl
  have hne0 : fderiv ℝ φ v v ≠ 0 := fun h ↦ by rw [h, mul_zero] at ha1; exact zero_ne_one ha1
  exact hne (by rw [ha, hb, mul_right_cancel₀ hne0 (ha1.trans hb1.symm)])

/-- Every half ball `K` with the origin in its interior, in dimension `d ≥ 2`, has a point `v` with
`-v ∉ K` at which two different linear functionals attain their maximum over `K`, with value one. -/
theorem exists_halfBall_corner (hd : 2 ≤ d) {c u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (h0 : (0 : Fin d → ℝ) ∈ interior (halfBall c u)) :
    ∃ (v : Fin d → ℝ) (l₁ l₂ : (Fin d → ℝ) →L[ℝ] ℝ), v ∈ halfBall c u ∧ -v ∉ halfBall c u ∧
      l₁ ≠ l₂ ∧ l₁ v = 1 ∧ l₂ v = 1 ∧ (∀ x ∈ halfBall c u, l₁ x ≤ 1) ∧
      ∀ x ∈ halfBall c u, l₂ x ≤ 1 := by
  set K := halfBall c u with hKdef
  -- small multiples of every vector lie in `K`
  have hsmall : ∀ w : EuclideanSpace ℝ (Fin d), ∃ t : ℝ, 0 < t ∧
      ‖t • w - c‖ ≤ 1 ∧ 0 ≤ ⟪u, t • w - c⟫ := by
    intro w
    have h1 : ContinuousAt (fun t : ℝ ↦ t • (w : Fin d → ℝ)) 0 := by fun_prop
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), t • (w : Fin d → ℝ) ∈ K :=
      h1.eventually_mem (by simpa using mem_interior_iff_mem_nhds.1 h0)
    obtain ⟨t, h3, ht⟩ := ((h2.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
      self_mem_nhdsWithin).exists
    exact ⟨t, ht, mem_closedBall_iff_norm.1 h3.1, h3.2⟩
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hα : 0 < -⟪u, c⟫ := by
    obtain ⟨t, ht, -, h2⟩ := hsmall (-u)
    rw [inner_sub_right, inner_smul_right, inner_neg_right, huu] at h2
    linarith
  have hc0 : c ≠ 0 := by rintro rfl; simp at hα
  -- a unit vector `e` orthogonal to `u` with `⟪c, e⟫ ≥ 0`
  obtain ⟨e, he, hue, hce⟩ : ∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 ∧ ⟪u, e⟫ = 0 ∧ 0 ≤ ⟪c, e⟫ := by
    obtain ⟨w, hw, hw0⟩ : ∃ w : EuclideanSpace ℝ (Fin d), ⟪u, w⟫ = 0 ∧ w ≠ 0 := by
      by_contra! hcon
      have h1 := (innerSL ℝ u).toLinearMap.finrank_range_add_finrank_ker
      have h2 : (innerSL ℝ u).toLinearMap.ker = ⊥ :=
        (Submodule.eq_bot_iff _).2 fun w hw ↦ hcon w hw
      have h3 := Submodule.finrank_le (innerSL ℝ u).toLinearMap.range
      rw [h2, finrank_bot, finrank_euclideanSpace_fin] at h1
      rw [Module.finrank_self] at h3
      omega
    have hn := norm_ne_zero_iff.2 hw0
    have h1 : ‖‖w‖⁻¹ • w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    rcases le_total 0 ⟪c, ‖w‖⁻¹ • w⟫ with h | h
    · exact ⟨_, h1, by rw [inner_smul_right, hw, mul_zero], h⟩
    · exact ⟨-(‖w‖⁻¹ • w), by rwa [norm_neg], by rw [inner_neg_right, inner_smul_right, hw]; simp,
        by rw [inner_neg_right]; linarith⟩
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hcs : ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ 1 → ⟪e, y⟫ ≤ 1 := fun y hy ↦
    (real_inner_le_norm e y).trans (by rw [he, one_mul]; exact hy)
  have hβ : 0 < 1 + ⟪e, c⟫ := by
    obtain ⟨t, ht, h1, -⟩ := hsmall e
    have := hcs _ h1
    rw [inner_sub_right, inner_smul_right, hee] at this
    linarith
  -- the two supporting functionals
  set T : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((EuclideanSpace.equiv (Fin d) ℝ).symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))
  set l₁ : (Fin d → ℝ) →L[ℝ] ℝ := (-(-⟪u, c⟫)⁻¹) • (innerSL ℝ u).comp T
  set l₂ : (Fin d → ℝ) →L[ℝ] ℝ := (1 + ⟪e, c⟫)⁻¹ • (innerSL ℝ e).comp T
  have hl₁a : ∀ x : Fin d → ℝ, l₁ x = -(-⟪u, c⟫)⁻¹ * ⟪u, WithLp.toLp 2 x⟫ := fun x ↦ rfl
  have hl₂a : ∀ x : Fin d → ℝ, l₂ x = (1 + ⟪e, c⟫)⁻¹ * ⟪e, WithLp.toLp 2 x⟫ := fun x ↦ rfl
  set v : Fin d → ℝ := ((c + e : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ)
  have hvT : WithLp.toLp 2 v = c + e := rfl
  refine ⟨v, l₁, l₂, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hvT, mem_closedBall_iff_norm, add_sub_cancel_left, he]
  · change 0 ≤ ⟪u, WithLp.toLp 2 v - c⟫
    rw [hvT, add_sub_cancel_left, hue]
  · intro h
    have h1 : WithLp.toLp 2 (-v) ∈ Metric.closedBall c 1 := h.1
    rw [WithLp.toLp_neg, hvT, mem_closedBall_iff_norm,
      show -(c + e) - c = -((2 : ℝ) • c + e) by module, norm_neg] at h1
    have h2 : ‖(2 : ℝ) • c + e‖ ^ 2 ≤ 1 := by
      have := norm_nonneg ((2 : ℝ) • c + e)
      nlinarith
    rw [norm_add_sq_real, inner_smul_left, norm_smul, he] at h2
    have h3 := norm_pos_iff.2 hc0
    norm_num at h2
    nlinarith
  · intro h
    have h1 := congrArg (fun l : (Fin d → ℝ) →L[ℝ] ℝ ↦ l (u : Fin d → ℝ)) h
    simp only [hl₁a, hl₂a, WithLp.toLp_ofLp, huu, real_inner_comm u e, hue] at h1
    have := inv_pos.2 hα
    linarith
  · rw [hl₁a, hvT, inner_add_right, hue, add_zero, neg_mul, ← mul_neg, inv_mul_cancel₀ hα.ne']
  · rw [hl₂a, hvT, inner_add_right, hee, add_comm ⟪e, c⟫, inv_mul_cancel₀ hβ.ne']
  · intro x hx
    have h1 : 0 ≤ ⟪u, WithLp.toLp 2 x - c⟫ := hx.2
    rw [inner_sub_right] at h1
    rw [hl₁a, neg_mul, ← mul_neg, inv_mul_le_one₀ hα]
    linarith
  · intro x hx
    have h1 := hcs _ (mem_closedBall_iff_norm.1 hx.1)
    rw [inner_sub_right] at h1
    rw [hl₂a, inv_mul_le_one₀ hβ]
    linarith

/-- The remark at the end of the written proof: the boundary of a half ball `K` with the origin in
its interior, in dimension `d ≥ 2`, has a point `v` with `-v ∉ K` near which it is not a `C^∞`
hypersurface. -/
theorem exists_halfBall_not_isSmoothHypersurfaceNear (hd : 2 ≤ d)
    {c u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (h0 : (0 : Fin d → ℝ) ∈ interior (halfBall c u)) :
    ∃ v ∈ frontier (halfBall c u), -v ∉ halfBall c u ∧
      ¬ IsSmoothHypersurfaceNear (frontier (halfBall c u)) v := by
  obtain ⟨v, l₁, l₂, hv, hv', hne, h1, h2, hl₁, hl₂⟩ := exists_halfBall_corner hd hu h0
  have hclosed : IsClosed (halfBall c u) :=
    (Metric.isClosed_closedBall.inter (isClosed_le continuous_const (by fun_prop))).preimage
      (PiLp.continuous_toLp 2 _)
  refine ⟨v, ⟨subset_closure hv, fun hint ↦ ?_⟩, hv',
    not_isSmoothHypersurfaceNear_of_corner hclosed hne h1 h2 hl₁ hl₂⟩
  have hc : ContinuousAt (fun t : ℝ ↦ t • v) 1 := by fun_prop
  have h3 : ∀ᶠ t in 𝓝 (1 : ℝ), t • v ∈ halfBall c u :=
    hc.eventually_mem (by simpa using mem_interior_iff_mem_nhds.1 hint)
  obtain ⟨t, h4, ht⟩ := ((h3.filter_mono (nhdsWithin_le_nhds (s := Ioi 1))).and
    self_mem_nhdsWithin).exists
  have h5 := hl₁ _ h4
  rw [map_smul, h1, smul_eq_mul, mul_one] at h5
  exact absurd ht (not_lt.2 h5)

end KrooNonsymmetricBodies
