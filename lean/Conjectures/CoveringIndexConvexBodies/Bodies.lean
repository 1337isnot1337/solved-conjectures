import Conjectures.CoveringIndexConvexBodies.Basic
import Mathlib.Analysis.Convex.Body
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Convex bodies with interior points

A `d`-dimensional convex body is a compact convex set with interior points in a real vector
space of dimension `d`. The predicate `IsBody` records these properties. The file also defines
the Banach–Mazur distance.
-/

open Set
open scoped Pointwise

namespace CoveringIndexConvexBodies

/-- The Euclidean space `ℝ ^ d`. -/
abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- A compact convex set with interior points. -/
structure IsBody {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] (K : Set V) :
    Prop where
  convex : Convex ℝ K
  compact : IsCompact K
  interior : (interior K).Nonempty

section

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {K : Set V} {L : Set W}

lemma IsBody.exists_cover (h : IsBody K) {l : ℝ} (hl : l ≠ 0) : ∃ t, IsTranslateCover l K t :=
  CoveringIndexConvexBodies.exists_cover h.compact h.interior hl

lemma IsBody.nonempty (h : IsBody K) : K.Nonempty := h.interior.mono interior_subset

lemma IsBody.prod (h : IsBody K) (h' : IsBody L) : IsBody (K ×ˢ L) :=
  ⟨h.convex.prod h'.convex, h.compact.prod h'.compact, by
    rw [interior_prod_eq]
    exact h.interior.prod h'.interior⟩

lemma IsBody.pi {k : ℕ} (h : IsBody K) : IsBody (univ.pi fun _ : Fin k => K) :=
  ⟨convex_pi fun _ _ => h.convex, isCompact_univ_pi fun _ => h.compact, by
    rw [interior_pi_set finite_univ]
    exact univ_pi_nonempty_iff.2 fun _ => h.interior⟩

lemma IsBody.image (h : IsBody K) (e : V ≃L[ℝ] W) : IsBody (e '' K) :=
  ⟨h.convex.linear_image e.toLinearEquiv.toLinearMap, h.compact.image e.continuous, by
    have : e '' _root_.interior K = _root_.interior (e '' K) := e.toHomeomorph.image_interior K
    rw [← this]
    exact h.interior.image e⟩

lemma isBody_closedBall [ProperSpace V] (x : V) : IsBody (Metric.closedBall x 1) :=
  ⟨convex_closedBall x 1, isCompact_closedBall x 1, ⟨x, Metric.ball_subset_interior_closedBall
    (Metric.mem_ball_self one_pos)⟩⟩

/-- `N_l(K) ≥ 1`, so `coin K ≥ 1`. -/
lemma IsBody.one_le_coin (h : IsBody K) : 1 ≤ coin K := by
  refine le_coin fun l hl _ => ?_
  have h1 : (1 : ℝ) ≤ covNum l K := by
    exact_mod_cast one_le_covNum (h.exists_cover hl.ne') h.nonempty
  linarith

lemma cube_eq_closedBall (m : ℕ) : cube m = Metric.closedBall 0 1 := by
  ext y
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  rfl

lemma isBody_cube (m : ℕ) : IsBody (cube m) := by
  rw [cube_eq_closedBall]
  exact isBody_closedBall 0

/-- A body as an element of Mathlib's `ConvexBody`. -/
def IsBody.toConvexBody (h : IsBody K) : ConvexBody V := ⟨K, h.convex, h.compact, h.nonempty⟩

@[simp] lemma IsBody.coe_toConvexBody (h : IsBody K) : (h.toConvexBody : Set V) = K := rfl

lemma ConvexBody.isBody (K : ConvexBody V) (h : (interior (K : Set V)).Nonempty) :
    IsBody (K : Set V) := ⟨K.convex, K.isCompact, h⟩

end

/-- The Banach–Mazur distance of two sets: the infimum of all `r ≥ 1` such that
`L - b ⊆ T (K - a) ⊆ r • (L - b)` for some `a ∈ K`, `b ∈ L` and some invertible linear `T`. -/
noncomputable def bmDist {V : Type*} [AddCommGroup V] [Module ℝ V] (K L : Set V) : ℝ :=
  sInf {r | 1 ≤ r ∧ ∃ a ∈ K, ∃ b ∈ L, ∃ T : V ≃ₗ[ℝ] V,
    (-b +ᵥ L) ⊆ T '' (-a +ᵥ K) ∧ T '' (-a +ᵥ K) ⊆ r • (-b +ᵥ L)}

/-- If `a • L ⊆ K ⊆ b • L` with `0 < a ≤ b` and both sets contain the origin, then the
Banach–Mazur distance of `K` and `L` is at most `b / a`. -/
lemma bmDist_le {V : Type*} [AddCommGroup V] [Module ℝ V] {K L : Set V} (hK : 0 ∈ K)
    (hL : 0 ∈ L) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (h1 : a • L ⊆ K) (h2 : K ⊆ b • L) :
    bmDist K L ≤ b / a := by
  refine csInf_le ⟨1, fun r hr => hr.1⟩ ⟨(one_le_div ha).2 hab, 0, hK, 0, hL,
    LinearEquiv.smulOfNeZero ℝ V a⁻¹ (inv_ne_zero ha.ne'), ?_, ?_⟩
  · simp only [neg_zero, zero_vadd]
    intro x hx
    exact ⟨a • x, h1 (smul_mem_smul_set hx), by simp [smul_smul, ha.ne']⟩
  · simp only [neg_zero, zero_vadd]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := h2 hx
    refine ⟨y, hy, ?_⟩
    simp only [LinearEquiv.smulOfNeZero_apply, smul_smul]
    congr 1
    ring

lemma exists_subset_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {M N : Set V}
    (hM : 0 ∈ interior M) (hN : Bornology.IsBounded N) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, c₀ ≤ c → N ⊆ c • M := by
  obtain ⟨r, hr, hrM⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hM)
  obtain ⟨R, hR⟩ := hN.exists_norm_le
  have hR0 : 0 < |R| + 1 := by positivity
  refine ⟨(|R| + 1) / r, by positivity, fun c hc x hx => ?_⟩
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  refine ⟨c⁻¹ • x, hrM ?_, by simp [smul_smul, hc0.ne']⟩
  rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hc0.le, inv_mul_lt_iff₀ hc0]
  rw [div_le_iff₀ hr] at hc
  linarith [hR x hx, le_abs_self R]

/-- For convex bodies the infimum in the definition of `bmDist` is over a nonempty set, so it is
at least one. -/
lemma IsBody.one_le_bmDist {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K L : Set V}
    (hK : IsBody K) (hL : IsBody L) : 1 ≤ bmDist K L := by
  refine le_csInf ?_ fun r hr => hr.1
  obtain ⟨a, ha⟩ := hK.interior
  obtain ⟨b, hb⟩ := hL.interior
  have h0 : ∀ {M : Set V} {x : V}, x ∈ _root_.interior M → 0 ∈ _root_.interior (-x +ᵥ M) := by
    intro M x hx
    rw [interior_vadd]
    exact ⟨x, hx, neg_add_cancel x⟩
  obtain ⟨c, hc, h1⟩ := exists_subset_smul (h0 ha) (hL.compact.vadd (-b)).isBounded
  obtain ⟨r, -, h2⟩ := exists_subset_smul (h0 hb) ((hK.compact.vadd (-a)).smul c).isBounded
  exact ⟨max r 1, le_max_right _ _, a, interior_subset ha, b, interior_subset hb,
    LinearEquiv.smulOfNeZero ℝ V c hc.ne', h1 c le_rfl, h2 _ (le_max_left _ _)⟩

end CoveringIndexConvexBodies
