import Conjectures.FPPLimitShape.AhlbergHoffman.Infra.Convex.Basic
import Conjectures.LimitShapeCert
import Conjectures.LimitShapeNorm
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Support functions of planar sets

The support values in the integer directions determine a compact convex set. For the convex hull
of finitely many rational points they agree with the rational support values.
-/

namespace LimitShapes

open MeasureTheory ProbabilityTheory Filter Topology AhlbergHoffman AhlbergHoffman.Shape
open scoped NNReal ENNReal RealInnerProductSpace Pointwise

/-- The support function of a set in the plane. -/
noncomputable def supportFun (B : Set Plane) (v : Plane) : ℝ := sSup ((fun x => ⟪v, x⟫) '' B)

theorem continuous_inner_left (v : Plane) : Continuous fun x : Plane => ⟪v, x⟫ := by fun_prop

theorem inner_le_supportFun {B : Set Plane} (hB : IsCompact B) {x : Plane} (hx : x ∈ B)
    (v : Plane) : ⟪v, x⟫ ≤ supportFun B v :=
  le_csSup (hB.image (continuous_inner_left v)).bddAbove (Set.mem_image_of_mem _ hx)

theorem supportFun_le {B : Set Plane} (hB : B.Nonempty) {v : Plane} {c : ℝ}
    (h : ∀ x ∈ B, ⟪v, x⟫ ≤ c) : supportFun B v ≤ c :=
  csSup_le (hB.image _) (Set.forall_mem_image.2 h)

theorem exists_eq_supportFun {B : Set Plane} (hB : IsCompact B) (hne : B.Nonempty) (v : Plane) :
    ∃ x ∈ B, supportFun B v = ⟪v, x⟫ :=
  hB.exists_sSup_image_eq hne (continuous_inner_left v).continuousOn

theorem continuous_supportFun {B : Set Plane} (hB : IsCompact B) : Continuous (supportFun B) :=
  hB.continuous_sSup (f := fun v x : Plane => ⟪v, x⟫) (by
    change Continuous fun p : Plane × Plane => ⟪p.1, p.2⟫
    fun_prop)

/-- Support values in the integer directions determine whether one convex set lies in another. -/
theorem subset_of_supportFun_le {B C : Set Plane} (hB : IsCompact B) (hC : IsCompact C)
    (hne : C.Nonempty) (hconv : Convex ℝ C)
    (h : ∀ u : ℤ × ℤ, u ≠ 0 → supportFun B (toPlane u) ≤ supportFun C (toPlane u)) : B ⊆ C := by
  intro x hx
  by_contra hxC
  obtain ⟨f, s, hs, hfx⟩ := geometric_hahn_banach_closed_point hconv hC.isClosed hxC
  have hall : ∀ v : Plane, ⟪v, x⟫ ≤ supportFun C v := by
    refine eq_univ_of_rational (C := {v | ⟪v, x⟫ ≤ supportFun C v})
      (isClosed_le (by fun_prop) (continuous_supportFun hC)) fun z n hn => ?_
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    obtain ⟨y, hy, hyz⟩ := exists_eq_supportFun hC hne (toPlane z)
    have h1 : ⟪toPlane z, x⟫ ≤ ⟪toPlane z, y⟫ := by
      rcases eq_or_ne z 0 with rfl | hz
      · simp [toPlane_zero]
      · rw [← hyz]
        exact (inner_le_supportFun hB hx _).trans (h z hz)
    refine le_trans ?_ (inner_le_supportFun hC hy _)
    rw [real_inner_smul_left, real_inner_smul_left]
    gcongr
  set v := (InnerProductSpace.toDual ℝ Plane).symm f
  obtain ⟨y, hy, hyv⟩ := exists_eq_supportFun hC hne v
  have h1 := hall v
  rw [hyv, InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply] at h1
  exact absurd (hs y hy) (not_lt.2 (hfx.le.trans h1))

/-! ### Rational polygons -/

/-- A rational point of the plane. -/
noncomputable def ratPoint (v : ℚ × ℚ) : Plane := !₂[(v.1 : ℝ), (v.2 : ℝ)]

/-- The convex hull of finitely many rational points. -/
def polygon (P : List (ℚ × ℚ)) : Set Plane := convexHull ℝ (ratPoint '' {v | v ∈ P})

theorem inner_toPlane (u : ℤ × ℤ) (x : Plane) : ⟪toPlane u, x⟫ = u.1 * x 0 + u.2 * x 1 := by
  simp [toPlane, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem inner_ratPoint (u : ℤ × ℤ) (v : ℚ × ℚ) : ⟪toPlane u, ratPoint v⟫ = (dot u v : ℝ) := by
  rw [inner_toPlane]
  simp [ratPoint, dot]

theorem isCompact_polygon (P : List (ℚ × ℚ)) : IsCompact (polygon P) :=
  ((List.finite_toSet P).image ratPoint).isCompact_convexHull ℝ

theorem ratPoint_mem {P : List (ℚ × ℚ)} {v : ℚ × ℚ} (hv : v ∈ P) : ratPoint v ∈ polygon P :=
  subset_convexHull ℝ _ (Set.mem_image_of_mem _ hv)

theorem polygon_nonempty {P : List (ℚ × ℚ)} (hP : P ≠ []) : (polygon P).Nonempty :=
  ⟨_, ratPoint_mem (List.head_mem hP)⟩

theorem supportFun_polygon {P : List (ℚ × ℚ)} (hP : P ≠ []) (u : ℤ × ℤ) :
    supportFun (polygon P) (toPlane u) = (support P u : ℝ) := by
  refine le_antisymm (supportFun_le (polygon_nonempty hP) fun x hx => ?_) ?_
  · have hconv : Convex ℝ {y : Plane | ⟪toPlane u, y⟫ ≤ (support P u : ℝ)} :=
      convex_halfSpace_le (innerₛₗ ℝ (toPlane u)).isLinear _
    refine convexHull_min ?_ hconv hx
    rintro _ ⟨v, hv, rfl⟩
    rw [Set.mem_ofPred_eq, inner_ratPoint]
    exact_mod_cast dot_le_support hv u
  · obtain ⟨v, hv, h⟩ := exists_dot_eq_support hP u
    rw [h, ← inner_ratPoint]
    exact inner_le_supportFun (isCompact_polygon P) (ratPoint_mem hv) _

/-! ### Unit balls -/

/-- The unit ball of a norm on the plane. -/
def unitBall (μ : PlaneNorm) : Set Plane := {x | μ.1 x ≤ 1}

theorem isCompact_unitBall (μ : PlaneNorm) : IsCompact (unitBall μ) := by
  obtain ⟨c, hc, h⟩ := AhlbergHoffman.Convex.exists_pos_mul_norm_le μ.2
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_planeNorm μ) continuous_const)
    (isBounded_iff_forall_norm_le.2 ⟨1 / c, fun x hx => ?_⟩)
  rw [le_div_iff₀ hc, mul_comm]
  exact (h x).trans hx

theorem convex_unitBall (μ : PlaneNorm) : Convex ℝ (unitBall μ) := by
  have h := μ.1.convexOn.convex_le 1
  simpa [unitBall] using h

theorem unitBall_nonempty (μ : PlaneNorm) : (unitBall μ).Nonempty :=
  ⟨0, by simp [unitBall]⟩

theorem inner_le_mul (μ : PlaneNorm) (v x : Plane) :
    ⟪v, x⟫ ≤ supportFun (unitBall μ) v * μ.1 x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hpos : 0 < μ.1 x := lt_of_le_of_ne (apply_nonneg _ _) fun h => hx (μ.2 x h.symm)
  have h1 := inner_le_supportFun (isCompact_unitBall μ) (x := (μ.1 x)⁻¹ • x) (by
    rw [unitBall, Set.mem_ofPred_eq, map_smul_eq_mul, norm_inv, Real.norm_of_nonneg hpos.le,
      inv_mul_cancel₀ hpos.ne']) v
  rw [real_inner_smul_right, inv_mul_le_iff₀ hpos] at h1
  linarith

theorem supportFun_unitBall_pos (μ : PlaneNorm) {v : Plane} (hv : v ≠ 0) :
    0 < supportFun (unitBall μ) v := by
  have h1 := inner_le_mul μ v v
  have h2 : 0 < ⟪v, v⟫ := real_inner_self_pos.2 hv
  have h3 : 0 < μ.1 v := lt_of_le_of_ne (apply_nonneg _ _) fun h => hv (μ.2 v h.symm)
  exact pos_of_mul_pos_left (h2.trans_le h1) h3.le

/-- Scaling a lattice point to sup norm `R` and rounding gives a direction of sup norm `R`. -/
theorem exists_dir {z : ℤ × ℤ} (hz : z ≠ 0) (R : ℕ) : ∃ u e : ℤ × ℤ, supNorm u = R ∧
    (0 ≤ e.1 ∧ e.1 ≤ supNorm z) ∧ (0 ≤ e.2 ∧ e.2 ≤ supNorm z) ∧
    R * z.1 = supNorm z * u.1 + e.1 ∧ R * z.2 = supNorm z * u.2 + e.2 := by
  have hn : (0 : ℤ) < supNorm z := by
    by_contra hc
    refine hz ?_
    simp only [supNorm] at hc
    ext <;> simp <;> omega
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := supNorm_le_iff.1 (le_refl (supNorm z))
  have hmax : z.1 = supNorm z ∨ z.1 = -supNorm z ∨ z.2 = supNorm z ∨ z.2 = -supNorm z := by
    simp only [supNorm]; omega
  set n : ℤ := ((supNorm z : ℕ) : ℤ)
  have hb : ∀ t : ℤ, -n ≤ t → t ≤ n → -(R : ℤ) ≤ R * t / n ∧ R * t / n ≤ R := by
    intro t ht1 ht2
    have hR : (0 : ℤ) ≤ R := Int.natCast_nonneg R
    exact ⟨(Int.le_ediv_iff_mul_le hn).2 (by nlinarith), Int.ediv_le_of_le_mul hn (by nlinarith)⟩
  refine ⟨(R * z.1 / n, R * z.2 / n), (R * z.1 % n, R * z.2 % n), ?_,
    ⟨Int.emod_nonneg _ hn.ne', (Int.emod_lt_of_pos _ hn).le⟩,
    ⟨Int.emod_nonneg _ hn.ne', (Int.emod_lt_of_pos _ hn).le⟩,
    (Int.mul_ediv_add_emod _ _).symm, (Int.mul_ediv_add_emod _ _).symm⟩
  have b1 := hb z.1 h1 h2
  have b2 := hb z.2 h3 h4
  have hself : (R : ℤ) * n / n = R := Int.mul_ediv_cancel _ hn.ne'
  have hneg : (R : ℤ) * -n / n = -R := by
    rw [mul_neg, ← neg_mul, Int.mul_ediv_cancel _ hn.ne']
  have key : R * z.1 / n = R ∨ R * z.1 / n = -R ∨ R * z.2 / n = R ∨ R * z.2 / n = -R := by
    rcases hmax with h | h | h | h
    · exact Or.inl (by rw [h, hself])
    · exact Or.inr (Or.inl (by rw [h, hneg]))
    · exact Or.inr (Or.inr (Or.inl (by rw [h, hself])))
    · exact Or.inr (Or.inr (Or.inr (by rw [h, hneg])))
  simp only [supNorm]
  omega

/-- The numerical estimate behind the first inclusion: `(u₁, u₂)` is the direction `(z₁, z₂)`
scaled by `R / n` and rounded, and `(v₁, v₂)` is an extreme point for it. -/
theorem value_le {a b e n R S σ z₁ z₂ u₁ u₂ d₁ d₂ v₁ v₂ x₁ x₂ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (he0 : 0 < e) (he1 : 2 * e ≤ 1) (hn : 0 < n) (hR : 0 < R) (hbR : 3 * b ≤ e * a * R)
    (hσb : 2 * R ≤ b * σ) (hz1 : R * z₁ = n * u₁ + d₁) (hz2 : R * z₂ = n * u₂ + d₂)
    (hd1 : 0 ≤ d₁) (hd1' : d₁ ≤ n) (hd2 : 0 ≤ d₂) (hd2' : d₂ ≤ n)
    (hσ : σ = u₁ * v₁ + u₂ * v₂) (hS : z₁ * v₁ + z₂ * v₂ ≤ S)
    (hx : (1 - e) * (u₁ * x₁ + u₂ * x₂) ≤ σ) (c1 : -1 ≤ a * v₁) (c2 : -1 ≤ a * v₂)
    (c3 : a * ((1 - e) * x₁) ≤ 1) (c4 : a * ((1 - e) * x₂) ≤ 1) :
    (1 - 2 * e) * (z₁ * x₁ + z₂ * x₂) ≤ S := by
  have k1 : a * n * σ ≤ a * R * S + 2 * n := by
    have t1 : R * (z₁ * v₁ + z₂ * v₂) = n * σ + (d₁ * v₁ + d₂ * v₂) := by
      rw [hσ]; linear_combination v₁ * hz1 + v₂ * hz2
    have t2 : a * (R * (z₁ * v₁ + z₂ * v₂)) ≤ a * (R * S) := by gcongr
    have t3 := mul_le_mul_of_nonneg_left c1 hd1
    have t4 := mul_le_mul_of_nonneg_left c2 hd2
    rw [t1] at t2
    linarith
  have k2 : a * R * ((1 - e) * (z₁ * x₁ + z₂ * x₂)) ≤ a * n * σ + 2 * n := by
    have t1 : R * ((1 - e) * (z₁ * x₁ + z₂ * x₂)) = n * ((1 - e) * (u₁ * x₁ + u₂ * x₂)) +
        (d₁ * ((1 - e) * x₁) + d₂ * ((1 - e) * x₂)) := by
      linear_combination ((1 - e) * x₁) * hz1 + ((1 - e) * x₂) * hz2
    have t2 : a * n * ((1 - e) * (u₁ * x₁ + u₂ * x₂)) ≤ a * n * σ := by gcongr
    have t3 := mul_le_mul_of_nonneg_left c3 hd1
    have t4 := mul_le_mul_of_nonneg_left c4 hd2
    calc a * R * ((1 - e) * (z₁ * x₁ + z₂ * x₂))
        = a * (R * ((1 - e) * (z₁ * x₁ + z₂ * x₂))) := by ring
      _ = a * n * ((1 - e) * (u₁ * x₁ + u₂ * x₂)) + (d₁ * (a * ((1 - e) * x₁)) +
            d₂ * (a * ((1 - e) * x₂))) := by rw [t1]; ring
      _ ≤ _ := by linarith
  have hb0 : 0 < b := by
    refine lt_of_le_of_ne hb fun h0 => ?_
    rw [← h0, zero_mul] at hσb
    linarith
  have k3 : 6 * n ≤ e * (a * n * σ) := by
    have t1 : b * (6 * n) ≤ b * (e * (a * n * σ)) := by
      calc b * (6 * n) = 2 * n * (3 * b) := by ring
        _ ≤ 2 * n * (e * a * R) := by gcongr
        _ = e * a * n * (2 * R) := by ring
        _ ≤ e * a * n * (b * σ) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left t1 hb0
  have haR : 0 < a * R := by positivity
  have k4 : 4 * n ≤ e * (a * R * S) := by
    have t1 := mul_le_mul_of_nonneg_left k1 he0.le
    have t2 := mul_le_mul_of_nonneg_right he1 hn.le
    linarith
  have hS0 : 0 < S := by
    have h1 : 0 < e * (a * R) * S := by linarith
    exact pos_of_mul_pos_right h1 (by positivity)
  have k5 : (1 - e) * (z₁ * x₁ + z₂ * x₂) ≤ (1 + e) * S := by
    have h1 : a * R * ((1 - e) * (z₁ * x₁ + z₂ * x₂)) ≤ a * R * ((1 + e) * S) := by linarith
    exact le_of_mul_le_mul_left h1 haR
  generalize z₁ * x₁ + z₂ * x₂ = y at *
  rcases le_total y 0 with hy | hy
  · have h1 : (1 - 2 * e) * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hy
    linarith
  · have h1 : 0 ≤ e * e * y := by positivity
    have h2 : (1 + e) * ((1 - 2 * e) * y) ≤ (1 + e) * S := by linarith
    exact le_of_mul_le_mul_left h2 (by linarith)

/-- The unit ball of a norm and the polygon agree up to the factors `1 ± 2⁻ʳ`. -/
def Near (r : ℕ) (P : List (ℚ × ℚ)) (μ : PlaneNorm) : Prop :=
  (1 - (1 / 2 : ℝ) ^ r) • unitBall μ ⊆ polygon P ∧
    polygon P ⊆ (1 + (1 / 2 : ℝ) ^ r) • unitBall μ

theorem cast_prec (r : ℕ) : ((prec r : ℚ≥0) : ℝ) = (1 / 2) ^ r := by simp [prec]

theorem prec_succ (r : ℕ) : ((prec r : ℚ≥0) : ℝ) = 2 * (prec (r + 1) : ℚ≥0) := by
  rw [cast_prec, cast_prec, pow_succ]; ring

/-- **What a certificate says about the unit ball.** -/
theorem near_of_holds {j r : ℕ} {ν : ProbabilityMeasure ℝ≥0} (hν : moment ν ≤ j)
    {c : Certificate} (hc : ValidLow r c) (hT : Holds ν (toTest j r c)) {μ : PlaneNorm}
    (hμ : IsTimeConstant ν μ) : Near r c.1 μ := by
  obtain ⟨P, ⟨a, b, M, m, L, R⟩, ws⟩ := c
  have hm : moment ν < ∞ := hν.trans_lt (ENNReal.natCast_lt_top j)
  obtain ⟨h1, h2⟩ := certificate_sound hν hc hT hμ (hμ.le_mean hm)
  obtain ⟨hP, ha, -, -, hR, hbR, hs, hax, -⟩ := hc
  have hprec := prec_succ r
  have he1 : (0 : ℝ) ≤ 1 - prec (r + 1) := sub_nonneg.2 (by exact_mod_cast prec_le_one (r + 1))
  have he0 : (0 : ℝ) < prec (r + 1) := by exact_mod_cast prec_pos (r + 1)
  have hbR' : (3 : ℝ) * b ≤ (prec (r + 1) : ℚ≥0) * a * R := by exact_mod_cast hbR
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  rw [Near, ← cast_prec, hprec]
  set e : ℝ := ((prec (r + 1) : ℚ≥0) : ℝ)
  constructor
  · -- the values of the unit ball in the directions of the gauge
    have hdir : ∀ u ∈ dirs R, ∀ x ∈ unitBall μ, (1 - e) * ⟪toPlane u, x⟫ ≤ support P u := by
      intro u hu x hx
      have hsu : (0 : ℝ) < support P u := by exact_mod_cast (hs u hu).1
      have hall : ∀ x : Plane, (1 - e) * ⟪toPlane u, x⟫ ≤ support P u * μ.1 x := by
        refine eq_univ_of_rational (C := {x | (1 - e) * ⟪toPlane u, x⟫ ≤ support P u * μ.1 x})
          (isClosed_le (by fun_prop) ((continuous_planeNorm μ).const_mul _)) fun z n hn => ?_
        have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
        have hz : (1 - e) * ⟪toPlane u, toPlane z⟫ ≤ support P u * μ.1 (toPlane z) := by
          rcases eq_or_ne z 0 with rfl | hz
          · simp [toPlane_zero]
          · have h3 : ((idot u z : ℚ) : ℝ) ≤ support P u * (gauge R P z : ℚ≥0) := by
              exact_mod_cast idot_le hu (hs u hu).1 z
            have h4 : ⟪toPlane u, toPlane z⟫ = ((idot u z : ℚ) : ℝ) := by
              rw [inner_toPlane, toPlane_apply_zero, toPlane_apply_one]
              simp [idot]
            rw [h4]
            calc (1 - e) * ((idot u z : ℚ) : ℝ)
                ≤ (1 - e) * (support P u * (gauge R P z : ℚ≥0)) := by gcongr
              _ = support P u * ((1 - e) * (gauge R P z : ℚ≥0)) := by ring
              _ ≤ _ := by gcongr; exact h1 z hz
        rw [Set.mem_ofPred_eq, real_inner_smul_right, map_smul_eq_mul, norm_inv,
          Real.norm_natCast]
        calc (1 - e) * ((n : ℝ)⁻¹ * ⟪toPlane u, toPlane z⟫)
            = (n : ℝ)⁻¹ * ((1 - e) * ⟪toPlane u, toPlane z⟫) := by ring
          _ ≤ (n : ℝ)⁻¹ * (support P u * μ.1 (toPlane z)) := by gcongr
          _ = _ := by ring
      exact (hall x).trans (mul_le_of_le_one_right hsu.le hx)
    have haxis : ∀ u ∈ axes, (a : ℝ) * support P u ≤ 1 := fun u hu => by
      exact_mod_cast hax u hu
    rintro _ ⟨x, hx, rfl⟩
    refine subset_of_supportFun_le (isCompact_singleton (x := (1 - 2 * e) • x))
      (isCompact_polygon P) (polygon_nonempty hP) (convex_convexHull ℝ _) (fun z hz => ?_)
      (Set.mem_singleton _)
    rw [supportFun, Set.image_singleton, csSup_singleton, real_inner_smul_right]
    obtain ⟨u, d, hu, ⟨hd1, hd1'⟩, ⟨hd2, hd2'⟩, hz1, hz2⟩ := exists_dir hz R
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp only [supNorm, Prod.fst_zero, Prod.snd_zero, Int.natAbs_zero, max_self] at hu
      omega
    have hud : u ∈ dirs R := mem_dirs.2 ⟨hu0, hu.le⟩
    obtain ⟨v, hv, hvu⟩ := exists_dot_eq_support hP u
    have hn : (0 : ℝ) < supNorm z := by
      have : supNorm z ≠ 0 := by
        intro h
        refine hz ?_
        simp only [supNorm] at h
        ext <;> simp <;> omega
      exact Nat.cast_pos.2 (Nat.pos_of_ne_zero this)
    set S := supportFun (polygon P) (toPlane z)
    have hS : ⟪toPlane z, ratPoint v⟫ ≤ S :=
      inner_le_supportFun (isCompact_polygon P) (ratPoint_mem hv) _
    have hσ : (support P u : ℝ) = ⟪toPlane u, ratPoint v⟫ := by rw [hvu, inner_ratPoint]
    have hσb : (2 : ℝ) * R ≤ b * support P u := by
      have := (hs u hud).2
      rw [hu] at this
      exact_mod_cast this
    have hxu := hdir u hud x hx
    -- coordinates of `x` are at most `1/a` and coordinates of `v` are at least `-1/a`
    have hx3 := hdir (1, 0) (mem_dirs.2 ⟨by simp, by simpa [supNorm] using hR⟩) x hx
    have hx4 := hdir (0, 1) (mem_dirs.2 ⟨by simp, by simpa [supNorm] using hR⟩) x hx
    have hv1 : ((dot (-1, 0) v : ℚ) : ℝ) ≤ support P (-1, 0) := by
      exact_mod_cast dot_le_support hv (-1, 0)
    have hv2 : ((dot (0, -1) v : ℚ) : ℝ) ≤ support P (0, -1) := by
      exact_mod_cast dot_le_support hv (0, -1)
    have a1 := haxis (1, 0) (by simp [axes])
    have a2 := haxis (-1, 0) (by simp [axes])
    have a3 := haxis (0, 1) (by simp [axes])
    have a4 := haxis (0, -1) (by simp [axes])
    simp only [inner_toPlane, Int.cast_neg, Int.cast_one, Int.cast_zero, neg_mul, one_mul,
      zero_mul, add_zero, zero_add, dot, Rat.cast_neg] at hx3 hx4 hv1 hv2 hxu hσ hS ⊢
    have hr1 : (ratPoint v) 0 = (v.1 : ℝ) := by simp [ratPoint]
    have hr2 : (ratPoint v) 1 = (v.2 : ℝ) := by simp [ratPoint]
    rw [hr1, hr2] at hσ hS
    refine value_le (a := a) (b := b) (n := (supNorm z : ℕ)) (R := R) (u₁ := u.1) (u₂ := u.2)
      (d₁ := d.1) (d₂ := d.2) (v₁ := v.1) (v₂ := v.2) ha' (NNRat.cast_nonneg b) he0
      (by rw [← hprec]; exact_mod_cast prec_le_one r) hn hR' hbR' hσb (by exact_mod_cast hz1)
      (by exact_mod_cast hz2) (by exact_mod_cast hd1) (by exact_mod_cast hd1')
      (by exact_mod_cast hd2) (by exact_mod_cast hd2') hσ hS hxu ?_ ?_ ?_ ?_
    · have := mul_le_mul_of_nonneg_left hv1 ha'.le
      linarith
    · have := mul_le_mul_of_nonneg_left hv2 ha'.le
      linarith
    · exact (mul_le_mul_of_nonneg_left hx3 ha'.le).trans a1
    · exact (mul_le_mul_of_nonneg_left hx4 ha'.le).trans a3
  · have hball : polygon P ⊆ {x | μ.1 x ≤ 1 + 2 * e} := by
      refine convexHull_min ?_ (by simpa using μ.1.convexOn.convex_le (1 + 2 * e))
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨n, hn, z, hz1, hz2, hz⟩ := h2 v hv
      have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hzv : toPlane z = (n : ℝ) • ratPoint v := by
        have e1 : (z.1 : ℝ) = n * v.1 := by exact_mod_cast hz1
        have e2 : (z.2 : ℝ) = n * v.2 := by exact_mod_cast hz2
        ext i
        fin_cases i <;> simp [toPlane, ratPoint, e1, e2]
      rw [hzv, map_smul_eq_mul, Real.norm_natCast, hprec] at hz
      exact le_of_mul_le_mul_left hz hn'
    intro x hx
    have hpos : (0 : ℝ) < 1 + 2 * e := by linarith
    refine ⟨(1 + 2 * e)⁻¹ • x, ?_, smul_inv_smul₀ hpos.ne' x⟩
    rw [unitBall, Set.mem_ofPred_eq, map_smul_eq_mul, norm_inv, Real.norm_of_nonneg hpos.le,
      inv_mul_le_iff₀ hpos, mul_one]
    exact hball hx

/-- Inclusions up to a factor give inequalities for all support values. -/
theorem Near.support {r : ℕ} {P : List (ℚ × ℚ)} {μ : PlaneNorm} (h : Near r P μ) (v : Plane) :
    (1 - (1 / 2) ^ r) * supportFun (unitBall μ) v ≤ supportFun (polygon P) v ∧
      supportFun (polygon P) v ≤ (1 + (1 / 2) ^ r) * supportFun (unitBall μ) v := by
  constructor
  · obtain ⟨x, hx, hxv⟩ := exists_eq_supportFun (isCompact_unitBall μ) (unitBall_nonempty μ) v
    rw [hxv, ← real_inner_smul_right]
    exact inner_le_supportFun (isCompact_polygon P) (h.1 (Set.smul_mem_smul_set hx)) v
  · have hne : (polygon P).Nonempty := by
      obtain ⟨x, hx⟩ := unitBall_nonempty μ
      exact ⟨_, h.1 (Set.smul_mem_smul_set hx)⟩
    refine supportFun_le hne fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := h.2 hy
    change ⟪v, (1 + (1 / 2 : ℝ) ^ r) • x⟫ ≤ _
    rw [real_inner_smul_right]
    gcongr
    exact inner_le_supportFun (isCompact_unitBall μ) hx v

end LimitShapes
