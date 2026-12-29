import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Circumcenter
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Distinct circumradii: definitions and coordinates

The real Euclidean plane is `ℂ` with its usual distance. `radii P` is the set of circumradii of
the noncollinear triples of `P`, and `Admissible P` says that no line and no circle contains `P`.
-/

namespace ErdosBalogDistinctCircumradii

open Finset

noncomputable section

/-- No line contains all of `P` and no circle contains all of `P`. -/
def Admissible (P : Finset ℂ) : Prop :=
  ¬ Collinear ℝ (P : Set ℂ) ∧ ¬ EuclideanGeometry.Cospherical (P : Set ℂ)

/-- The set of circumradii of the noncollinear triples of `P`. -/
def radii (P : Finset ℂ) : Set ℝ :=
  {r | 0 < r ∧ ∃ x ∈ P, ∃ y ∈ P, ∃ z ∈ P,
    ¬ Collinear ℝ ({x, y, z} : Set ℂ) ∧
    ∃ c : ℂ, dist x c = r ∧ dist y c = r ∧ dist z c = r}

/-- The number `R(P)` of distinct circumradii. The set `radii P` is always finite, see
`radii_finite`. -/
def radiusCount (P : Finset ℂ) : ℕ := (radii P).ncard

/-- Twice the signed area of the triangle `x y z`. -/
def det (x y z : ℂ) : ℝ :=
  (y.re - x.re) * (z.im - x.im) - (y.im - x.im) * (z.re - x.re)

theorem collinear_iff (x y z : ℂ) : Collinear ℝ ({x, y, z} : Set ℂ) ↔ det x y z = 0 := by
  rw [collinear_iff_of_mem (p₀ := x) (by simp)]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨r, hr⟩ := hv y (by simp)
    obtain ⟨s, hs⟩ := hv z (by simp)
    subst hr hs
    simp only [det, vadd_eq_add, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  · intro h
    by_cases hxy : y = x
    · subst hxy
      refine ⟨z - y, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    · refine ⟨y - x, ?_⟩
      have hn : (y.re - x.re) ^ 2 + (y.im - x.im) ^ 2 ≠ 0 := by
        intro h0
        apply hxy
        have h1 : y.re - x.re = 0 := by nlinarith [sq_nonneg (y.re - x.re), sq_nonneg (y.im - x.im)]
        have h2 : y.im - x.im = 0 := by nlinarith [sq_nonneg (y.re - x.re), sq_nonneg (y.im - x.im)]
        exact Complex.ext (by linarith) (by linarith)
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · refine ⟨((y.re - x.re) * (p.re - x.re) + (y.im - x.im) * (p.im - x.im)) /
          ((y.re - x.re) ^ 2 + (y.im - x.im) ^ 2), ?_⟩
        unfold det at h
        apply Complex.ext
        · simp only [vadd_eq_add, Complex.add_re, Complex.real_smul,
            Complex.re_ofReal_mul, Complex.sub_re]
          field_simp
          linear_combination (-(y.im - x.im)) * h
        · simp only [vadd_eq_add, Complex.add_im, Complex.real_smul,
            Complex.im_ofReal_mul, Complex.sub_im]
          field_simp
          linear_combination ((y.re - x.re)) * h

theorem dist_sq (x c : ℂ) : dist x c ^ 2 = (x.re - c.re) ^ 2 + (x.im - c.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

theorem dist_eq_iff (x c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    dist x c = r ↔ (x.re - c.re) ^ 2 + (x.im - c.im) ^ 2 = r ^ 2 := by
  rw [← dist_sq, sq_eq_sq₀ dist_nonneg hr]

/-- Two circles through the same noncollinear triple have the same center. -/
theorem center_unique {x y z c c' : ℂ} {r r' : ℝ} (h : det x y z ≠ 0)
    (hx : dist x c = r) (hy : dist y c = r) (hz : dist z c = r)
    (hx' : dist x c' = r') (hy' : dist y c' = r') (hz' : dist z c' = r') : c = c' := by
  have e1 := dist_sq x c; have e2 := dist_sq y c; have e3 := dist_sq z c
  have e1' := dist_sq x c'; have e2' := dist_sq y c'; have e3' := dist_sq z c'
  rw [hx] at e1; rw [hy] at e2; rw [hz] at e3
  rw [hx'] at e1'; rw [hy'] at e2'; rw [hz'] at e3'
  have a1 : (y.re - x.re) * (c.re - c'.re) + (y.im - x.im) * (c.im - c'.im) = 0 := by
    linear_combination (1 / 2) * (e2 - e1) - (1 / 2) * (e2' - e1')
  have a2 : (z.re - x.re) * (c.re - c'.re) + (z.im - x.im) * (c.im - c'.im) = 0 := by
    linear_combination (1 / 2) * (e3 - e1) - (1 / 2) * (e3' - e1')
  unfold det at h
  apply Complex.ext
  · have : ((y.re - x.re) * (z.im - x.im) - (y.im - x.im) * (z.re - x.re)) *
        (c.re - c'.re) = 0 := by
      linear_combination (z.im - x.im) * a1 - (y.im - x.im) * a2
    have := (mul_eq_zero.mp this).resolve_left h
    linarith
  · have : ((y.re - x.re) * (z.im - x.im) - (y.im - x.im) * (z.re - x.re)) *
        (c.im - c'.im) = 0 := by
      linear_combination (y.re - x.re) * a2 - (z.re - x.re) * a1
    have := (mul_eq_zero.mp this).resolve_left h
    linarith

theorem radius_unique {x y z c c' : ℂ} {r r' : ℝ} (h : det x y z ≠ 0)
    (hx : dist x c = r) (hy : dist y c = r) (hz : dist z c = r)
    (hx' : dist x c' = r') (hy' : dist y c' = r') (hz' : dist z c' = r') : r = r' := by
  rw [← hx, ← hx', center_unique h hx hy hz hx' hy' hz']

/-- Membership in the radius set, with noncollinearity as a determinant. -/
theorem mem_radii {P : Finset ℂ} {r : ℝ} : r ∈ radii P ↔ 0 < r ∧ ∃ x ∈ P, ∃ y ∈ P, ∃ z ∈ P,
    det x y z ≠ 0 ∧ ∃ c : ℂ, dist x c = r ∧ dist y c = r ∧ dist z c = r := by
  simp only [radii, Set.mem_ofPred_eq, collinear_iff, ne_eq]

theorem radii_finite (P : Finset ℂ) : (radii P).Finite := by
  classical
  let f : ℂ × ℂ × ℂ → ℝ := fun t =>
    if h : ∃ r : ℝ, ∃ c : ℂ, dist t.1 c = r ∧ dist t.2.1 c = r ∧ dist t.2.2 c = r
    then h.choose else 0
  refine ((P ×ˢ P ×ˢ P).image f).finite_toSet.subset ?_
  intro r hr
  obtain ⟨-, x, hx, y, hy, z, hz, hd, c, h1, h2, h3⟩ := mem_radii.mp hr
  have hex : ∃ r : ℝ, ∃ c : ℂ, dist x c = r ∧ dist y c = r ∧ dist z c = r := ⟨r, c, h1, h2, h3⟩
  rw [mem_coe, mem_image]
  refine ⟨(x, y, z), by simp [hx, hy, hz], ?_⟩
  obtain ⟨c', h1', h2', h3'⟩ := hex.choose_spec
  have : f (x, y, z) = hex.choose := dite_eq_left hex
  rw [this]
  exact radius_unique hd h1' h2' h3' h1 h2 h3

/-- `radii P` is the set of Mathlib circumradii of the triangles with vertices in `P`. -/
theorem radii_eq_circumradius (P : Finset ℂ) :
    radii P = {r | ∃ T : Affine.Triangle ℝ ℂ, (∀ i, T.points i ∈ P) ∧ T.circumradius = r} := by
  ext r
  constructor
  · rintro ⟨-, x, hx, y, hy, z, hz, hd, c, h1, h2, h3⟩
    have hai := affineIndependent_iff_not_collinear_set.mpr hd
    refine ⟨⟨![x, y, z], hai⟩, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [hx, hy, hz]
    · set T : Affine.Triangle ℝ ℂ := ⟨![x, y, z], hai⟩
      have e := fun i => T.dist_circumcenter_eq_circumradius i
      rw [collinear_iff] at hd
      exact radius_unique hd (e 0) (e 1) (e 2) h1 h2 h3
  · rintro ⟨T, hT, rfl⟩
    refine ⟨T.circumradius_pos, T.points 0, hT 0, T.points 1, hT 1, T.points 2, hT 2, ?_,
      T.circumcenter, T.dist_circumcenter_eq_circumradius 0,
      T.dist_circumcenter_eq_circumradius 1, T.dist_circumcenter_eq_circumradius 2⟩
    apply affineIndependent_iff_not_collinear_set.mp
    convert T.independent using 1
    ext i; fin_cases i <;> rfl

/-- Moving `P` by a rotation about `z` followed by a translation of `z` to the origin does not
create radii. -/
theorem radii_image_subset (P : Finset ℂ) (z e : ℂ) (he : ‖e‖ = 1) :
    radii (P.image fun w => (w - z) * e) ⊆ radii P := by
  intro r hr
  obtain ⟨h0, x, hx, y, hy, w, hw, hd, c, h1, h2, h3⟩ := mem_radii.mp hr
  obtain ⟨x, hx', rfl⟩ := mem_image.mp hx
  obtain ⟨y, hy', rfl⟩ := mem_image.mp hy
  obtain ⟨w, hw', rfl⟩ := mem_image.mp hw
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have hdist : ∀ u : ℂ, dist u (z + c / e) = dist ((u - z) * e) c := by
    intro u
    rw [Complex.dist_eq, Complex.dist_eq]
    have : (u - z) * e - c = (u - (z + c / e)) * e := by field_simp; ring
    rw [this, norm_mul, he, mul_one]
  refine mem_radii.mpr ⟨h0, x, hx', y, hy', w, hw', ?_, z + c / e, ?_, ?_, ?_⟩
  · intro h
    apply hd
    have : det ((x - z) * e) ((y - z) * e) ((w - z) * e) =
        (e.re ^ 2 + e.im ^ 2) * det x y w := by
      simp only [det, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
      ring
    rw [this, h, mul_zero]
  · rw [hdist, h1]
  · rw [hdist, h2]
  · rw [hdist, h3]

theorem radii_image (P : Finset ℂ) (z e : ℂ) (he : ‖e‖ = 1) :
    radii (P.image fun w => (w - z) * e) = radii P := by
  refine (radii_image_subset P z e he).antisymm ?_
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have h := radii_image_subset (P.image fun w => (w - z) * e) (-z * e) e⁻¹ (by simp [he])
  rw [image_image] at h
  convert h using 2
  ext w
  simp only [mem_image, Function.comp]
  constructor
  · intro hw; exact ⟨w, hw, by field_simp; ring⟩
  · rintro ⟨v, hv, rfl⟩
    convert hv using 1
    field_simp; ring

end

end ErdosBalogDistinctCircumradii
