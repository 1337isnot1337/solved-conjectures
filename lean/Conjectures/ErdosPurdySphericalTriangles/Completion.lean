import Conjectures.ErdosPurdySphericalTriangles.Defs

/-!
# Signed completion

Section 2 of the written proof. After two vertices of a labelled triangle on the unit sphere are
fixed, the third one lies on two planes. The sign of the determinant selects one of the two
solutions.
-/

namespace ErdosPurdySphericalTriangles

open Finset

/-- The admissible shape ratios `k = |x-z|²/|x-y|²` and `l = |y-z|²/|x-y|²`. The angles at `z`
and at `x` are not right, and the triangle is not degenerate. -/
structure Shape (k l : ℝ) : Prop where
  k_pos : 0 < k
  l_pos : 0 < l
  z_ne : 1 - k - l ≠ 0
  x_ne : l ≠ 1 + k
  nondeg : (1 - k - l) ^ 2 < 4 * k * l

/-- The shape conditions (1) for three sites of the unit sphere. -/
structure Tri (k l : ℝ) (x y z : Site) : Prop where
  hx : OnSphere x
  hy : OnSphere y
  hz : OnSphere z
  xz : dot x z = 1 - k * (1 - dot x y)
  yz : dot y z = 1 - l * (1 - dot x y)

/-- The critical dot product `h₀ = μ/2 - 1`, where `μ = d²/(kl)`. -/
noncomputable def h0 (k l : ℝ) : ℝ := (1 - k - l) ^ 2 / (2 * (k * l)) - 1

/-- A strict completion of sign `s`. This is the relation `z = G_x(y)`. -/
def Strict (k l s : ℝ) (x y z : Site) : Prop := Tri k l x y z ∧ 0 < s * det3 x y z

theorem Shape.rev {k l : ℝ} (h : Shape k l) : Shape (k / l) (1 / l) := by
  have hl := h.l_pos
  have hk := h.k_pos
  refine ⟨by positivity, by positivity, ?_, ?_, ?_⟩
  · intro hc
    apply h.x_ne
    field_simp at hc
    linarith
  · intro hc
    apply h.z_ne
    field_simp at hc
    linarith
  · have h1 : 4 * (k / l) * (1 / l) - (1 - k / l - 1 / l) ^ 2
        = (4 * k * l - (1 - k - l) ^ 2) / l ^ 2 := by field_simp; ring
    have h2 : 0 < (4 * k * l - (1 - k - l) ^ 2) / l ^ 2 :=
      div_pos (by linarith [h.nondeg]) (by positivity)
    linarith

/-- Exchanging the roles of `x` and `z` changes the ratios to `k/l` and `1/l`. -/
theorem Tri.rev {k l : ℝ} (hl : 0 < l) {x y z : Site} (h : Tri k l x y z) :
    Tri (k / l) (1 / l) z y x := by
  have h1 := h.xz
  have h2 := h.yz
  refine ⟨h.hz, h.hy, h.hx, ?_, ?_⟩
  · rw [dot_comm z x, dot_comm z y, h1, h2]; field_simp; ring
  · rw [dot_comm y x, dot_comm z y, h2]; field_simp; ring

theorem Strict.rev {k l s : ℝ} (hl : 0 < l) {x y z : Site} (h : Strict k l s x y z) :
    Strict (k / l) (1 / l) (-s) z y x := by
  refine ⟨h.1.rev hl, ?_⟩
  rw [det3_swap]; linarith [h.2]

/-- The square of the determinant of a labelled triangle. -/
theorem Tri.det_sq {k l : ℝ} {x y z : Site} (h : Tri k l x y z) :
    det3 x y z ^ 2 = (1 - dot x y) ^ 2 * (2 * k * l * (1 + dot x y) - (1 - k - l) ^ 2) := by
  rw [det3_sq, h.hx, h.hy, h.hz, h.xz, h.yz]; ring

/-- The vector `W = z - k y - (1-k) x`. -/
def wvec (k : ℝ) (x y z : Site) : Site := z - k • y - (1 - k) • x

/-- The three identities for `W`. -/
theorem Tri.wvec_dots {k l : ℝ} {x y z : Site} (h : Tri k l x y z) :
    dot x (wvec k x y z) = 0 ∧
    dot y (wvec k x y z) = (1 - k - l) * (1 - dot x y) ∧
    dot (wvec k x y z) (wvec k x y z) = 2 * k * l * (1 - dot x y) := by
  have e1 := h.hx; have e2 := h.hy; have e3 := h.hz; have e4 := h.xz; have e5 := h.yz
  unfold OnSphere at e1 e2 e3
  have a1 : dot x (wvec k x y z) = dot x z - k * dot x y - (1 - k) * dot x x := by
    simp [wvec, dot]; ring
  have a2 : dot y (wvec k x y z) = dot y z - k * dot y y - (1 - k) * dot x y := by
    simp [wvec, dot]; ring
  have a3 : dot (wvec k x y z) (wvec k x y z) = dot z z + k ^ 2 * dot y y + (1 - k) ^ 2 * dot x x
      - 2 * k * dot y z - 2 * (1 - k) * dot x z + 2 * k * (1 - k) * dot x y := by
    simp [wvec, dot]; ring
  rw [a1, a2, a3, e1, e2, e3, e4, e5]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The products with two vectors that are not parallel, and the determinant, determine a vector. -/
theorem eq_of_dots {a b z w : Site} (hG : dot a a * dot b b - dot a b ^ 2 ≠ 0)
    (h1 : dot a z = dot a w) (h2 : dot b z = dot b w) (hdet : det3 a b z = det3 a b w) :
    z = w := by
  have e1 := expand a b z
  have e2 := expand a b w
  rw [h1, h2, hdet] at e1
  exact smul_right_injective Site hG (e1.trans e2.symm)

/-- Two vectors with the same products with `a` and `b`, the same length and determinants of the
same strict sign coincide. -/
theorem eq_of_two_planes {a b z w : Site} {s : ℝ} (h1 : dot a z = dot a w) (h2 : dot b z = dot b w)
    (h3 : dot z z = dot w w) (hz : 0 < s * det3 a b z) (hw : 0 < s * det3 a b w) : z = w := by
  have hsq : det3 a b z ^ 2 = det3 a b w ^ 2 := by rw [det3_sq, det3_sq, h1, h2, h3]
  have hdet : det3 a b z = det3 a b w := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · rw [h] at hz; linarith
  refine eq_of_dots ?_ h1 h2 hdet
  intro h0
  have hc : cross a b = 0 := dot_self_eq_zero (by rw [cross_sq, h0])
  have : det3 a b z = 0 := by rw [← dot_cross, hc]; simp [dot]
  rw [this] at hz; simp at hz

/-- At most two sites of the unit sphere have given products with two vectors that are not
parallel. -/
theorem card_two_planes {a b : Site} (hG : dot a a * dot b b - dot a b ^ 2 ≠ 0) (s t : ℝ)
    (Z : Finset Site) (hZ : ∀ z ∈ Z, OnSphere z ∧ dot a z = s ∧ dot b z = t) : Z.card ≤ 2 := by
  classical
  rcases Z.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · simp
  have : Z.card ≤ ({det3 a b w, -det3 a b w} : Finset ℝ).card := by
    refine card_le_card_of_injOn (det3 a b) ?_ ?_
    · intro z hz
      have h1 := hZ z hz
      have h2 := hZ w hw
      have hsq : det3 a b z ^ 2 = det3 a b w ^ 2 := by
        rw [det3_sq, det3_sq, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]
      simpa using sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    · intro z hz z' hz' h
      have h1 := hZ z hz
      have h2 := hZ z' hz'
      exact eq_of_dots hG (h1.2.1.trans h2.2.1.symm) (h1.2.2.trans h2.2.2.symm) h
  exact this.trans card_le_two

/-- The Gram determinant of two distinct sites that are not antipodal. -/
theorem gram_ne {a b : Site} (ha : OnSphere a) (hb : OnSphere b) (h1 : dot a b ≠ 1)
    (h2 : dot a b ≠ -1) : dot a a * dot b b - dot a b ^ 2 ≠ 0 := by
  rw [ha, hb]
  intro h
  have : (dot a b - 1) * (dot a b + 1) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact h1 (by linarith)
  · exact h2 (by linarith)

/-- The signed completion `z = G_x(y)` is unique. -/
theorem Strict.unique_z {k l s : ℝ} {x y z w : Site} (h : Strict k l s x y z)
    (h' : Strict k l s x y w) : z = w :=
  eq_of_two_planes (h.1.xz.trans h'.1.xz.symm) (h.1.yz.trans h'.1.yz.symm)
    (h.1.hz.trans h'.1.hz.symm) h.2 h'.2

/-- The shared site is determined by the other two and the sign. -/
theorem Strict.unique_y {k l s : ℝ} (hk : 0 < k) {x y w z : Site} (h : Strict k l s x y z)
    (h' : Strict k l s x w z) : y = w := by
  have e : dot x y = dot x w := by
    have := h.1.xz.symm.trans h'.1.xz
    have : k * (dot x y - dot x w) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hk.ne')
  refine eq_of_two_planes (a := z) (b := x) (s := s) ?_ e (h.1.hy.trans h'.1.hy.symm) ?_ ?_
  · rw [dot_comm z y, dot_comm z w, h.1.yz, h'.1.yz, e]
  · rw [show det3 z x y = det3 x y z by unfold det3; ring]; exact h.2
  · rw [show det3 z x w = det3 x w z by unfold det3; ring]; exact h'.2

/-- The first site is determined by the other two and the sign. -/
theorem Strict.unique_x {k l s : ℝ} (hl : 0 < l) {x w y z : Site} (h : Strict k l s x y z)
    (h' : Strict k l s w y z) : x = w :=
  (h.rev hl).unique_z (h'.rev hl)

/-- A labelled triangle on distinct sites has `h₀ ≤ x·y < 1`. -/
theorem Tri.h0_le {k l : ℝ} (hs : Shape k l) {x y z : Site} (h : Tri k l x y z) (hxy : x ≠ y) :
    h0 k l ≤ dot x y := by
  have h1 := h.det_sq
  have h2 := dot_lt_one h.hx h.hy hxy
  have hkl : 0 < k * l := mul_pos hs.k_pos hs.l_pos
  have h3 : 0 ≤ 2 * k * l * (1 + dot x y) - (1 - k - l) ^ 2 := by
    by_contra hc
    push Not at hc
    have : 0 < (1 - dot x y) ^ 2 := by have : 0 < 1 - dot x y := by linarith
                                       positivity
    nlinarith [sq_nonneg (det3 x y z)]
  unfold h0
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  linarith

/-- The radius vectors are linearly dependent exactly at the critical dot product. -/
theorem Tri.det_eq_zero_iff {k l : ℝ} (hs : Shape k l) {x y z : Site} (h : Tri k l x y z)
    (hxy : x ≠ y) : det3 x y z = 0 ↔ dot x y = h0 k l := by
  have h1 := h.det_sq
  have h2 : 0 < 1 - dot x y := by linarith [dot_lt_one h.hx h.hy hxy]
  have hkl : 0 < k * l := mul_pos hs.k_pos hs.l_pos
  have e : dot x y = h0 k l ↔ 2 * k * l * (1 + dot x y) - (1 - k - l) ^ 2 = 0 := by
    unfold h0
    rw [eq_sub_iff_add_eq, eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith
  rw [e]
  constructor
  · intro h0
    rw [h0] at h1
    have := (mul_eq_zero.mp (by linarith : (1 - dot x y) ^ 2 *
      (2 * k * l * (1 + dot x y) - (1 - k - l) ^ 2) = 0))
    exact this.resolve_left (by positivity)
  · intro h0
    rw [h0, mul_zero] at h1
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h1

/-- The critical value is strictly between `-1` and `1`. -/
theorem h0_mem {k l : ℝ} (hs : Shape k l) : -1 < h0 k l ∧ h0 k l < 1 := by
  have hkl : 0 < k * l := mul_pos hs.k_pos hs.l_pos
  have hd : 0 < (1 - k - l) ^ 2 := by have := hs.z_ne; positivity
  unfold h0
  constructor
  · have : 0 < (1 - k - l) ^ 2 / (2 * (k * l)) := by positivity
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
    linarith [hs.nondeg]

/-- Formula (2). On the strict range and at the critical value, the sites `z` satisfying (1) are
exactly those with `W = (d (y - h x) ± √(2kl(1+h) - d²) x × y) / (1+h)`. -/
theorem tri_iff_formula {k l : ℝ} {x y z : Site} (hx : OnSphere x) (hy : OnSphere y)
    (h1 : -1 < dot x y) (h2 : dot x y < 1)
    (h3 : (1 - k - l) ^ 2 ≤ 2 * k * l * (1 + dot x y)) :
    Tri k l x y z ↔ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      (1 + dot x y) • wvec k x y z = (1 - k - l) • (y - dot x y • x)
        + (e * √(2 * k * l * (1 + dot x y) - (1 - k - l) ^ 2)) • cross x y := by
  set h := dot x y with hh
  set R := √(2 * k * l * (1 + h) - (1 - k - l) ^ 2) with hR
  have hR2 : R ^ 2 = 2 * k * l * (1 + h) - (1 - k - l) ^ 2 := Real.sq_sqrt (by linarith)
  have hp : 0 < 1 + h := by linarith
  have hm : 0 < 1 - h := by linarith
  unfold OnSphere at hx hy
  constructor
  · intro ht
    have hdet := ht.det_sq
    rw [← hh, ← hR2, ← mul_pow] at hdet
    have hdet' : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ det3 x y z = (1 - h) * (e * R) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdet with h | h
      · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
      · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
    obtain ⟨e, he, hd⟩ := hdet'
    refine ⟨e, he, ?_⟩
    have E := expand x y z
    rw [hx, hy, hd, ht.xz, ht.yz, ← hh] at E
    apply smul_right_injective Site hm.ne'
    have F : ((1 - h) * (1 + h)) • z = (1 * 1 - h ^ 2) • z := by congr 1; ring
    simp only [wvec, smul_sub, smul_smul, F, E]
    module
  · rintro ⟨e, he, H⟩
    have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
    set V := (1 - k - l) • (y - h • x) + (e * R) • cross x y with hV
    have v1 : dot x V = 0 := by
      simp only [hV, dot_add, dot_sub, dot_smul, dot_cross_left, hx, ← hh]; ring
    have v2 : dot y V = (1 - k - l) * ((1 - h) * (1 + h)) := by
      simp only [hV, dot_add, dot_sub, dot_smul, dot_cross_right, hy, dot_comm y x, ← hh]; ring
    have v3 : dot V V = 2 * k * l * (1 + h) * ((1 - h) * (1 + h)) := by
      have h5 : ∀ U, dot V U = (1 - k - l) * (dot y U - h * dot x U)
          + (e * R) * dot (cross x y) U := by
        intro U; simp only [hV, add_dot, sub_dot, smul_dot]
      have v4 : dot (cross x y) V = (e * R) * ((1 - h) * (1 + h)) := by
        simp only [hV, dot_add, dot_sub, dot_smul, dot_comm (cross x y) y, dot_comm (cross x y) x,
          dot_cross_right, dot_cross_left, cross_sq, hx, hy, ← hh]; ring
      rw [h5, v1, v2, v4]
      linear_combination (R ^ 2 * (1 - h) * (1 + h)) * he2 + (1 - h) * (1 + h) * hR2
    rw [← H, dot_smul] at v1 v2
    rw [← H, dot_smul, smul_dot] at v3
    have w1 : dot x (wvec k x y z) = 0 := (mul_eq_zero.mp v1).resolve_left hp.ne'
    have w2 : dot y (wvec k x y z) = (1 - k - l) * (1 - h) := by
      apply mul_left_cancel₀ hp.ne'; rw [v2]; ring
    have w3 : dot (wvec k x y z) (wvec k x y z) = 2 * k * l * (1 - h) := by
      apply mul_left_cancel₀ hp.ne'; apply mul_left_cancel₀ hp.ne'; rw [v3]; ring
    have hz : z = wvec k x y z + k • y + (1 - k) • x := by unfold wvec; module
    have z1 : dot x z = 1 - k * (1 - h) := by
      conv_lhs => rw [hz]
      simp only [dot_add, dot_smul, w1, hx, ← hh]; ring
    have z2 : dot y z = 1 - l * (1 - h) := by
      conv_lhs => rw [hz]
      simp only [dot_add, dot_smul, w2, hy, dot_comm y x, ← hh]; ring
    refine ⟨hx, hy, ?_, z1, z2⟩
    have : dot z z = dot (wvec k x y z) (wvec k x y z) + k ^ 2 * dot y y + (1 - k) ^ 2 * dot x x
        + 2 * k * dot y (wvec k x y z) + 2 * (1 - k) * dot x (wvec k x y z)
        + 2 * k * (1 - k) * dot x y := by
      conv_lhs => rw [hz]
      simp only [dot_add, dot_smul, add_dot, smul_dot, dot_comm (wvec k x y z) y,
        dot_comm (wvec k x y z) x, dot_comm y x]
      ring
    unfold OnSphere
    rw [this, w1, w2, w3, hx, hy, ← hh]; ring

end ErdosPurdySphericalTriangles
