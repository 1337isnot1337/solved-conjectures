import Conjectures.ErdosPurdySphericalTriangles.Inputs
import Conjectures.ErdosPurdySphericalTriangles.Differential

/-!
# The determinant of the relative matrix

The matrix of the differential of `W` in orthonormal frames has determinant `± kl`, with a sign
that depends only on the orientations of the two frames. This is the statement `det H = μ` of (4)
in the normalization of `wmap`, where `H` is the inverse of the differential of `-W/d`. Hence the
relative matrix has determinant `1` or `-1`, independently of the shared site.
-/

namespace ErdosPurdySphericalTriangles

theorem IsFrame.orient_sq {y p q : Site} (hy : OnSphere y) (h : IsFrame y p q) :
    det3 y p q ^ 2 = 1 := by
  rw [det3_sq, hy, h.hp, h.hq, h.hpq, h.hxp, h.hxq]; ring

theorem IsFrame.swap {y p q : Site} (h : IsFrame y p q) : IsFrame y q p :=
  ⟨h.hq, h.hp, by rw [dot_comm, h.hpq], h.hxq, h.hxp⟩

/-- Cross products in an orthonormal frame. -/
theorem IsFrame.cross_left {y p q : Site} (hy : OnSphere y) (h : IsFrame y p q) :
    cross y p = det3 y p q • q := by
  have hG : dot y y * dot p p - dot y p ^ 2 ≠ 0 := by rw [hy, h.hp, h.hxp]; norm_num
  refine eq_of_dots hG ?_ ?_ ?_
  · rw [dot_cross_left, dot_smul, h.hxq, mul_zero]
  · rw [dot_cross_right, dot_smul, h.hpq, mul_zero]
  · rw [← dot_cross, cross_sq, hy, h.hp, h.hxp, ← dot_cross, smul_dot, dot_cross,
      ← pow_two (det3 y p q), h.orient_sq hy]; norm_num

theorem IsFrame.cross_right {y p q : Site} (hy : OnSphere y) (h : IsFrame y p q) :
    cross y q = -det3 y p q • p := by
  rw [h.swap.cross_left hy]
  congr 1; unfold det3; ring

theorem IsFrame.cross_frame {y p q : Site} (hy : OnSphere y) (h : IsFrame y p q) :
    cross p q = det3 y p q • y := by
  have hG : dot p p * dot q q - dot p q ^ 2 ≠ 0 := by rw [h.hp, h.hq, h.hpq]; norm_num
  refine eq_of_dots hG ?_ ?_ ?_
  · rw [dot_cross_left, dot_smul, dot_comm, h.hxp, mul_zero]
  · rw [dot_cross_right, dot_smul, dot_comm, h.hxq, mul_zero]
  · rw [← dot_cross, cross_sq, h.hp, h.hq, h.hpq, ← dot_cross, smul_dot, dot_cross, det3_rot,
      det3_rot, det3_rot, ← pow_two (det3 y p q), h.orient_sq hy]; norm_num

/-- Every site of the unit sphere has a frame. -/
theorem exists_frame {y : Site} (hy : OnSphere y) : ∃ f : Fin 2 → Site, IsFrame y (f 0) (f 1) := by
  obtain ⟨v, hv⟩ : ∃ v : Site, cross y v ≠ 0 := by
    by_contra hc
    push Not at hc
    have e0 := hc !₂[1, 0, 0]
    have e1 := hc !₂[0, 1, 0]
    have g : ∀ i, cross y !₂[1, 0, 0] i = 0 := fun i => by rw [e0]; rfl
    have g' : ∀ i, cross y !₂[0, 1, 0] i = 0 := fun i => by rw [e1]; rfl
    have a1 := g 1; have a2 := g 2; have a0 := g' 2
    simp [cross_1, cross_2] at a1 a2 a0
    have : dot y y = 1 := hy
    unfold dot at this
    rw [a0, a1, a2] at this
    norm_num at this
  have hpos : 0 < dot (cross y v) (cross y v) :=
    lt_of_le_of_ne (dot_self_nonneg _) fun h => hv (dot_self_eq_zero h.symm)
  set r := √(dot (cross y v) (cross y v)) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hpos
  have hr2 : r ^ 2 = dot (cross y v) (cross y v) := Real.sq_sqrt hpos.le
  set p := r⁻¹ • cross y v with hp
  have p1 : dot p p = 1 := by rw [hp, smul_dot, dot_smul, ← hr2]; field_simp
  have p2 : dot y p = 0 := by rw [hp, dot_smul, dot_cross_left, mul_zero]
  refine ⟨![p, cross y p], ⟨p1, ?_, dot_cross_right _ _, p2, dot_cross_left _ _⟩⟩
  change dot (cross y p) (cross y p) = 1
  rw [cross_sq, hy, p1, p2]; norm_num

/-- The derivative of a component of `wmap` along a curve of inputs. -/
theorem wmap_deriv {k l s : ℝ} {x y f q : Site} {c : ℝ → Site} (hc0 : c 0 = y)
    (hc : ∀ i, HasDerivAt (fun t => c t i) (f i) 0) (hq : dot q x = 0)
    (h1 : 0 < 1 + dot x y) (hR : 0 < 2 * k * l * (1 + dot x y) - (1 - k - l) ^ 2) :
    HasDerivAt (fun t => dot q (wmap k l s x (c t)))
      (-dot x f / (1 + dot x y) ^ 2 * ((1 - k - l) * dot q y
          + s * √(2 * k * l * (1 + dot x y) - (1 - k - l) ^ 2) * dot q (cross x y))
        + (1 + dot x y)⁻¹ * ((1 - k - l) * dot q f
          + s * (k * l * dot x f / √(2 * k * l * (1 + dot x y) - (1 - k - l) ^ 2))
              * dot q (cross x y)
          + s * √(2 * k * l * (1 + dot x y) - (1 - k - l) ^ 2) * dot q (cross x f))) 0 := by
  have lin : ∀ v : Site, HasDerivAt (fun t => dot v (c t)) (dot v f) 0 := by
    intro v
    have h := hasDerivAt_dot (f := fun _ => v) (f' := 0)
      (fun i => by simpa using hasDerivAt_const (0 : ℝ) (v i)) hc
    have z : dot (0 : Site) (c 0) = 0 := by simp [dot]
    rw [z, zero_add] at h; exact h
  have hx := lin x
  have hX : ∀ v : Site, dot q (cross x v) = dot (cross q x) v := by
    intro v; simp only [dot, cross_0, cross_1, cross_2]; ring
  have hcr : HasDerivAt (fun t => dot q (cross x (c t))) (dot q (cross x f)) 0 := by
    simp only [hX]; exact lin _
  have hR' : HasDerivAt (fun t => √(2 * k * l * (1 + dot x (c t)) - (1 - k - l) ^ 2))
      (k * l * dot x f / √(2 * k * l * (1 + dot x y) - (1 - k - l) ^ 2)) 0 := by
    have h := (((hx.const_add 1).const_mul (2 * k * l)).sub_const ((1 - k - l) ^ 2)).sqrt
      (by rw [hc0]; exact hR.ne')
    rw [hc0] at h
    refine h.congr_deriv ?_
    have := (Real.sqrt_pos.mpr hR).ne'
    field_simp
  have hi := (hx.const_add 1).inv (by rw [hc0]; exact h1.ne')
  have h := hi.mul (((lin q).const_mul (1 - k - l)).add ((hR'.const_mul s).mul hcr))
  have e : (fun t => dot q (wmap k l s x (c t))) = fun t => (1 + dot x (c t))⁻¹ *
      ((1 - k - l) * dot q (c t)
        + s * √(2 * k * l * (1 + dot x (c t)) - (1 - k - l) ^ 2) * dot q (cross x (c t))) := by
    funext t
    simp only [wmap, dot_smul, dot_add, dot_sub, hq]; ring
  rw [e]
  refine h.congr_deriv ?_
  simp only [hc0, Pi.add_apply, Pi.mul_apply, Pi.inv_apply]
  ring

/-- The chart has value `y` and partial derivatives `p, q` at the origin. -/
theorem chart_deriv (y p q : Site) :
    chart y p q (0, 0) = y ∧
    (∀ i, HasDerivAt (fun t : ℝ => chart y p q (t, 0) i) (p i) 0) ∧
    (∀ i, HasDerivAt (fun t : ℝ => chart y p q (0, t) i) (q i) 0) := by
  have hr : HasDerivAt (fun t : ℝ => (√(1 + t ^ 2))⁻¹) 0 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1).sqrt (by simp)).inv (by simp)
    exact h.congr_deriv (by simp)
  refine ⟨by simp [chart], fun i => ?_, fun i => ?_⟩
  · have h := hr.mul (((hasDerivAt_id (0 : ℝ)).mul_const (p i)).const_add (y i))
    have e : (fun t : ℝ => chart y p q (t, 0) i) =
        fun t => (√(1 + t ^ 2))⁻¹ * (y i + t * p i) := by
      funext t; simp [chart]; ring
    rw [e]
    refine h.congr_deriv ?_
    simp
  · have h := hr.mul (((hasDerivAt_id (0 : ℝ)).mul_const (q i)).const_add (y i))
    have e : (fun t : ℝ => chart y p q (0, t) i) =
        fun t => (√(1 + t ^ 2))⁻¹ * (y i + t * q i) := by
      funext t; simp [chart]; ring
    rw [e]
    refine h.congr_deriv ?_
    simp

/-- The determinant of the differential of `W` in orthonormal frames is `kl` times the two
orientations. -/
theorem diffMatrix_det {k l s : ℝ} (hk : 0 < k) (hl : 0 < l) (hs : s ^ 2 = 1) {x y z : Site}
    (h : Strict k l s x y z) {p f : Fin 2 → Site} (hp : IsFrame x (p 0) (p 1))
    (hf : IsFrame y (f 0) (f 1)) :
    (diffMatrix k l s x p (chart y (f 0) (f 1)) 0).det =
      k * l * (det3 x (p 0) (p 1) * det3 y (f 0) (f 1)) := by
  have hkl : 0 < k * l := mul_pos hk hl
  have hdet : det3 x y z ≠ 0 := by intro h0; have := h.2; rw [h0] at this; simp at this
  have hR : 0 < 2 * k * l * (1 + dot x y) - (1 - k - l) ^ 2 := by
    have h1 := h.1.det_sq
    by_contra hc
    push Not at hc
    have : 0 < det3 x y z ^ 2 := by positivity
    nlinarith [sq_nonneg (1 - dot x y)]
  have h1 : 0 < 1 + dot x y := by nlinarith [sq_nonneg (1 - k - l)]
  obtain ⟨c0, c1, c2⟩ := chart_deriv y (f 0) (f 1)
  have hx : OnSphere x := h.1.hx
  have hy : OnSphere y := h.1.hy
  have hpx : ∀ i, dot (p i) x = 0 := by
    intro i; fin_cases i
    · exact (dot_comm _ _).trans hp.hxp
    · exact (dot_comm _ _).trans hp.hxq
  have ent0 : ∀ i, diffMatrix k l s x p (chart y (f 0) (f 1)) 0 i 0 = _ := fun i => by
    have := (wmap_deriv (k := k) (l := l) (s := s) (q := p i) c0 c1 (hpx i) h1 hR).deriv
    simpa [diffMatrix] using this
  have ent1 : ∀ i, diffMatrix k l s x p (chart y (f 0) (f 1)) 0 i 1 = _ := fun i => by
    have := (wmap_deriv (k := k) (l := l) (s := s) (q := p i) c0 c2 (hpx i) h1 hR).deriv
    simpa [diffMatrix] using this
  rw [Matrix.det_fin_two, ent0, ent0, ent1, ent1]
  set R := √(2 * k * l * (1 + dot x y) - (1 - k - l) ^ 2) with hRd
  have hR0 : 0 < R := Real.sqrt_pos.mpr hR
  have hR2 : R ^ 2 = 2 * k * l * (1 + dot x y) - (1 - k - l) ^ 2 := Real.sq_sqrt hR.le
  set h := dot x y with hh
  set g0 := dot x (f 0) with hg0
  set g1 := dot x (f 1) with hg1
  set ε := det3 y (f 0) (f 1) with hε
  -- the coefficients of the two velocity vectors
  set d := 1 - k - l with hd
  set α := -d / (1 + h) ^ 2 with hα
  set β := -(s * R) / (1 + h) ^ 2 + (1 + h)⁻¹ * (s * (k * l / R)) with hβ
  set γ := (1 + h)⁻¹ * d with hγ
  set ζ := (1 + h)⁻¹ * (s * R) with hζ
  -- area products about the axis `x`
  have T1 : ∀ u v, det3 x u (cross x v) = dot u v - dot x u * dot x v := by
    intro u v
    have : det3 x u (cross x v) = dot x x * dot u v - dot x u * dot x v := by
      simp only [dot, det3, cross_0, cross_1, cross_2]; ring
    rw [this, hx, one_mul]
  have T2 : ∀ u v, det3 x (cross x u) (cross x v) = det3 x u v := by
    intro u v
    have : det3 x (cross x u) (cross x v) = dot x x * det3 x u v := by
      simp only [dot, det3, cross_0, cross_1, cross_2]; ring
    rw [this, hx, one_mul]
  have T3 : ∀ u v, det3 x u v = dot x (cross u v) := by
    intro u v; simp only [dot, det3, cross_0, cross_1, cross_2]; ring
  have t0 : det3 x y (f 0) = ε * g1 := by rw [T3, hf.cross_left hy, dot_smul]
  have t1 : det3 x y (f 1) = -ε * g0 := by rw [T3, hf.cross_right hy, dot_smul]
  have t2 : det3 x (f 0) (f 1) = ε * h := by rw [T3, hf.cross_frame hy, dot_smul]
  have hε2 : ε ^ 2 = 1 := hf.orient_sq hy
  have hsum : g0 ^ 2 + g1 ^ 2 = 1 - h ^ 2 := by
    have e := det3_sq x y (f 0)
    rw [t0, hx, hy, hf.hp, hf.hxp, ← hg0, ← hh, mul_pow, hε2] at e
    linarith
  have hbin : ∀ (A B : Site), dot (p 0) A * dot (p 1) B - dot (p 0) B * dot (p 1) A =
      det3 x (p 0) (p 1) * det3 x A B := by
    intro A B
    have e : dot (p 0) A * dot (p 1) B - dot (p 0) B * dot (p 1) A =
        dot (cross (p 0) (p 1)) (cross A B) := by
      simp only [dot, cross_0, cross_1, cross_2]; ring
    rw [e, hp.cross_frame hx, smul_dot, ← T3]
  let U : ℝ → Site → Site := fun g v =>
    (g * α) • y + (g * β) • cross x y + γ • v + ζ • cross x v
  have hU : ∀ (q v : Site) (g : ℝ), dot q (U g v) =
      -g / (1 + h) ^ 2 * (d * dot q y + s * R * dot q (cross x y))
        + (1 + h)⁻¹ * (d * dot q v + s * (k * l * g / R) * dot q (cross x y)
          + s * R * dot q (cross x v)) := by
    intro q v g
    simp only [U, dot_add, dot_smul, hα, hβ, hγ, hζ]
    field_simp
    ring
  rw [← hU, ← hU, ← hU, ← hU, hbin]
  have hbil : det3 x (U g0 (f 0)) (U g1 (f 1)) = (γ ^ 2 + ζ ^ 2) * (ε * h)
      - (α * γ + β * ζ) * ε * (1 - h ^ 2) := by
    have ex : ∀ (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) (v₁ v₂ v₃ v₄ w₁ w₂ w₃ w₄ : Site),
        det3 x (a₁ • v₁ + a₂ • v₂ + a₃ • v₃ + a₄ • v₄) (b₁ • w₁ + b₂ • w₂ + b₃ • w₃ + b₄ • w₄) =
        a₁ * (b₁ * det3 x v₁ w₁ + b₂ * det3 x v₁ w₂ + b₃ * det3 x v₁ w₃ + b₄ * det3 x v₁ w₄)
        + a₂ * (b₁ * det3 x v₂ w₁ + b₂ * det3 x v₂ w₂ + b₃ * det3 x v₂ w₃ + b₄ * det3 x v₂ w₄)
        + a₃ * (b₁ * det3 x v₃ w₁ + b₂ * det3 x v₃ w₂ + b₃ * det3 x v₃ w₃ + b₄ * det3 x v₃ w₄)
        + a₄ * (b₁ * det3 x v₄ w₁ + b₂ * det3 x v₄ w₂ + b₃ * det3 x v₄ w₃
          + b₄ * det3 x v₄ w₄) := by
      intros
      simp only [T3]
      have cr : ∀ (a : ℝ) (u u' v : Site), dot x (cross (u + u') v) =
          dot x (cross u v) + dot x (cross u' v) ∧ dot x (cross v (u + u')) =
          dot x (cross v u) + dot x (cross v u') ∧ dot x (cross (a • u) v) =
          a * dot x (cross u v) ∧ dot x (cross v (a • u)) = a * dot x (cross v u) := by
        intro a u u' v
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [dot, cross_0, cross_1, cross_2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] <;> ring
      simp only [fun u u' v => (cr 0 u u' v).1, fun u u' v => (cr 0 u u' v).2.1,
        fun a u v => (cr a u u v).2.2.1, fun a u v => (cr a u u v).2.2.2]
      ring
    have anti : ∀ u v, det3 x u v = -det3 x v u := by intro u v; unfold det3; ring
    have self : ∀ u, det3 x u u = 0 := by intro u; unfold det3; ring
    have T4 : ∀ u v, det3 x (cross x u) v = -(dot v u - dot x v * dot x u) := by
      intro u v; rw [anti, T1]
    simp only [U]
    rw [ex]
    simp only [self, T2]
    simp only [T1, T4, t1, t2, anti (f 0) y, t0, ← hh, ← hg0, ← hg1]
    have o1 : dot y (f 1) = 0 := hf.hxq
    have o2 : dot (f 0) y = 0 := (dot_comm _ _).trans hf.hxp
    have o3 : dot y (f 0) = 0 := hf.hxp
    have o4 : dot (f 1) y = 0 := (dot_comm _ _).trans hf.hxq
    have o5 : dot (f 1) (f 0) = dot (f 0) (f 1) := dot_comm _ _
    rw [o1, o2, o5, hf.hpq]
    try rw [o3]
    try rw [o4]
    linear_combination (-(α * γ + β * ζ) * ε) * hsum
  rw [hbil]
  have q1 : γ ^ 2 + ζ ^ 2 = 2 * (k * l) / (1 + h) := by
    have : γ ^ 2 + ζ ^ 2 = (d ^ 2 + s ^ 2 * R ^ 2) / (1 + h) ^ 2 := by
      rw [hγ, hζ]; field_simp
    rw [this, hs, hR2]; field_simp; ring
  have q2 : α * γ + β * ζ = -(k * l) / (1 + h) ^ 2 := by
    have : α * γ + β * ζ = -(d ^ 2 + s ^ 2 * R ^ 2) / (1 + h) ^ 3
        + s ^ 2 * (k * l) / (1 + h) ^ 2 := by
      rw [hα, hγ, hβ, hζ]; field_simp; ring
    rw [this, hs, hR2]; field_simp; ring
  rw [q1, q2]
  field_simp
  ring

/-- The relative matrix at the site `y`, with the frame `f` at `y`. -/
noncomputable def relAt (k l s : ℝ) (a b : Site) (p p' f : Fin 2 → Site) (y : Site) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  relMatrix k l s a b p p' (chart y (f 0) (f 1)) 0

/-- The determinant of the relative matrix does not depend on the shared site. It is `1` when the
two frames have the same orientation. -/
theorem relAt_det {k l s : ℝ} (hk : 0 < k) (hl : 0 < l) (hs : s ^ 2 = 1) {a b y z w : Site}
    (ha : Strict k l s a y z) (hb : Strict k l s b y w) {p p' f : Fin 2 → Site}
    (hp : IsFrame a (p 0) (p 1)) (hp' : IsFrame b (p' 0) (p' 1)) (hf : IsFrame y (f 0) (f 1)) :
    (relAt k l s a b p p' f y).det = det3 b (p' 0) (p' 1) * det3 a (p 0) (p 1) := by
  have h1 := hp.orient_sq ha.1.hx
  have h2 := hp'.orient_sq hb.1.hx
  have h3 := hf.orient_sq ha.1.hy
  have e1 : det3 a (p 0) (p 1) ≠ 0 := by intro h; rw [h] at h1; norm_num at h1
  have e3 : det3 y (f 0) (f 1) ≠ 0 := by intro h; rw [h] at h3; norm_num at h3
  unfold relAt relMatrix
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, diffMatrix_det hk hl hs ha hp hf,
    diffMatrix_det hk hl hs hb hp' hf, Ring.inverse_eq_inv']
  field_simp
  rw [h1, mul_one]

end ErdosPurdySphericalTriangles
