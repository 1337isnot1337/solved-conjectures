import Conjectures.GeodesicIntersectionEntropy.Axis
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Algebra.Order.Group

/-!
# The projection lemma

Section 1 of `WINDING.md`, in the universal cover. One period of a path is divided into marked
parts on lifts of cuffs and unmarked parts. The running maximum of its projection to the axis
divides one turn of the geodesic into intervals. Unmarked parts give short intervals. The middle
of a long interval from a marked part can be replaced by a segment of the cuff and two short
connectors.
-/

open Set
open scoped MatrixGroups Pointwise UpperHalfPlane

namespace GeodesicIntersectionEntropy

/-- The point `i e ^ s` of the imaginary half-line. -/
noncomputable def imPoint (s : ℝ) : ℍ := UpperHalfPlane.mk ⟨0, Real.exp s⟩ (Real.exp_pos s)

/-- The coordinate of the orthogonal projection to the imaginary half-line. -/
noncomputable def coord (z : ℍ) : ℝ := Real.log ‖(z : ℂ)‖

theorem norm_sq_eq (z : ℍ) : ‖(z : ℂ)‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring

theorem norm_pos (z : ℍ) : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 z.ne_zero

theorem continuous_coord : Continuous coord :=
  (UpperHalfPlane.continuous_coe.norm).log fun z => (norm_pos z).ne'

theorem cosh_dist_eq (z w : ℍ) : Real.cosh (dist z w) =
    (‖(z : ℂ)‖ ^ 2 + ‖(w : ℂ)‖ ^ 2 - 2 * (z.re * w.re)) / (2 * (z.im * w.im)) := by
  have hz := z.im_pos
  have hw := w.im_pos
  rw [UpperHalfPlane.cosh_dist, Complex.dist_eq, ← Complex.normSq_eq_norm_sq (_ - _),
    Complex.normSq_apply, norm_sq_eq, norm_sq_eq]
  simp only [Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  field_simp
  ring

/-- Orthogonal projection to the line does not increase distances. -/
theorem abs_coord_sub_le (z w : ℍ) : |coord z - coord w| ≤ dist z w := by
  rw [← abs_of_nonneg (dist_nonneg (x := z) (y := w)), ← Real.cosh_le_cosh, cosh_dist_eq]
  have hz := norm_pos z
  have hw := norm_pos w
  rw [coord, coord, ← Real.log_div hz.ne' hw.ne', Real.cosh_log (div_pos hz hw)]
  have h1 := norm_sq_eq z
  have h2 := norm_sq_eq w
  have hy := z.im_pos
  have hy' := w.im_pos
  generalize ‖(z : ℂ)‖ = r at *
  generalize ‖(w : ℂ)‖ = s at *
  generalize z.re = x at *
  generalize w.re = x' at *
  generalize z.im = y at *
  generalize w.im = y' at *
  have hcs : y * y' + |x * x'| ≤ r * s := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h3 : (r * s) ^ 2 = (x ^ 2 + y ^ 2) * (x' ^ 2 + y' ^ 2) := by rw [mul_pow, h1, h2]
    rw [h3, add_sq, sq_abs, abs_mul]
    nlinarith [sq_nonneg (|x| * y' - |x'| * y), sq_abs x, sq_abs x']
  have e : (r / s + (r / s)⁻¹) / 2 = (r ^ 2 + s ^ 2) / (2 * (r * s)) := by field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : x * x' ≤ |x * x'| := le_abs_self _
  have h5 : 0 ≤ |x * x'| := abs_nonneg _
  have h6 := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ r ^ 2 + s ^ 2)
  have h7 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * (r * s))
  have h8 := mul_nonneg (sq_nonneg (r - s)) h5
  nlinarith

theorem coord_diag (a : ℝ) (ha : a ≠ 0) (z : ℍ) :
    coord (diag a ha • z) = coord z + Real.log (a ^ 2) := by
  rw [coord, diag_smul_coe, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.log_mul (by positivity) (norm_pos z).ne', add_comm, coord]

theorem diag_smul_imPoint (a : ℝ) (ha : a ≠ 0) (s : ℝ) :
    diag a ha • imPoint s = imPoint (s + Real.log (a ^ 2)) := by
  apply UpperHalfPlane.ext
  rw [diag_smul_coe]
  have h : Real.exp (s + Real.log (a ^ 2)) = a ^ 2 * Real.exp s := by
    rw [Real.exp_add, Real.exp_log (by positivity), mul_comm]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]
    exact mul_zero _
  · rw [Complex.im_ofReal_mul]
    exact h.symm

theorem isometry_imPoint : Isometry imPoint := UpperHalfPlane.isometry_vertical_line 0

/-- Distance to the projection, in terms of the tangent of the angle. -/
theorem dist_imPoint_coord_le {z : ℍ} (h : |z.re / ‖(z : ℂ)‖| ≤ 1 / Real.cosh 1) :
    dist (imPoint (coord z)) z ≤ Real.arcosh (Real.cosh 1 / Real.sinh 1) := by
  have hz := norm_pos z
  have hy := z.im_pos
  have hs : 0 < Real.sinh 1 := Real.sinh_pos_iff.2 one_pos
  have hc := Real.cosh_pos 1
  have hcs := Real.cosh_sq 1
  have hge : 1 ≤ Real.cosh 1 / Real.sinh 1 := by
    rw [one_le_div hs]; exact (Real.sinh_lt_cosh 1).le
  have hcosh : Real.cosh (dist (imPoint (coord z)) z) = ‖(z : ℂ)‖ / z.im := by
    have h1 : Real.exp (coord z) = ‖(z : ℂ)‖ := Real.exp_log hz
    have h2 : ‖((imPoint (coord z) : ℍ) : ℂ)‖ ^ 2 = ‖(z : ℂ)‖ ^ 2 := by
      rw [norm_sq_eq]
      change (0 : ℝ) ^ 2 + Real.exp (coord z) ^ 2 = _
      rw [h1]; ring
    rw [cosh_dist_eq, h2]
    change (‖(z : ℂ)‖ ^ 2 + ‖(z : ℂ)‖ ^ 2 - 2 * (0 * z.re)) / (2 * (Real.exp (coord z) * z.im)) = _
    rw [h1]; field_simp; ring
  rw [← Real.arcosh_cosh (dist_nonneg (x := imPoint (coord z)) (y := z)), hcosh]
  have h1 : 0 < ‖(z : ℂ)‖ / z.im := by positivity
  rw [Real.arcosh_le_arcosh h1 (by linarith)]
  have h3 := norm_sq_eq z
  have h4 : (z.re / ‖(z : ℂ)‖) ^ 2 ≤ (1 / Real.cosh 1) ^ 2 := by
    rw [← sq_abs]; gcongr
  rw [div_pow, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at h4
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- On a geodesic line the coordinate `x / |z|` is `C₁ |z| + C₂ / |z|`, unless the line is
perpendicular to the imaginary half-line. -/
theorem line_equation {c : SL(2, ℝ)} (hc : IsHyp c) :
    (∃ r : ℝ, ∀ z ∈ axis c, coord z = r) ∨
      ∃ C₁ C₂ : ℝ, ∀ z ∈ axis c, z.re / ‖(z : ℂ)‖ = C₁ * ‖(z : ℂ)‖ + C₂ / ‖(z : ℂ)‖ := by
  obtain ⟨k, a, ha, h1, rfl⟩ := exists_conj_diag hc
  rw [axis_conj, axis_diag a ha h1]
  obtain ⟨p, q, r, s, hp, hq, hr, hs⟩ : ∃ p q r s, k⁻¹.val 0 0 = p ∧ k⁻¹.val 0 1 = q ∧
      k⁻¹.val 1 0 = r ∧ k⁻¹.val 1 1 = s := ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
  have hdet := k⁻¹.det_coe
  rw [Matrix.det_fin_two, hp, hq, hr, hs] at hdet
  have key : ∀ z ∈ k • {z : ℍ | z.re = 0},
      p * r * ‖(z : ℂ)‖ ^ 2 + (p * s + q * r) * z.re + q * s = 0 := by
    intro z hz
    have hz' : (k⁻¹ • z).re = 0 := mem_smul_set_iff_inv_smul_mem.1 hz
    have h2 := UpperHalfPlane.specialLinearGroup_apply k⁻¹ z
    have h3 := congrArg UpperHalfPlane.re h2
    simp only [Algebra.algebraMap_self, RingHom.id_apply, hp, hq, hr, hs] at h3
    change (k⁻¹ • z).re = Complex.re ((p * z + q) / (r * z + s)) at h3
    rw [hz', Complex.div_re, ← add_div, eq_comm, div_eq_zero_iff] at h3
    have hne : (r : ℂ) * z + s ≠ 0 := by
      intro h0
      have h4 := congrArg Complex.im h0
      have h5 := congrArg Complex.re h0
      simp [z.im_ne_zero] at h4 h5
      subst h4
      simp at h5
      subst h5
      simp at hdet
    rcases h3 with h3 | h3
    · simp at h3
      rw [norm_sq_eq]
      linarith
    · exact absurd (Complex.normSq_eq_zero.1 h3) hne
  by_cases he : p * s + q * r = 0
  · left
    have hps : p * s = 1 / 2 := by linarith
    have hqr : q * r = -(1 / 2) := by linarith
    have hpr : p * r ≠ 0 := mul_ne_zero (by rintro rfl; norm_num at hps)
      (by rintro rfl; norm_num at hqr)
    refine ⟨Real.log √(-(q * s) / (p * r)), fun z hz => ?_⟩
    have h2 := key z hz
    rw [he] at h2
    rw [coord, ← Real.sqrt_sq (norm_nonneg (z : ℂ))]
    congr 2
    rw [eq_div_iff hpr]; linarith
  · right
    refine ⟨-(p * r) / (p * s + q * r), -(q * s) / (p * s + q * r), fun z hz => ?_⟩
    have h2 := key z hz
    have h3 := (norm_pos z).ne'
    have h4 : z.re = (-(p * r) * ‖(z : ℂ)‖ ^ 2 - q * s) / (p * s + q * r) := by
      rw [eq_div_iff he]; linarith
    rw [h4]
    field_simp
    ring

/-- A point of a line whose coordinate is at distance at least one from both ends of an interval
covered by the projection of the line is close to the axis. -/
theorem dist_imPoint_le_of_line {c : SL(2, ℝ)} (hc : IsHyp c) {z z₁ z₂ : ℍ} (hz : z ∈ axis c)
    (h₁ : z₁ ∈ axis c) (h₂ : z₂ ∈ axis c) (e₁ : coord z₁ = coord z - 1)
    (e₂ : coord z₂ = coord z + 1) :
    dist (imPoint (coord z)) z ≤ Real.arcosh (Real.cosh 1 / Real.sinh 1) := by
  rcases line_equation hc with ⟨r, h⟩ | ⟨C₁, C₂, h⟩
  · rw [h z hz, h z₁ h₁] at e₁; linarith
  apply dist_imPoint_coord_le
  have n₁ : ‖(z₁ : ℂ)‖ = ‖(z : ℂ)‖ * Real.exp (-1) := by
    rw [← Real.exp_log (norm_pos z₁), ← Real.exp_log (norm_pos z), ← Real.exp_add]
    congr 1
  have n₂ : ‖(z₂ : ℂ)‖ = ‖(z : ℂ)‖ * Real.exp 1 := by
    rw [← Real.exp_log (norm_pos z₂), ← Real.exp_log (norm_pos z), ← Real.exp_add]
    congr 1
  have hb : ∀ w : ℍ, |w.re / ‖(w : ℂ)‖| ≤ 1 := fun w => by
    rw [abs_div, abs_of_pos (norm_pos w), div_le_one (norm_pos w)]
    exact Complex.abs_re_le_norm (w : ℂ)
  have b₁ := abs_le.1 (hb z₁)
  have b₂ := abs_le.1 (hb z₂)
  rw [h z₁ h₁, n₁] at b₁
  rw [h z₂ h₂, n₂] at b₂
  rw [h z hz]
  have hn := norm_pos z
  generalize ‖(z : ℂ)‖ = ρ at *
  have hE := Real.exp_pos 1
  have hE' : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hsum : (C₁ * ρ + C₂ / ρ) * Real.cosh 1 =
      ((C₁ * (ρ * Real.exp (-1)) + C₂ / (ρ * Real.exp (-1))) +
        (C₁ * (ρ * Real.exp 1) + C₂ / (ρ * Real.exp 1))) / 2 := by
    rw [Real.cosh_eq, hE']; field_simp; ring
  have hc1 := Real.cosh_pos 1
  have h3 : |C₁ * ρ + C₂ / ρ| * Real.cosh 1 = |(C₁ * ρ + C₂ / ρ) * Real.cosh 1| := by
    rw [abs_mul, abs_of_pos hc1]
  rw [le_div_iff₀ hc1, h3, hsum, abs_le]
  constructor <;> linarith

/-- The projection lemma for a diagonal element. -/
theorem projection_lemma_diag {a : ℝ} (ha : a ≠ 0) (ha1 : 1 < a ^ 2) (n : ℕ) (t : ℕ → ℝ)
    (ht : Monotone t) (f : ℝ → ℍ) (hf : ContinuousOn f (Icc (t 0) (t n)))
    (hper : f (t n) = diag a ha • f (t 0)) (marked : Set ℕ) (c : ℕ → SL(2, ℝ)) (A : ℕ → ℝ) (W : ℝ)
    (hun : ∀ i < n, i ∉ marked → ∀ s ∈ Icc (t i) (t (i + 1)), ∀ s' ∈ Icc (t i) (t (i + 1)),
      dist (f s) (f s') ≤ A i)
    (hmark : ∀ i < n, i ∈ marked → IsHyp (c i) ∧ (∀ s ∈ Icc (t i) (t (i + 1)), f s ∈ axis (c i)) ∧
      ∀ s ∈ Icc (t i) (t (i + 1)), ∀ s' ∈ Icc (t i) (t (i + 1)), dist (f s) (f s') ≤ W) :
    ∃ m : ℕ → ℝ, m n = m 0 + Real.log (a ^ 2) ∧ ∀ i < n, m i ≤ m (i + 1) ∧
      (i ∉ marked → m (i + 1) - m i ≤ A i) ∧
      (i ∈ marked → 2 < m (i + 1) - m i → ∃ P ∈ axis (c i), ∃ Q ∈ axis (c i),
        dist (imPoint (m i + 1)) P ≤ Real.arcosh (Real.cosh 1 / Real.sinh 1) ∧ dist P Q ≤ W ∧
        dist Q (imPoint (m (i + 1) - 1)) ≤ Real.arcosh (Real.cosh 1 / Real.sinh 1)) := by
  have hl : 0 < Real.log (a ^ 2) := Real.log_pos ha1
  set u : ℝ → ℝ := fun s => coord (f s)
  have hu : ContinuousOn u (Icc (t 0) (t n)) := continuous_coord.comp_continuousOn hf
  -- the running maximum
  set R : ℕ → ℝ := fun i => sSup (u '' Icc (t 0) (t i))
  have hIcc : ∀ i ≤ n, Icc (t 0) (t i) ⊆ Icc (t 0) (t n) := fun i hi =>
    Icc_subset_Icc_right (ht hi)
  have hcomp : ∀ i ≤ n, IsCompact (u '' Icc (t 0) (t i)) := fun i hi =>
    isCompact_Icc.image_of_continuousOn (hu.mono (hIcc i hi))
  have hne : ∀ i, (u '' Icc (t 0) (t i)).Nonempty := fun i =>
    (nonempty_Icc.2 (ht (Nat.zero_le i))).image _
  have hle : ∀ i ≤ n, ∀ s ∈ Icc (t 0) (t i), u s ≤ R i := fun i hi s hs =>
    le_csSup (hcomp i hi).bddAbove ⟨s, hs, rfl⟩
  have hmono : ∀ i < n, R i ≤ R (i + 1) := fun i hi =>
    csSup_le_csSup (hcomp (i + 1) hi).bddAbove (hne i)
      (image_mono (Icc_subset_Icc_right (ht (Nat.le_succ i))))
  have hR0 : R 0 = u (t 0) := by simp [R]
  set top := u (t 0) + Real.log (a ^ 2)
  have hend : u (t n) = top := by simp only [u, hper, coord_diag]; rfl
  refine ⟨fun i => min (R i) top, ?_, fun i hi => ?_⟩
  · have h1 : top ≤ R n := by
      rw [← hend]; exact hle n le_rfl _ (right_mem_Icc.2 (ht (Nat.zero_le n)))
    simp only [hR0]
    rw [min_eq_right h1, min_eq_left (by linarith : u (t 0) ≤ top)]
  have hm : min (R i) top ≤ min (R (i + 1)) top := min_le_min_right _ (hmono i hi)
  -- a new interval is swept by the current part
  have hsweep : min (R i) top < min (R (i + 1)) top →
      ∀ v ∈ Icc (min (R i) top) (min (R (i + 1)) top), ∃ s ∈ Icc (t i) (t (i + 1)), u s = v := by
    intro hlt v hv
    have h1 : R i < top := by
      by_contra h
      rw [min_eq_right (not_lt.1 h)] at hlt
      exact absurd (min_le_right (R (i + 1)) top) (not_le.2 hlt)
    rw [min_eq_left h1.le] at hlt hv
    obtain ⟨s, hs, hsR⟩ := (hcomp (i + 1) hi).sSup_mem (hne (i + 1))
    have hsR' : u s = R (i + 1) := hsR
    have hti : t i < s := by
      by_contra h
      have h2 := hle i hi.le s ⟨hs.1, not_lt.1 h⟩
      have h3 := min_le_left (R (i + 1)) top
      linarith
    have hsub : Icc (t i) s ⊆ Icc (t 0) (t n) :=
      Icc_subset_Icc (ht (Nat.zero_le i)) (hs.2.trans (ht hi))
    have h2 := hle i hi.le (t i) (right_mem_Icc.2 (ht (Nat.zero_le i)))
    obtain ⟨s', hs', hv'⟩ := intermediate_value_Icc hti.le (hu.mono hsub)
      (show v ∈ Icc (u (t i)) (u s) from
        ⟨h2.trans hv.1, hsR' ▸ hv.2.trans (min_le_left _ _)⟩)
    exact ⟨s', ⟨hs'.1, hs'.2.trans hs.2⟩, hv'⟩
  refine ⟨hm, fun hi' => ?_, fun hi' hlong => ?_⟩
  · rcases hm.eq_or_lt with h | h
    · have h1 : t i ∈ Icc (t i) (t (i + 1)) := left_mem_Icc.2 (ht (Nat.le_succ i))
      have := hun i hi hi' _ h1 _ h1
      rw [dist_self] at this
      dsimp only
      linarith
    · obtain ⟨s, hs, e⟩ := hsweep h _ (left_mem_Icc.2 hm)
      obtain ⟨s', hs', e'⟩ := hsweep h _ (right_mem_Icc.2 hm)
      have h1 := abs_coord_sub_le (f s') (f s)
      have h2 := hun i hi hi' _ hs' _ hs
      change coord (f s) = _ at e
      change coord (f s') = _ at e'
      rw [e, e'] at h1
      exact (le_abs_self _).trans (h1.trans h2)
  · obtain ⟨hhyp, hax, hW⟩ := hmark i hi hi'
    dsimp only at hlong ⊢
    set x := min (R i) top
    set y := min (R (i + 1)) top
    have hxy : x < y := by linarith
    have near : ∀ v, x + 1 ≤ v → v ≤ y - 1 → ∃ s ∈ Icc (t i) (t (i + 1)), coord (f s) = v ∧
        dist (imPoint v) (f s) ≤ Real.arcosh (Real.cosh 1 / Real.sinh 1) := by
      intro v h1 h2
      obtain ⟨s, hs, e⟩ := hsweep hxy v ⟨by linarith, by linarith⟩
      obtain ⟨s₁, hs₁, e₁⟩ := hsweep hxy (v - 1) ⟨by linarith, by linarith⟩
      obtain ⟨s₂, hs₂, e₂⟩ := hsweep hxy (v + 1) ⟨by linarith, by linarith⟩
      have e' : coord (f s) = v := e
      have h3 := dist_imPoint_le_of_line hhyp (hax s hs) (hax s₁ hs₁) (hax s₂ hs₂)
        (by rw [e']; exact e₁) (by rw [e']; exact e₂)
      rw [e'] at h3
      exact ⟨s, hs, e', h3⟩
    obtain ⟨s, hs, -, h1⟩ := near (x + 1) le_rfl (by linarith)
    obtain ⟨s', hs', -, h2⟩ := near (y - 1) (by linarith) le_rfl
    exact ⟨f s, hax s hs, f s', hax s' hs', h1, hW s hs s' hs', by rwa [dist_comm]⟩

/-- A hyperbolic element is conjugate to a diagonal element with first entry of absolute value
greater than one. -/
theorem exists_conj_diag_expanding {g : SL(2, ℝ)} (hg : IsHyp g) :
    ∃ (h : SL(2, ℝ)) (a : ℝ) (ha : a ≠ 0), 1 < a ^ 2 ∧ g = h * diag a ha * h⁻¹ := by
  obtain ⟨h, a, ha, h1, e⟩ := exists_conj_diag hg
  rcases lt_or_gt_of_ne h1 with h2 | h2
  swap
  · exact ⟨h, a, ha, h2, e⟩
  let w : SL(2, ℝ) := ⟨!![0, -1; 1, 0], by simp⟩
  refine ⟨h * w, a⁻¹, inv_ne_zero ha, ?_, ?_⟩
  · rw [inv_pow]; exact (one_lt_inv₀ (by positivity)).2 h2
  · have hw : diag a ha * w = w * diag a⁻¹ (inv_ne_zero ha) := by
      apply Subtype.ext
      change !![a, 0; 0, a⁻¹] * !![0, -1; 1, 0] = !![0, -1; 1, 0] * !![a⁻¹, 0; 0, a⁻¹⁻¹]
      rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
      simp
    calc g = h * (diag a ha * w) * w⁻¹ * h⁻¹ := by rw [e]; group
      _ = _ := by rw [hw]; group

/-- **Projection lemma.** Let `f` be one period of a path in the plane, from `f (t 0)` to its
image under the hyperbolic element `g`. Divide it into `n` parts. Each marked part travels along
one geodesic line, the axis of `c i`, and stays within distance `W`. Each other part has diameter
at most `A i`, for instance its length. Then one turn `[m 0, m 0 + ℓ]` of the axis of `g`, with
unit-speed parametrization `α`, is divided by points `m 0 ≤ m 1 ≤ … ≤ m n`. An interval from an
unmarked part has length at most `A i`. If an interval from a marked part has length greater
than two, then the points at distance one inside its ends are joined to points of the line of `c i`
by segments of length at most `arcosh (coth 1)`, and these two points are at distance at most `W`. -/
theorem projection_lemma {g : SL(2, ℝ)} (hg : IsHyp g) (n : ℕ) (t : ℕ → ℝ)
    (ht : Monotone t) (f : ℝ → ℍ) (hf : ContinuousOn f (Icc (t 0) (t n)))
    (hper : f (t n) = g • f (t 0)) (marked : Set ℕ) (c : ℕ → SL(2, ℝ)) (A : ℕ → ℝ) (W : ℝ)
    (hun : ∀ i < n, i ∉ marked → ∀ s ∈ Icc (t i) (t (i + 1)), ∀ s' ∈ Icc (t i) (t (i + 1)),
      dist (f s) (f s') ≤ A i)
    (hmark : ∀ i < n, i ∈ marked → IsHyp (c i) ∧ (∀ s ∈ Icc (t i) (t (i + 1)), f s ∈ axis (c i)) ∧
      ∀ s ∈ Icc (t i) (t (i + 1)), ∀ s' ∈ Icc (t i) (t (i + 1)), dist (f s) (f s') ≤ W) :
    ∃ α : ℝ → ℍ, Isometry α ∧ range α = axis g ∧ (∀ s, g • α s = α (s + trLength g)) ∧
      ∃ m : ℕ → ℝ, m n = m 0 + trLength g ∧ ∀ i < n, m i ≤ m (i + 1) ∧
        (i ∉ marked → m (i + 1) - m i ≤ A i) ∧
        (i ∈ marked → 2 < m (i + 1) - m i → ∃ P ∈ axis (c i), ∃ Q ∈ axis (c i),
          dist (α (m i + 1)) P ≤ Real.arcosh (Real.cosh 1 / Real.sinh 1) ∧ dist P Q ≤ W ∧
          dist Q (α (m (i + 1) - 1)) ≤ Real.arcosh (Real.cosh 1 / Real.sinh 1)) := by
  obtain ⟨h, a, ha, h1, rfl⟩ := exists_conj_diag_expanding hg
  have hlen : trLength (h * diag a ha * h⁻¹) = Real.log (a ^ 2) := by
    rw [trLength_conj, trLength_diag, abs_of_pos (Real.log_pos h1)]
  have hmove : ∀ (k : SL(2, ℝ)) (z : ℍ), z ∈ axis k ↔ h⁻¹ • z ∈ axis (h⁻¹ * k * h) := by
    intro k z
    have := axis_conj k h⁻¹
    rw [inv_inv] at this
    rw [this, smul_mem_smul_set_iff]
  obtain ⟨m, hm0, hm⟩ := projection_lemma_diag ha h1 n t ht (fun s => h⁻¹ • f s)
    (hf.const_smul _) (by simp only [hper, smul_smul]; congr 1; group)
    marked (fun i => h⁻¹ * c i * h) A W
    (fun i hi hi' s hs s' hs' => by rw [dist_smul]; exact hun i hi hi' s hs s' hs')
    (fun i hi hi' => by
      obtain ⟨h2, h3, h4⟩ := hmark i hi hi'
      refine ⟨?_, fun s hs => (hmove _ _).1 (h3 s hs), fun s hs s' hs' => ?_⟩
      · have := (isHyp_conj (c i) h⁻¹).2 h2
        rwa [inv_inv] at this
      · rw [dist_smul]; exact h4 s hs s' hs')
  refine ⟨fun s => h • imPoint s, (isometry_smul ℍ h).comp isometry_imPoint, ?_, ?_, m, ?_, ?_⟩
  · rw [axis_conj, axis_diag a ha h1.ne']
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      exact smul_mem_smul_set rfl
    · rintro ⟨w, hw, rfl⟩
      refine ⟨Real.log w.im, ?_⟩
      have : imPoint (Real.log w.im) = w := by
        apply UpperHalfPlane.ext
        apply Complex.ext
        · exact (show w.re = 0 from hw).symm
        · exact Real.exp_log w.im_pos
      simp only [this]
  · intro s
    dsimp only
    rw [hlen, ← diag_smul_imPoint a ha, smul_smul, smul_smul]; congr 1; group
  · rw [hm0, hlen]
  · intro i hi
    obtain ⟨h2, h3, h4⟩ := hm i hi
    refine ⟨h2, h3, fun hi' hl => ?_⟩
    obtain ⟨P, hP, Q, hQ, d1, d2, d3⟩ := h4 hi' hl
    refine ⟨h • P, (hmove _ _).2 (by rwa [inv_smul_smul]), h • Q,
      (hmove _ _).2 (by rwa [inv_smul_smul]), ?_, ?_, ?_⟩ <;> rwa [dist_smul]

open Classical in
/-- The length kept on one turn when the middle of every long marked interval is omitted. Each
marked interval keeps at most one unit at each end. The total is at most the unmarked length plus
twice the number of marked parts, and some positive length is kept. -/
theorem retained_length {n : ℕ} {m A : ℕ → ℝ} {marked : Set ℕ} {l : ℝ} (hl : 0 < l)
    (hm0 : m n = m 0 + l) (hm : ∀ i < n, m i ≤ m (i + 1))
    (hA : ∀ i < n, i ∉ marked → m (i + 1) - m i ≤ A i) :
    (∑ i ∈ Finset.range n, if i ∈ marked then min (m (i + 1) - m i) 2 else m (i + 1) - m i) ≤
        (∑ i ∈ Finset.range n with i ∉ marked, A i) +
          2 * ((Finset.range n).filter (· ∈ marked)).card ∧
      0 < ∑ i ∈ Finset.range n, if i ∈ marked then min (m (i + 1) - m i) 2 else m (i + 1) - m i := by
  constructor
  · rw [Finset.sum_ite, add_comm]
    refine add_le_add (Finset.sum_le_sum fun i hi => ?_) ?_
    · have := Finset.mem_filter.1 hi
      exact hA i (Finset.mem_range.1 this.1) this.2
    · refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => min_le_right _ _).trans (le_of_eq ?_)
      rw [nsmul_eq_mul, mul_comm]
  · have hnn : ∀ i ∈ Finset.range n,
        0 ≤ if i ∈ marked then min (m (i + 1) - m i) 2 else m (i + 1) - m i := by
      intro i hi
      have := hm i (Finset.mem_range.1 hi)
      split_ifs
      · exact le_min (by linarith) zero_le_two
      · linarith
    refine (Finset.sum_nonneg hnn).lt_of_ne fun h0 => ?_
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0.symm
    have hz' : ∀ i ∈ Finset.range n, m (i + 1) - m i = 0 := by
      intro i hi
      have h1 := hz i hi
      split_ifs at h1
      · rcases min_choice (m (i + 1) - m i) 2 with h2 | h2 <;> linarith
      · exact h1
    have h2 := Finset.sum_range_sub m n
    rw [Finset.sum_eq_zero hz'] at h2
    linarith

end GeodesicIntersectionEntropy
