import Conjectures.ErdosBalogDistinctCircumradii.RichCurve
import Conjectures.ErdosBalogDistinctCircumradii.ProductGrowth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Many points on a line

The structure of a set with `O(n)` radii and a positive proportion of its points on a line, the
lower bound `n - 5` in that case, and the criterion through sums of logarithms.
-/

namespace ErdosBalogDistinctCircumradii

open Finset
open scoped Pointwise

noncomputable section

/-- The points `(t, 0)` for `t ∈ T`. -/
def axisSet (T : Finset ℝ) : Finset ℂ := T.image Complex.ofReal

/-- Points on the real axis and one point `(a, h)`. -/
def lineSet (T : Finset ℝ) (a h : ℝ) : Finset ℂ := insert ⟨a, h⟩ (axisSet T)

/-- Points on the real axis and the two reflected points `(a, h)` and `(a, -h)`. -/
def lineSetTwo (T : Finset ℝ) (a h : ℝ) : Finset ℂ := insert ⟨a, h⟩ (insert ⟨a, -h⟩ (axisSet T))

theorem mem_axisSet {T : Finset ℝ} {t : ℝ} : (t : ℂ) ∈ axisSet T ↔ t ∈ T := by
  simp [axisSet]

theorem card_axisSet (T : Finset ℝ) : (axisSet T).card = T.card :=
  card_image_of_injective _ Complex.ofReal_injective

/-- The circumcircle of two points on the axis and a point off it. -/
theorem axis_circle {a η h u t : ℝ} (hη : η ^ 2 = h ^ 2) (hh : h ≠ 0) :
    ∃ c : ℂ, dist (u : ℂ) c = √(quad a h u * quad a h t) / (2 * |h|) ∧
      dist (t : ℂ) c = √(quad a h u * quad a h t) / (2 * |h|) ∧
      dist (⟨a, η⟩ : ℂ) c = √(quad a h u * quad a h t) / (2 * |h|) := by
  have hη0 : η ≠ 0 := by rintro rfl; exact hh (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))
  have hr : 0 ≤ √(quad a h u * quad a h t) / (2 * |h|) := by positivity
  have hr2 : (√(quad a h u * quad a h t) / (2 * |h|)) ^ 2 =
      quad a h u * quad a h t / (4 * η ^ 2) := by
    rw [div_pow, Real.sq_sqrt (mul_nonneg (quad_pos hh u).le (quad_pos hh t).le), mul_pow, sq_abs,
      hη]; norm_num
  refine ⟨⟨(u + t) / 2, ((a - u) * (a - t) + η ^ 2) / (2 * η)⟩, ?_, ?_, ?_⟩ <;>
    rw [dist_eq_iff _ _ hr, hr2] <;> unfold quad <;> rw [← hη] <;>
    simp only [Complex.ofReal_re, Complex.ofReal_im] <;> field_simp <;> ring

theorem axis_radius_mem {P : Finset ℂ} {a h u t : ℝ} (hh : h ≠ 0) (hu : (u : ℂ) ∈ P)
    (ht : (t : ℂ) ∈ P) (hz : (⟨a, h⟩ : ℂ) ∈ P) (hut : u ≠ t) :
    √(quad a h u * quad a h t) / (2 * |h|) ∈ radii P := by
  obtain ⟨c, h1, h2, h3⟩ := axis_circle (a := a) (u := u) (t := t) (rfl : h ^ 2 = h ^ 2) hh
  have hpos : 0 < √(quad a h u * quad a h t) / (2 * |h|) :=
    div_pos (Real.sqrt_pos.mpr (mul_pos (quad_pos hh u) (quad_pos hh t)))
      (mul_pos two_pos (abs_pos.mpr hh))
  refine mem_radii_of_dist hpos hu ht hz h1 h2 h3 (fun h => hut (Complex.ofReal_injective h)) ?_ ?_
  · intro h; exact hh (by simpa using (congrArg Complex.im h).symm)
  · intro h; exact hh (by simpa using (congrArg Complex.im h).symm)

theorem axis_radius_sq {a h u t : ℝ} (hh : h ≠ 0) :
    4 * h ^ 2 * (√(quad a h u * quad a h t) / (2 * |h|)) ^ 2 = quad a h u * quad a h t := by
  rw [div_pow, Real.sq_sqrt (mul_nonneg (quad_pos hh u).le (quad_pos hh t).le), mul_pow, sq_abs]
  field_simp
  ring

/-- The first part of Section 4. Two points off the axis are reflections of each other. -/
theorem line_case_normal {P : Finset ℂ} {T : Finset ℝ} (hT : ∀ t ∈ T, (t : ℂ) ∈ P) {m : ℕ}
    (hm : 1 ≤ m) (hs : 40 ≤ T.card) (hR : radiusCount P ≤ m * T.card)
    (hbig : 557568 * m ^ 4 < T.card) {a h b k : ℝ} (hz : (⟨a, h⟩ : ℂ) ∈ P)
    (hw : (⟨b, k⟩ : ℂ) ∈ P) (hh : h ≠ 0) (hk : k ≠ 0) (hne : (⟨a, h⟩ : ℂ) ≠ ⟨b, k⟩) :
    a = b ∧ k = -h := by
  classical
  by_contra hc
  have hne' : a ≠ b ∨ h ^ 2 ≠ k ^ 2 := by
    by_contra h0
    push Not at h0
    obtain ⟨rfl, h2⟩ := h0
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
    · exact hne (by rw [h3])
    · exact hc ⟨rfl, by linarith⟩
  let 𝓡 := (radii_finite P).toFinset
  have hRc : 𝓡.card = radiusCount P := (Set.ncard_eq_toFinset_card _ (radii_finite P)).symm
  have mem : ∀ r, r ∈ radii P → r ∈ 𝓡 := fun r hr => (Set.Finite.mem_toFinset _).mpr hr
  have h := product_growth (T := T) (X := 𝓡.image fun R => 4 * h ^ 2 * R ^ 2)
    (Y := 𝓡.image fun R => 4 * k ^ 2 * R ^ 2) (K := m * T.card) hh hk hne'
    (card_image_le.trans (hRc.trans_le hR)) (card_image_le.trans (hRc.trans_le hR))
    (fun u hu t ht htu => mem_image.mpr ⟨_, mem _ (axis_radius_mem hh (hT u hu) (hT t ht) hz
      htu.symm), axis_radius_sq hh⟩)
    (fun u hu t ht htu => mem_image.mpr ⟨_, mem _ (axis_radius_mem hk (hT u hu) (hT t ht) hw
      htu.symm), axis_radius_sq hk⟩) hs (by nlinarith)
  have hs0 : 0 < T.card ^ 4 := pow_pos (by omega) 4
  have : T.card ≤ 557568 * m ^ 4 := by
    refine Nat.le_of_mul_le_mul_right ?_ hs0
    calc T.card * T.card ^ 4 = T.card ^ 5 := by ring
      _ ≤ _ := h
      _ = _ := by ring
  omega

/-- The products of two different elements of a set of `d` positive numbers take at least
`2 d - 3` values. -/
theorem distinct_products {V W : Finset ℝ} (hV : ∀ x ∈ V, 0 < x)
    (hW : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → x * y ∈ W) : 2 * V.card ≤ W.card + 3 := by
  classical
  rcases le_or_gt V.card 1 with h1 | h1
  · omega
  have hne : V.Nonempty := card_pos.mp (by omega)
  set a := V.min' hne with ha
  set b := V.max' hne with hb
  have haV : a ∈ V := V.min'_mem hne
  have hbV : b ∈ V := V.max'_mem hne
  have hab : a < b := V.min'_lt_max'_of_card h1
  let S1 := (V.erase a).image (a * ·)
  let S2 := ((V.erase a).erase b).image (b * ·)
  have c1 : S1.card = V.card - 1 := by
    rw [card_image_of_injective _ (mul_right_injective₀ (hV a haV).ne'), card_erase_of_mem haV]
  have c2 : S2.card = V.card - 1 - 1 := by
    rw [card_image_of_injective _ (mul_right_injective₀ (hV b hbV).ne'),
      card_erase_of_mem (mem_erase.mpr ⟨hab.ne', hbV⟩), card_erase_of_mem haV]
  have hd : Disjoint S1 S2 := by
    rw [disjoint_left]
    intro x h1 h2
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h1
    obtain ⟨z, hz, h⟩ := mem_image.mp h2
    obtain ⟨-, hy⟩ := mem_erase.mp hy
    obtain ⟨-, hz⟩ := mem_erase.mp hz
    obtain ⟨hza, hz⟩ := mem_erase.mp hz
    have g1 : y ≤ b := V.le_max' y hy
    have g2 : a < z := lt_of_le_of_ne (V.min'_le z hz) (Ne.symm hza)
    have g3 := hV a haV
    have g4 := hV b hbV
    nlinarith
  have hsub : S1 ∪ S2 ⊆ W := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨hya, hy⟩ := mem_erase.mp hy
      exact hW a haV y hy hya.symm
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨hyb, hy⟩ := mem_erase.mp hy
      exact hW b hbV y (mem_erase.mp hy).2 hyb.symm
  have := card_le_card hsub
  rw [card_union_of_disjoint hd] at this
  omega

/-- A set with `s` points on the axis and one point off it has at least `s - 3` radii. -/
theorem axis_lower_bound {P : Finset ℂ} {T : Finset ℝ} (hT : ∀ t ∈ T, (t : ℂ) ∈ P) {a h : ℝ}
    (hh : h ≠ 0) (hz : (⟨a, h⟩ : ℂ) ∈ P) : T.card ≤ radiusCount P + 3 := by
  classical
  let 𝓡 := (radii_finite P).toFinset
  have hRc : 𝓡.card = radiusCount P := (Set.ncard_eq_toFinset_card _ (radii_finite P)).symm
  have h1 : 2 * (T.image (quad a h)).card ≤ (𝓡.image fun R => 4 * h ^ 2 * R ^ 2).card + 3 := by
    apply distinct_products
    · intro x hx
      obtain ⟨t, -, rfl⟩ := mem_image.mp hx
      exact quad_pos hh t
    · intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨_, (Set.Finite.mem_toFinset _).mpr (axis_radius_mem hh (hT u hu)
        (hT t ht) hz (fun h => hxy (by rw [h]))), axis_radius_sq hh⟩
  have h2 : T.card ≤ 2 * (T.image (quad a h)).card := by
    refine card_le_mul_card_image T 2 fun x hx => ?_
    obtain ⟨u, -, rfl⟩ := mem_image.mp hx
    refine (card_le_card (t := ({u, 2 * a - u} : Finset ℝ)) fun t ht => ?_).trans card_le_two
    rcases quad_eq_iff.mp (mem_filter.mp ht).2 with h | h
    · simp [h]
    · simp [show t = 2 * a - u by linarith]
  have h3 : (𝓡.image fun R => 4 * h ^ 2 * R ^ 2).card ≤ radiusCount P := hRc ▸ card_image_le
  omega

/-- The logarithms of the squared distances from `(a, h)`. -/
def logSet (T : Finset ℝ) (a h : ℝ) : Finset ℝ := T.image fun t => Real.log (quad a h t)

/-- `|L + L| - |L| ≤ R(P)` for a set with the points `T` on the axis and the point `(a, h)`. -/
theorem log_sum_lower {P : Finset ℂ} {T : Finset ℝ} (hT : ∀ t ∈ T, (t : ℂ) ∈ P) {a h : ℝ}
    (hh : h ≠ 0) (hz : (⟨a, h⟩ : ℂ) ∈ P) :
    (logSet T a h + logSet T a h).card ≤ radiusCount P + (logSet T a h).card := by
  classical
  let 𝓡 := (radii_finite P).toFinset
  have hRc : 𝓡.card = radiusCount P := (Set.ncard_eq_toFinset_card _ (radii_finite P)).symm
  have hsub : logSet T a h + logSet T a h ⊆
      (𝓡.image fun R => Real.log (4 * h ^ 2 * R ^ 2)) ∪ (logSet T a h).image fun l => l + l := by
    intro x hx
    obtain ⟨l, hl, l', hl', rfl⟩ := mem_add.mp hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hl
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hl'
    by_cases hut : u = t
    · subst hut
      exact mem_union_right _ (mem_image_of_mem (fun l => l + l) hl)
    · refine mem_union_left _ (mem_image.mpr ⟨_, (Set.Finite.mem_toFinset _).mpr
        (axis_radius_mem hh (hT u hu) (hT t ht) hz hut), ?_⟩)
      rw [axis_radius_sq hh, Real.log_mul (quad_pos hh u).ne' (quad_pos hh t).ne']
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add (card_image_le.trans hRc.le) card_image_le

/-- The circumcircle of two reflected points and a point on the axis. -/
theorem reflected_circle {a h t : ℝ} (hta : a ≠ t) (hh : h ≠ 0) :
    ∃ c : ℂ, dist (t : ℂ) c = quad a h t / (2 * |a - t|) ∧
      dist (⟨a, h⟩ : ℂ) c = quad a h t / (2 * |a - t|) ∧
      dist (⟨a, -h⟩ : ℂ) c = quad a h t / (2 * |a - t|) := by
  have h0 : a - t ≠ 0 := sub_ne_zero.mpr hta
  have hr : 0 ≤ quad a h t / (2 * |a - t|) := div_nonneg (quad_pos hh t).le (by positivity)
  have hr2 : (quad a h t / (2 * |a - t|)) ^ 2 = quad a h t ^ 2 / (4 * (a - t) ^ 2) := by
    rw [div_pow, mul_pow, sq_abs]; norm_num
  refine ⟨⟨(a ^ 2 + h ^ 2 - t ^ 2) / (2 * (a - t)), 0⟩, ?_, ?_, ?_⟩ <;>
    rw [dist_eq_iff _ _ hr, hr2] <;> unfold quad <;>
    simp only [Complex.ofReal_re, Complex.ofReal_im] <;> field_simp <;> ring

/-- `R(P) ≤ |L + L| + s` for a set with `s` points on the axis and reflected exceptions. The set
`P` may contain either or both of the exceptions. -/
theorem log_sum_upper {P : Finset ℂ} {T : Finset ℝ} {a h : ℝ} (hh : h ≠ 0)
    (hP : P ⊆ lineSetTwo T a h) :
    radiusCount P ≤ (logSet T a h + logSet T a h).card + T.card := by
  classical
  let A := (logSet T a h + logSet T a h).image fun l => √(Real.exp l) / (2 * |h|)
  let B := T.image fun t => quad a h t / (2 * |a - t|)
  have hsub : radii P ⊆ ((A ∪ B : Finset ℝ) : Set ℝ) := by
    intro r hr
    obtain ⟨-, x, hx, y, hy, z, hz, hd, c, h1, h2, h3⟩ := mem_radii.mp hr
    have two : ∀ {u t η : ℝ} {c : ℂ}, η ^ 2 = h ^ 2 → u ∈ T → t ∈ T → u ≠ t →
        dist (u : ℂ) c = r → dist (t : ℂ) c = r → dist (⟨a, η⟩ : ℂ) c = r → r ∈ A ∪ B := by
      intro u t η c hη hu ht hut e1 e2 e3
      have hη0 : η ≠ 0 := by
        rintro rfl; exact hh (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))
      obtain ⟨c', f1, f2, f3⟩ := axis_circle (a := a) (u := u) (t := t) hη hh
      have hdet : det (u : ℂ) (t : ℂ) ⟨a, η⟩ ≠ 0 := by
        simp only [det, Complex.ofReal_re, Complex.ofReal_im, sub_zero, sub_self, zero_mul]
        exact mul_ne_zero (sub_ne_zero.mpr hut.symm) hη0
      rw [radius_unique hdet e1 e2 e3 f1 f2 f3]
      refine mem_union_left _ (mem_image.mpr ⟨Real.log (quad a h u) + Real.log (quad a h t),
        add_mem_add (mem_image_of_mem _ hu) (mem_image_of_mem _ ht), ?_⟩)
      rw [Real.exp_add, Real.exp_log (quad_pos hh u), Real.exp_log (quad_pos hh t)]
    have one : ∀ {t : ℝ} {c : ℂ}, t ∈ T → det (t : ℂ) ⟨a, h⟩ ⟨a, -h⟩ ≠ 0 →
        dist (t : ℂ) c = r → dist (⟨a, h⟩ : ℂ) c = r → dist (⟨a, -h⟩ : ℂ) c = r → r ∈ A ∪ B := by
      intro t c ht hdet e1 e2 e3
      have hta : a ≠ t := by
        rintro rfl; apply hdet; simp [det]
      obtain ⟨c', f1, f2, f3⟩ := reflected_circle hta hh
      rw [radius_unique hdet e1 e2 e3 f1 f2 f3]
      exact mem_union_right _ (mem_image_of_mem _ ht)
    have cases : ∀ w ∈ P, (∃ t ∈ T, w = (t : ℂ)) ∨ w = ⟨a, h⟩ ∨ w = ⟨a, -h⟩ := by
      intro w hw
      have := hP hw
      simp only [lineSetTwo, axisSet, mem_insert, mem_image] at this
      rcases this with rfl | rfl | ⟨t, ht, rfl⟩
      · simp
      · simp
      · exact Or.inl ⟨t, ht, rfl⟩
    have hn : (-h) ^ 2 = h ^ 2 := by ring
    rw [mem_coe]
    have hxy : x ≠ y := by rintro rfl; apply hd; simp [det]
    have hxz : x ≠ z := by rintro rfl; apply hd; simp [det]
    have hyz : y ≠ z := by rintro rfl; apply hd; simp only [det]; ring
    rcases cases x hx with ⟨t, ht, rfl⟩ | rfl | rfl <;>
    rcases cases y hy with ⟨u, hu, rfl⟩ | rfl | rfl <;>
    rcases cases z hz with ⟨v, hv, rfl⟩ | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | exact absurd rfl hxz
    | exact absurd rfl hyz
    | exact two rfl ht hu (fun h => hxy (by rw [h])) h1 h2 h3
    | exact two hn ht hu (fun h => hxy (by rw [h])) h1 h2 h3
    | exact two rfl ht hv (fun h => hxz (by rw [h])) h1 h3 h2
    | exact two hn ht hv (fun h => hxz (by rw [h])) h1 h3 h2
    | exact two rfl hu hv (fun h => hyz (by rw [h])) h2 h3 h1
    | exact two hn hu hv (fun h => hyz (by rw [h])) h2 h3 h1
    | exact one ht (det_ne_zero_of_dist h1 h2 h3 hxy hxz hyz) h1 h2 h3
    | exact one ht (det_ne_zero_of_dist h1 h3 h2 hxz hxy hyz.symm) h1 h3 h2
    | exact one hu (det_ne_zero_of_dist h2 h1 h3 hxy.symm hyz hxz) h2 h1 h3
    | exact one hu (det_ne_zero_of_dist h2 h3 h1 hyz hxy.symm hxz.symm) h2 h3 h1
    | exact one hv (det_ne_zero_of_dist h3 h1 h2 hxz.symm hyz.symm hxy) h3 h1 h2
    | exact one hv (det_ne_zero_of_dist h3 h2 h1 hyz.symm hxz.symm hxy.symm) h3 h2 h1
    | exact absurd (by simp [det]) hd
  calc radiusCount P ≤ (A ∪ B).card := by
        rw [radiusCount, ← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub (finite_toSet _)
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add card_image_le card_image_le

/-- A rotation about a point of a line takes the line to the real axis. -/
theorem exists_motion {A B C : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) {z : ℂ} (hz : A * z.re + B * z.im = C) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ ∀ w : ℂ, A * w.re + B * w.im = C ↔ ((w - z) * e).im = 0 := by
  let d : ℂ := ⟨-B, -A⟩
  have hd : d ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [d, Complex.zero_re, Complex.zero_im, neg_eq_zero] at h1 h2
    rcases hAB with h | h
    · exact h h2
    · exact h h1
  have hn : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  refine ⟨d * ((‖d‖⁻¹ : ℝ) : ℂ), ?_, fun w => ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_inv_cancel₀ hn]
  · rw [← mul_assoc, Complex.im_mul_ofReal]
    simp only [d, Complex.mul_im, Complex.sub_re, Complex.sub_im]
    rw [mul_eq_zero, or_iff_left (inv_ne_zero hn), ← hz]
    constructor <;> intro h <;> linarith

end

end ErdosBalogDistinctCircumradii
