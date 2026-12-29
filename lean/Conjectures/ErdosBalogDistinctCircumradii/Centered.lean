import Conjectures.ErdosBalogDistinctCircumradii.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Counting radii of a circle with its center

Points of a circle are described by their arguments in turns, elements of `ℝ / ℤ`. If `A` is the
set of arguments and `D = A - A`, then the circle points together with the center have
`⌈|D| / 2⌉` radii, less one if a third of a turn lies in `D`.
-/

namespace ErdosBalogDistinctCircumradii

open Finset
open scoped Pointwise

noncomputable section

/-- Arguments in turns, that is, elements of `ℝ / ℤ`. -/
abbrev Turn := AddCircle (1 : ℝ)

/-- The point of the unit circle with a given argument in turns. -/
def pt (a : Turn) : ℂ := (AddCircle.toCircle a : ℂ)

/-- The center `c` together with the points of the circle of radius `ρ` with arguments in `A`. -/
def centered (c : ℂ) (ρ : ℝ) (A : Finset Turn) : Finset ℂ :=
  insert c (A.image fun a => c + ρ * pt a)

/-- Half a turn and a third of a turn. -/
def half : Turn := ((1 / 2 : ℝ) : Turn)
def third : Turn := ((1 / 3 : ℝ) : Turn)

theorem pt_norm (a : Turn) : ‖pt a‖ = 1 := Circle.norm_coe _

theorem pt_sq (a : Turn) : (pt a).re ^ 2 + (pt a).im ^ 2 = 1 := by
  have h := Complex.sq_norm (pt a)
  rw [pt_norm, Complex.normSq_apply] at h
  linarith

theorem pt_injective : Function.Injective pt := fun _ _ h =>
  AddCircle.injective_toCircle one_ne_zero (Subtype.ext h)

theorem pt_add (a b : Turn) : pt (a + b) = pt a * pt b := by
  unfold pt; rw [AddCircle.toCircle_add, Circle.coe_mul]

theorem pt_neg (a : Turn) : pt (-a) = (starRingEnd ℂ) (pt a) := by
  unfold pt; rw [AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

theorem pt_zero : pt 0 = 1 := by
  unfold pt; rw [AddCircle.toCircle_zero, Circle.coe_one]

theorem pt_nsmul (n : ℕ) (a : Turn) : pt (n • a) = pt a ^ n := by
  unfold pt; rw [AddCircle.toCircle_nsmul, Circle.coe_pow]

theorem pt_coe (x : ℝ) : pt (x : Turn) = Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) := by
  unfold pt; rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]; norm_num

theorem pt_surj {w : ℂ} (hw : ‖w‖ = 1) : ∃ a : Turn, pt a = w := by
  refine ⟨((Complex.arg w / (2 * Real.pi) : ℝ) : Turn), ?_⟩
  rw [pt_coe, mul_div_cancel₀ _ (by positivity)]
  have := Complex.norm_mul_exp_arg_mul_I w
  rwa [hw, Complex.ofReal_one, one_mul] at this

/-- The cosine of an argument. -/
def cosT (a : Turn) : ℝ := (pt a).re

theorem cosT_sub (a b : Turn) :
    cosT (a - b) = (pt a).re * (pt b).re + (pt a).im * (pt b).im := by
  unfold cosT
  rw [sub_eq_add_neg, pt_add, pt_neg]
  simp [Complex.mul_re]

theorem cosT_neg (a : Turn) : cosT (-a) = cosT a := by unfold cosT; rw [pt_neg]; simp

theorem cosT_eq_iff {a b : Turn} : cosT a = cosT b ↔ a = b ∨ a = -b := by
  constructor
  · intro h
    have h1 := pt_sq a; have h2 := pt_sq b
    unfold cosT at h
    rw [h] at h1
    have h3 : (pt a).im ^ 2 = (pt b).im ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3 with h4 | h4
    · exact Or.inl (pt_injective (Complex.ext h h4))
    · refine Or.inr (pt_injective ?_)
      rw [pt_neg]; exact Complex.ext h (by simpa using h4)
  · rintro (rfl | rfl)
    · rfl
    · exact cosT_neg b

theorem pt_half : pt half = -1 := by
  unfold half; rw [pt_coe, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Complex.exp_pi_mul_I]

theorem cosT_zero : cosT 0 = 1 := by unfold cosT; rw [pt_zero]; rfl

theorem cosT_half : cosT half = -1 := by unfold cosT; rw [pt_half]; simp

theorem cosT_third : cosT third = -1 / 2 := by
  unfold cosT third
  rw [pt_coe, Complex.exp_ofReal_mul_I_re,
    show 2 * Real.pi * (1 / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

theorem neg_half : -half = half := by
  apply pt_injective; rw [pt_neg, pt_half]; simp

theorem half_ne_zero' : half ≠ 0 := by
  intro h; have := cosT_half; rw [h, cosT_zero] at this; norm_num at this

theorem eq_neg_self {a : Turn} (h : a = -a) : a = 0 ∨ a = half := by
  have h1 : (pt a).im = 0 := by
    have := congrArg (fun a => (pt a).im) h
    simp only [pt_neg, Complex.conj_im] at this; linarith
  have h2 := pt_sq a
  rw [h1] at h2
  have h3 : ((pt a).re - 1) * ((pt a).re + 1) = 0 := by linear_combination h2
  rcases mul_eq_zero.mp h3 with h | h
  · left; apply (cosT_eq_iff.mp (?_ : cosT a = cosT 0)).elim id (by simp)
    rw [cosT_zero]; unfold cosT; linarith
  · right; apply (cosT_eq_iff.mp (?_ : cosT a = cosT half)).elim id (by rw [neg_half]; exact id)
    rw [cosT_half]; unfold cosT; linarith

theorem cosT_gt {a : Turn} (h : a ≠ half) : -1 < cosT a := by
  have h1 := pt_sq a
  have h2 : -1 ≤ cosT a := by unfold cosT; nlinarith [sq_nonneg (pt a).im]
  refine lt_of_le_of_ne h2 fun h3 => h ?_
  rw [← cosT_half] at h3
  exact (cosT_eq_iff.mp h3.symm).elim id (by rw [neg_half]; exact id)

/-- Radius of the circle through the center and two circle points at an angle of cosine `x`. -/
def chordRadius (ρ x : ℝ) : ℝ := ρ / √(2 * (1 + x))

theorem chordRadius_sq {ρ x : ℝ} (hx : -1 < x) : chordRadius ρ x ^ 2 = ρ ^ 2 / (2 * (1 + x)) := by
  unfold chordRadius; rw [div_pow, Real.sq_sqrt (by linarith)]

theorem chordRadius_pos {ρ x : ℝ} (hρ : 0 < ρ) (hx : -1 < x) : 0 < chordRadius ρ x :=
  div_pos hρ (Real.sqrt_pos.mpr (by linarith))

theorem chordRadius_inj {ρ x y : ℝ} (hρ : 0 < ρ) (hx : -1 < x) (hy : -1 < y)
    (h : chordRadius ρ x = chordRadius ρ y) : x = y := by
  have h1 := congrArg (· ^ 2) h
  simp only [chordRadius_sq hx, chordRadius_sq hy] at h1
  have hx' : 1 + x ≠ 0 := by linarith
  have hy' : 1 + y ≠ 0 := by linarith
  field_simp at h1
  linarith

theorem chordRadius_eq (ρ : ℝ) : chordRadius ρ (-1 / 2) = ρ := by
  unfold chordRadius; norm_num

/-- The circle through the center and two circle points that are neither equal nor opposite. -/
theorem chord_circle (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {a b : Turn} (h : a - b ≠ half) :
    ∃ w : ℂ, dist c w = chordRadius ρ (cosT (a - b)) ∧
      dist (c + ρ * pt a) w = chordRadius ρ (cosT (a - b)) ∧
      dist (c + ρ * pt b) w = chordRadius ρ (cosT (a - b)) := by
  have hx := cosT_gt h
  have hr := (chordRadius_pos hρ hx).le
  have hr2 := chordRadius_sq (ρ := ρ) hx
  set x := cosT (a - b) with hxd
  rw [cosT_sub] at hxd
  have h1 := pt_sq a; have h2 := pt_sq b
  have hx' : 1 + x ≠ 0 := by linarith
  refine ⟨⟨c.re + ρ * ((pt a).re + (pt b).re) / (2 * (1 + x)),
    c.im + ρ * ((pt a).im + (pt b).im) / (2 * (1 + x))⟩, ?_, ?_, ?_⟩ <;>
    rw [dist_eq_iff _ _ hr, hr2] <;>
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  · field_simp
    linear_combination ρ ^ 2 * (h1 + h2 - 2 * hxd)
  · field_simp
    linear_combination ρ ^ 2 * ((1 + 2 * x) ^ 2 * h1 + h2 + 2 * (1 + 2 * x) * hxd)
  · field_simp
    linear_combination ρ ^ 2 * ((1 + 2 * x) ^ 2 * h2 + h1 + 2 * (1 + 2 * x) * hxd)

theorem mem_centered {c : ℂ} {ρ : ℝ} {A : Finset Turn} {z : ℂ} :
    z ∈ centered c ρ A ↔ z = c ∨ ∃ a ∈ A, z = c + ρ * pt a := by
  simp only [centered, mem_insert, mem_image, eq_comm]

theorem dist_circle_point (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (a : Turn) : dist (c + ρ * pt a) c = ρ := by
  rw [Complex.dist_eq, add_sub_cancel_left, norm_mul, pt_norm, Complex.norm_real,
    Real.norm_of_nonneg hρ.le, mul_one]

theorem circle_point_ne (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (a : Turn) : c + ρ * pt a ≠ c := by
  intro h; have := dist_circle_point c hρ a; rw [h, dist_self] at this; linarith

theorem circle_point_injective (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    Function.Injective fun a : Turn => c + ρ * pt a := by
  intro a b h
  have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  exact pt_injective (mul_left_cancel₀ this (add_left_cancel h))

theorem card_centered (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (A : Finset Turn) :
    (centered c ρ A).card = A.card + 1 := by
  unfold centered
  rw [card_insert_of_notMem, card_image_of_injective _ (circle_point_injective c hρ)]
  intro h
  obtain ⟨a, -, ha⟩ := mem_image.mp h
  exact circle_point_ne c hρ a ha

/-- Opposite circle points are collinear with the center. -/
theorem det_opposite (c : ℂ) (ρ : ℝ) {a b : Turn} (h : a - b = half) :
    det c (c + ρ * pt a) (c + ρ * pt b) = 0 := by
  have : a = half + b := by rw [← h]; abel
  rw [this, pt_add, pt_half]
  simp only [det, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    neg_one_mul, Complex.neg_re, Complex.neg_im]
  ring

open Classical in
/-- The nonzero differences other than half a turn. -/
def properDiffs (A : Finset Turn) : Finset Turn := (A - A).filter fun d => d ≠ 0 ∧ d ≠ half

theorem radii_centered (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {A : Finset Turn} (hA : 3 ≤ A.card) :
    radii (centered c ρ A) =
      ((insert ρ ((properDiffs A).image fun d => chordRadius ρ (cosT d)) : Finset ℝ) : Set ℝ) := by
  classical
  ext r
  rw [mem_coe]
  constructor
  · intro hr
    obtain ⟨-, x, hx, y, hy, z, hz, hd, w, h1, h2, h3⟩ := mem_radii.mp hr
    have hxy : x ≠ y := by rintro rfl; apply hd; simp [det]
    have hxz : x ≠ z := by rintro rfl; apply hd; simp [det]
    have hyz : y ≠ z := by rintro rfl; apply hd; simp only [det]; ring
    have key : ∀ {a b : Turn}, a ∈ A → b ∈ A → c + ρ * pt a ≠ c + ρ * pt b → dist c w = r →
        dist (c + ρ * pt a) w = r → dist (c + ρ * pt b) w = r →
        r ∈ insert ρ ((properDiffs A).image fun d => chordRadius ρ (cosT d)) := by
      intro a b ha hb hab e1 e2 e3
      have hdet := det_ne_zero_of_dist e1 e2 e3 (circle_point_ne c hρ a).symm
        (circle_point_ne c hρ b).symm hab
      have hh : a - b ≠ half := fun h => hdet (det_opposite c ρ h)
      obtain ⟨w', f1, f2, f3⟩ := chord_circle c hρ hh
      rw [radius_unique hdet e1 e2 e3 f1 f2 f3]
      refine mem_insert_of_mem (mem_image.mpr ⟨a - b, mem_filter.mpr ⟨sub_mem_sub ha hb, ?_, hh⟩,
        rfl⟩)
      intro h; exact hab (by rw [sub_eq_zero.mp h])
    rcases mem_centered.mp hx with rfl | ⟨a, ha, rfl⟩ <;>
    rcases mem_centered.mp hy with rfl | ⟨b, hb, rfl⟩ <;>
    rcases mem_centered.mp hz with rfl | ⟨d, hd', rfl⟩
    · exact absurd rfl hxy
    · exact absurd rfl hxy
    · exact absurd rfl hxz
    · exact key hb hd' hyz h1 h2 h3
    · exact absurd rfl hyz
    · exact key ha hd' hxz h2 h1 h3
    · exact key ha hb hxy h3 h1 h2
    · rw [radius_unique hd h1 h2 h3 (dist_circle_point c hρ a) (dist_circle_point c hρ b)
        (dist_circle_point c hρ d)]
      exact mem_insert_self _ _
  · intro hr
    rcases mem_insert.mp hr with rfl | hr
    · obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := two_lt_card.mp (show 2 < A.card from hA)
      have inj := circle_point_injective c hρ
      exact mem_radii_of_dist hρ (mem_centered.mpr (Or.inr ⟨a, ha, rfl⟩))
        (mem_centered.mpr (Or.inr ⟨b, hb, rfl⟩)) (mem_centered.mpr (Or.inr ⟨d, hd, rfl⟩))
        (dist_circle_point c hρ a) (dist_circle_point c hρ b) (dist_circle_point c hρ d)
        (inj.ne hab) (inj.ne had) (inj.ne hbd)
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hr
      obtain ⟨he, h0, hh⟩ := mem_filter.mp he
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp he
      obtain ⟨w, f1, f2, f3⟩ := chord_circle c hρ hh
      exact mem_radii_of_dist (chordRadius_pos hρ (cosT_gt hh)) (mem_centered.mpr (Or.inl rfl))
        (mem_centered.mpr (Or.inr ⟨a, ha, rfl⟩)) (mem_centered.mpr (Or.inr ⟨b, hb, rfl⟩)) f1 f2 f3
        (circle_point_ne c hρ a).symm (circle_point_ne c hρ b).symm
        ((circle_point_injective c hρ).ne fun h => h0 (sub_eq_zero.mpr h))

theorem neg_mem_diff {A : Finset Turn} {d : Turn} (h : d ∈ A - A) : -d ∈ A - A := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp h
  rw [neg_sub]; exact sub_mem_sub hb ha

theorem card_properDiffs (A : Finset Turn) :
    (properDiffs A).card = 2 * ((properDiffs A).image cosT).card := by
  classical
  rw [mul_comm]
  refine (card_eq_sum_card_image cosT _).trans (sum_const_nat fun x hx => ?_)
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
  obtain ⟨hdA, h0, hh⟩ := mem_filter.mp hd
  have hne : d ≠ -d := fun h => (eq_neg_self h).elim h0 hh
  rw [← card_pair hne]
  congr 1
  ext e
  simp only [mem_filter, mem_insert, mem_singleton, cosT_eq_iff]
  constructor
  · exact fun h => h.2
  · rintro (rfl | rfl)
    · exact ⟨hd, Or.inl rfl⟩
    · refine ⟨mem_filter.mpr ⟨neg_mem_diff hdA, neg_ne_zero.mpr h0, fun h => hh ?_⟩, Or.inr rfl⟩
      rw [← neg_neg d, h, neg_half]

open Classical in
theorem card_diff_eq {A : Finset Turn} (hA : A.Nonempty) :
    (A - A).card = (properDiffs A).card + 1 + if half ∈ A - A then 1 else 0 := by
  have h0 : (0 : Turn) ∈ A - A := by
    obtain ⟨a, ha⟩ := hA; rw [← sub_self a]; exact sub_mem_sub ha ha
  have hsplit := card_filter_add_card_filter_not (s := A - A) fun d => d ≠ 0 ∧ d ≠ half
  have : ((A - A).filter fun d => ¬ (d ≠ 0 ∧ d ≠ half)) =
      if half ∈ A - A then {0, half} else {0} := by
    ext d
    simp only [mem_filter, not_and_or, not_not]
    split_ifs with h
    · simp only [mem_insert, mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl)
        · exact ⟨h0, Or.inl rfl⟩
        · exact ⟨h, Or.inr rfl⟩
    · simp only [mem_singleton]
      constructor
      · rintro ⟨h1, rfl | rfl⟩
        · rfl
        · exact absurd h1 h
      · rintro rfl; exact ⟨h0, Or.inl rfl⟩
  rw [this] at hsplit
  unfold properDiffs
  split_ifs at hsplit ⊢ with h
  · rw [card_pair half_ne_zero'.symm] at hsplit; omega
  · rw [card_singleton] at hsplit; omega

open Classical in
/-- **Formula (1) of the source.** With `D = A - A`, the points with arguments `A` on a circle
together with its center have `⌈|D| / 2⌉ - 1_{1/3 ∈ D}` different circumradii. -/
theorem radiusCount_centered (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {A : Finset Turn} (hA : 3 ≤ A.card) :
    radiusCount (centered c ρ A) =
      ((A - A).card + 1) / 2 - if third ∈ A - A then 1 else 0 := by
  have hne : A.Nonempty := card_pos.mp (by omega)
  have h1 := card_diff_eq hne
  have h2 := card_properDiffs A
  set V := (properDiffs A).image cosT with hV
  have himg : ((properDiffs A).image fun d => chordRadius ρ (cosT d)) = V.image (chordRadius ρ) := by
    rw [hV, image_image]; rfl
  have hgt : ∀ x ∈ V, -1 < x := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    exact cosT_gt (mem_filter.mp hd).2.2
  have hcV : (V.image (chordRadius ρ)).card = V.card :=
    card_image_of_injOn fun x hx y hy h => chordRadius_inj hρ (hgt x hx) (hgt y hy) h
  have hthird : ρ ∈ V.image (chordRadius ρ) ↔ third ∈ A - A := by
    constructor
    · intro h
      obtain ⟨x, hx, hxρ⟩ := mem_image.mp h
      rw [← chordRadius_eq ρ] at hxρ
      have hx3 : x = -1 / 2 := by
        have h' := hxρ
        rw [chordRadius_eq] at h'
        exact chordRadius_inj hρ (hgt x hx) (by norm_num) (by rw [h', chordRadius_eq])
      obtain ⟨d, hd, hdx⟩ := mem_image.mp hx
      rw [hx3, ← cosT_third] at hdx
      have hdA := (mem_filter.mp hd).1
      rcases cosT_eq_iff.mp hdx with h | h
      · rwa [← h]
      · have := neg_mem_diff hdA; rwa [h, neg_neg] at this
    · intro h
      refine mem_image.mpr ⟨-1 / 2, mem_image.mpr ⟨third, mem_filter.mpr ⟨h, ?_, ?_⟩, cosT_third⟩,
        chordRadius_eq ρ⟩
      · intro h0; have := cosT_third; rw [h0, cosT_zero] at this; norm_num at this
      · intro h0; have := cosT_third; rw [h0, cosT_half] at this; norm_num at this
  rw [radiusCount, radii_centered c hρ hA, Set.ncard_coe_finset, himg]
  by_cases h3 : third ∈ A - A
  · rw [insert_eq_of_mem (hthird.mpr h3), hcV, ite_eq_left h3]
    split_ifs at h1 <;> omega
  · rw [card_insert_of_notMem (fun h => h3 (hthird.mp h)), hcV, ite_eq_right h3]
    split_ifs at h1 <;> omega

/-- In the centered family, `|D| ≤ 2 R(P) + 2` and `2 R(P) ≤ |D| + 1`. -/
theorem card_diff_le (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {A : Finset Turn} (hA : 3 ≤ A.card) :
    (A - A).card ≤ 2 * radiusCount (centered c ρ A) + 2 ∧
      2 * radiusCount (centered c ρ A) ≤ (A - A).card + 1 := by
  classical
  rw [radiusCount_centered c hρ hA]
  split_ifs <;> omega

/-- A set whose points other than `c` lie on a circle with center `c`, in parametrized form. -/
theorem exists_param {P : Finset ℂ} {c : ℂ} (hc : c ∈ P) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ z ∈ P, z ≠ c → dist z c = ρ) :
    ∃ A : Finset Turn, P = centered c ρ A ∧ A.card + 1 = P.card := by
  classical
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hex : ∀ z ∈ P.erase c, ∃ a : Turn, z = c + ρ * pt a := by
    intro z hz
    obtain ⟨hzc, hz⟩ := mem_erase.mp hz
    obtain ⟨a, ha⟩ := pt_surj (w := (z - c) / ρ) (by
      rw [norm_div, ← Complex.dist_eq, h z hz hzc, Complex.norm_real, Real.norm_of_nonneg hρ.le,
        div_self hρ.ne'])
    exact ⟨a, by rw [ha]; field_simp; ring⟩
  choose! f hf using hex
  have hP : P = centered c ρ ((P.erase c).image f) := by
    ext z
    rw [mem_centered]
    constructor
    · intro hz
      by_cases hzc : z = c
      · exact Or.inl hzc
      · have hz' := mem_erase.mpr ⟨hzc, hz⟩
        exact Or.inr ⟨f z, mem_image_of_mem _ hz', hf z hz'⟩
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact hc
      · obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
        rw [← hf z hz]; exact (mem_erase.mp hz).2
  exact ⟨_, hP, by conv_rhs => rw [hP, card_centered c hρ]⟩

end

end ErdosBalogDistinctCircumradii
