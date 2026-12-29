import Conjectures.ErdosBalogDistinctCircumradii.CircleCase
import Conjectures.ErdosBalogDistinctCircumradii.LineCase

/-!
# The inverse theorem

A large admissible set with at most `B n` radii is a circle together with its center, or lies on
a line except for one point or two reflected points.
-/

namespace ErdosBalogDistinctCircumradii

open Finset

noncomputable section

/-- All points but one lie on one circle, and the remaining point is its center. -/
def IsCenteredCircle (P : Finset ℂ) : Prop :=
  ∃ c ∈ P, ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ P, z ≠ c → dist z c = ρ

/-- After a rigid motion `w ↦ (w - z) * e`, all points but one or two lie on the real axis. If
there are two exceptions, they are reflections of each other in the axis. -/
def IsLineConfiguration (P : Finset ℂ) : Prop :=
  ∃ z e : ℂ, ‖e‖ = 1 ∧ ∃ (T : Finset ℝ) (a h : ℝ), h ≠ 0 ∧
    ((P.image fun w => (w - z) * e) = lineSet T a h ∨
      (P.image fun w => (w - z) * e) = lineSetTwo T a h)

theorem motion_injective {z e : ℂ} (he : ‖e‖ = 1) : Function.Injective fun w => (w - z) * e := by
  intro a b hab
  have : e ≠ 0 := by rintro h; rw [h] at he; simp at he
  exact sub_left_injective (mul_right_cancel₀ this hab)

theorem radiusCount_motion (P : Finset ℂ) {z e : ℂ} (he : ‖e‖ = 1) :
    radiusCount (P.image fun w => (w - z) * e) = radiusCount P := by
  unfold radiusCount; rw [radii_image P z e he]

theorem collinear_of_equation {P : Finset ℂ} {A B C : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0)
    (h : ∀ w ∈ P, A * w.re + B * w.im = C) : Collinear ℝ (P : Set ℂ) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  have hn : A ^ 2 + B ^ 2 ≠ 0 := by
    rcases hAB with h | h
    · have := sq_pos_of_ne_zero h; positivity
    · have := sq_pos_of_ne_zero h; positivity
  refine ⟨⟨C * A / (A ^ 2 + B ^ 2), C * B / (A ^ 2 + B ^ 2)⟩, ⟨-B, A⟩, fun w hw => ?_⟩
  refine ⟨(-B * w.re + A * w.im) / (A ^ 2 + B ^ 2), ?_⟩
  have hw := h w hw
  apply Complex.ext
  · simp only [vadd_eq_add, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    field_simp; linear_combination A * hw
  · simp only [vadd_eq_add, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
    field_simp; linear_combination B * hw

/-- A line configuration of `n` points has at least `n - 5` radii. -/
theorem line_configuration_lower {P : Finset ℂ} (h : IsLineConfiguration P) :
    P.card ≤ radiusCount P + 5 := by
  classical
  obtain ⟨z, e, he, T, a, h, hh, hP⟩ := h
  have hc : (P.image fun w => (w - z) * e).card = P.card :=
    card_image_of_injective _ (motion_injective he)
  rw [← hc, ← radiusCount_motion P he (z := z)]
  rcases hP with hP | hP <;> rw [hP]
  · have h1 := axis_lower_bound (P := lineSet T a h) (T := T)
      (fun t ht => mem_insert_of_mem (mem_axisSet.mpr ht)) hh (mem_insert_self _ _)
    have h2 : (lineSet T a h).card ≤ T.card + 1 := by
      rw [← card_axisSet T]; exact card_insert_le _ _
    omega
  · have h1 := axis_lower_bound (P := lineSetTwo T a h) (T := T)
      (fun t ht => mem_insert_of_mem (mem_insert_of_mem (mem_axisSet.mpr ht))) hh
      (mem_insert_self _ _)
    have h2 : (lineSetTwo T a h).card ≤ T.card + 2 := by
      rw [← card_axisSet T]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
    omega

/-- The case of a rich line, for an arbitrary line. -/
theorem line_case {P : Finset ℂ} (hP : ¬ Collinear ℝ (P : Set ℂ)) {A B C : ℝ}
    (hAB : A ≠ 0 ∨ B ≠ 0) {S : Finset ℂ} (hSP : S ⊆ P)
    (hS : ∀ w ∈ S, A * w.re + B * w.im = C) {m : ℕ} (hm : 1 ≤ m) (hs : 40 ≤ S.card)
    (hR : radiusCount P ≤ m * S.card) (hbig : 557568 * m ^ 4 < S.card) :
    IsLineConfiguration P := by
  classical
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨e, he, hiff⟩ := exists_motion hAB (hS z hz)
  set P' := P.image fun w => (w - z) * e with hP'
  set T := (P'.filter fun w => w.im = 0).image Complex.re with hTdef
  have hT : ∀ t, t ∈ T ↔ (t : ℂ) ∈ P' := by
    intro t
    constructor
    · intro ht
      obtain ⟨w, hw, rfl⟩ := mem_image.mp ht
      obtain ⟨hw, h0⟩ := mem_filter.mp hw
      rwa [show ((w.re : ℝ) : ℂ) = w from Complex.ext rfl (by simp [h0])]
    · intro ht
      exact mem_image.mpr ⟨_, mem_filter.mpr ⟨ht, Complex.ofReal_im t⟩, Complex.ofReal_re t⟩
  have hST : S.card ≤ T.card := by
    rw [← card_axisSet T, ← card_image_of_injective S (motion_injective he (z := z))]
    refine card_le_card fun w hw => ?_
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    have h0 := (hiff v).mp (hS v hv)
    have hr : ((((v - z) * e).re : ℝ) : ℂ) = (v - z) * e := Complex.ext rfl (by simp [h0])
    rw [← hr, mem_axisSet, hT, hr]
    exact mem_image_of_mem _ (hSP hv)
  have hRP : radiusCount P' ≤ m * T.card := by
    rw [hP', radiusCount_motion P he]; exact hR.trans (Nat.mul_le_mul_left _ hST)
  obtain ⟨x, hx, hxi⟩ : ∃ x ∈ P', x.im ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hP (collinear_of_equation hAB fun w hw => (hiff w).mpr (hc _ (mem_image_of_mem _ hw)))
  have hpair : ∀ y ∈ P', y.im ≠ 0 → y = x ∨ y = ⟨x.re, -x.im⟩ := by
    intro y hy hyi
    by_cases hyx : y = x
    · exact Or.inl hyx
    · obtain ⟨h1, h2⟩ := line_case_normal (P := P') (T := T) (fun t ht => (hT t).mp ht) hm
        (hs.trans hST) hRP (hbig.trans_le hST) (a := x.re) (h := x.im) (b := y.re) (k := y.im)
        hx hy hxi hyi (Ne.symm hyx)
      exact Or.inr (Complex.ext h1.symm h2)
  refine ⟨z, e, he, T, x.re, x.im, hxi, ?_⟩
  rw [← hP']
  by_cases hx' : (⟨x.re, -x.im⟩ : ℂ) ∈ P'
  · right
    ext y
    simp only [lineSetTwo, mem_insert]
    constructor
    · intro hy
      by_cases hyi : y.im = 0
      · right; right
        rw [show y = ((y.re : ℝ) : ℂ) from Complex.ext rfl (by simp [hyi])] at hy ⊢
        exact mem_axisSet.mpr ((hT _).mpr hy)
      · rcases hpair y hy hyi with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    · rintro (h | h | h)
      · rw [h]; exact hx
      · rw [h]; exact hx'
      · obtain ⟨t, ht, rfl⟩ := mem_image.mp h
        exact (hT t).mp ht
  · left
    ext y
    simp only [lineSet, mem_insert]
    constructor
    · intro hy
      by_cases hyi : y.im = 0
      · right
        rw [show y = ((y.re : ℝ) : ℂ) from Complex.ext rfl (by simp [hyi])] at hy ⊢
        exact mem_axisSet.mpr ((hT _).mpr hy)
      · rcases hpair y hy hyi with h | h
        · exact Or.inl h
        · exact absurd (h ▸ hy) hx'
    · rintro (h | h)
      · rw [h]; exact hx
      · obtain ⟨t, ht, rfl⟩ := mem_image.mp h
        exact (hT t).mp ht

/-- **Inverse theorem.** Fix `B`. If `n` is large and an admissible set of `n` points has at most
`B n` circumradii, then it is a circle with its center, or a line configuration with at least
`n - 5` radii. The only hypothesis is the subquadratic unit-circle bound. -/
theorem inverse_theorem (hU : UnitCircleBound) (B : ℝ) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → Admissible P → (radiusCount P : ℝ) ≤ B * P.card →
      IsCenteredCircle P ∨ (IsLineConfiguration P ∧ P.card ≤ radiusCount P + 5) := by
  classical
  obtain ⟨N, hN⟩ := exists_rich_curve hU B
  set b := ⌈B⌉₊ with hb
  set m := 4000 * b + 1 with hm
  have hm1 : 1 ≤ m := by omega
  refine ⟨max N (2000 * (36799488 * m ^ 6 + 557568 * m ^ 4 + 40)), fun P hP hadm hR => ?_⟩
  have hn1 : 2000 * (36799488 * m ^ 6 + 557568 * m ^ 4 + 40) ≤ P.card :=
    (le_max_right _ _).trans hP
  have hR' : radiusCount P ≤ b * P.card := by
    have : (radiusCount P : ℝ) ≤ (b : ℝ) * P.card :=
      hR.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil B) (Nat.cast_nonneg _))
    exact_mod_cast this
  have hrich := hN P ((le_max_left _ _).trans hP) hR
  have size : ∀ s : ℕ, P.card ≤ 2000 * s →
      40 ≤ s ∧ 36799488 * m ^ 6 < s ∧ 557568 * m ^ 4 < s ∧ 2 * radiusCount P + 1 ≤ m * s := by
    intro s hs
    refine ⟨by omega, by omega, by omega, ?_⟩
    have := Nat.mul_le_mul_left b hs
    have hs1 : 1 ≤ s := by omega
    rw [hm]; nlinarith
  unfold NoRichCurve at hrich
  rw [not_and_or] at hrich
  rcases hrich with h | h
  · push Not at h
    obtain ⟨A, B', C, hAB, hcard⟩ := h
    obtain ⟨s1, -, s3, s4⟩ := size _ hcard
    have := line_case hadm.1 hAB (filter_subset _ P) (fun w hw => (mem_filter.mp hw).2) hm1 s1
      (by omega) s3
    exact Or.inr ⟨this, line_configuration_lower this⟩
  · push Not at h
    obtain ⟨c, r, hr, hcard⟩ := h
    obtain ⟨s1, s2, -, s4⟩ := size _ hcard
    have hoff : ∀ z ∈ P, dist z c ≠ r → z = c := fun z hz hzc =>
      circle_case hr (filter_subset _ P) (fun w hw => (mem_filter.mp hw).2) hm1 s1 s4 s2 hz hzc
    obtain ⟨z, hz, hzc⟩ : ∃ z ∈ P, dist z c ≠ r := by
      by_contra hc
      push Not at hc
      exact hadm.2 ⟨c, r, fun p hp => hc p hp⟩
    refine Or.inl ⟨c, hoff z hz hzc ▸ hz, r, hr, fun w hw hwc => ?_⟩
    by_contra h
    exact hwc (hoff w hw h)

end

end ErdosBalogDistinctCircumradii
