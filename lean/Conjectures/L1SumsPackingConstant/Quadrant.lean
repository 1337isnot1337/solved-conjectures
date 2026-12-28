import Conjectures.L1SumsPackingConstant.Recursion
import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Absolute norms on the plane and Lemma 6

An `AbsoluteNorm` is a norm `N` on the plane with `N(s, t) = N(|s|, |t|)`, and `AbsSum N Y Z` is
`Y × Z` with the norm `N(‖y‖, ‖z‖)`. The module proves the lemma on unit vectors of the quadrant
(Lemma 6). Theorem 3 is deduced from it in `L1SumsPackingConstant.TwoCopies`.
-/

open Set

namespace L1SumsPackingConstant

universe u

/-- A norm on `ℝ²` that depends only on the absolute values of the coordinates. -/
structure AbsoluteNorm extends Seminorm ℝ (ℝ × ℝ) where
  /-- Only the zero vector has norm zero. -/
  eq_zero' : ∀ x, toSeminorm x = 0 → x = 0
  /-- The norm depends only on the absolute values of the coordinates. -/
  abs' : ∀ s t, toSeminorm (|s|, |t|) = toSeminorm (s, t)

namespace AbsoluteNorm

variable (N : AbsoluteNorm)

/-- The value of the norm at `(s, t)`. -/
def val (s t : ℝ) : ℝ := N.toSeminorm (s, t)

theorem val_nonneg (s t : ℝ) : 0 ≤ N.val s t := apply_nonneg _ _

theorem val_add (s t s' t' : ℝ) : N.val (s + s') (t + t') ≤ N.val s t + N.val s' t' :=
  map_add_le_add N.toSeminorm (s, t) (s', t')

theorem val_smul (c s t : ℝ) : N.val (c * s) (c * t) = |c| * N.val s t :=
  map_smul_eq_mul N.toSeminorm c (s, t)

theorem val_abs (s t : ℝ) : N.val |s| |t| = N.val s t := N.abs' s t

theorem val_eq_zero {s t : ℝ} (h : N.val s t = 0) : s = 0 ∧ t = 0 := by
  simpa using N.eq_zero' (s, t) h

theorem val_zero : N.val 0 0 = 0 := map_zero N.toSeminorm

theorem val_pos {s t : ℝ} (h : s ≠ 0 ∨ t ≠ 0) : 0 < N.val s t := by
  refine (N.val_nonneg s t).lt_of_ne' fun h0 => ?_
  have := N.val_eq_zero h0
  tauto

/-- Convexity along a segment, in coordinates. -/
theorem val_combo {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s t s' t' : ℝ) :
    N.val (a * s + b * s') (a * t + b * t') ≤ a * N.val s t + b * N.val s' t' := by
  refine (N.val_add _ _ _ _).trans ?_
  rw [val_smul, val_smul, abs_of_nonneg ha, abs_of_nonneg hb]

theorem val_mono_left {s s' : ℝ} (t : ℝ) (h0 : 0 ≤ s) (h : s ≤ s') : N.val s t ≤ N.val s' t := by
  rcases h0.eq_or_lt with rfl | h0
  · have h1 := N.val_combo (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) s' t (-s') t
    have h2 : N.val (-s') t = N.val s' t := by rw [← val_abs, abs_neg, val_abs]
    rw [h2] at h1
    have e1 : 1 / 2 * s' + 1 / 2 * -s' = 0 := by ring
    have e2 : 1 / 2 * t + 1 / 2 * t = t := by ring
    rw [e1, e2] at h1
    linarith
  · have hs' : 0 < s' := h0.trans_le h
    have hq : s / s' ≤ 1 := (div_le_one hs').2 h
    have hq0 : 0 < s / s' := by positivity
    have h1 := N.val_combo (a := (1 + s / s') / 2) (b := (1 - s / s') / 2) (by linarith)
      (by linarith) s' t (-s') t
    have h2 : N.val (-s') t = N.val s' t := by rw [← val_abs, abs_neg, val_abs]
    rw [h2] at h1
    have e1 : (1 + s / s') / 2 * s' + (1 - s / s') / 2 * -s' = s := by field_simp; ring
    have e2 : (1 + s / s') / 2 * t + (1 - s / s') / 2 * t = t := by ring
    rw [e1, e2] at h1
    linarith

/-- The norm with exchanged coordinates. -/
def swap : AbsoluteNorm where
  toSeminorm := N.toSeminorm.comp (LinearMap.prod (LinearMap.snd ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ))
  eq_zero' := by
    rintro ⟨s, t⟩ h
    have := N.val_eq_zero (s := t) (t := s) h
    simp [this.1, this.2]
  abs' := fun s t => N.abs' t s

/-- An absolute norm is monotone on the quadrant. -/
theorem val_mono {s s' t t' : ℝ} (hs : 0 ≤ s) (hs' : s ≤ s') (ht : 0 ≤ t) (ht' : t ≤ t') :
    N.val s t ≤ N.val s' t' :=
  (N.val_mono_left t hs hs').trans (N.swap.val_mono_left s' ht ht')

theorem val_le_add (s t : ℝ) : N.val s t ≤ |s| * N.val 1 0 + |t| * N.val 0 1 := by
  rw [← val_smul, ← val_smul]
  simpa using N.val_add (s * 1) (s * 0) (t * 0) (t * 1)

theorem continuous : Continuous N.toSeminorm := by
  have hC : 0 ≤ N.val 1 0 + N.val 0 1 := add_nonneg (N.val_nonneg _ _) (N.val_nonneg _ _)
  let C : NNReal := (N.val 1 0 + N.val 0 1).toNNReal
  refine Seminorm.continuous_of_le (q := C • normSeminorm ℝ (ℝ × ℝ)) ?_ ?_
  · exact continuous_norm.const_smul C
  · rintro ⟨s, t⟩
    refine (N.val_le_add s t).trans ?_
    change _ ≤ (C : ℝ) * ‖(s, t)‖
    rw [Real.coe_toNNReal _ hC]
    have h1 : |s| ≤ ‖(s, t)‖ := norm_fst_le (s, t)
    have h2 : |t| ≤ ‖(s, t)‖ := norm_snd_le (s, t)
    have := mul_le_mul_of_nonneg_right h1 (N.val_nonneg 1 0)
    have := mul_le_mul_of_nonneg_right h2 (N.val_nonneg 0 1)
    linarith

/-- The main inequality of Lemma 6. Let `(x, y)` be a unit vector whose direction lies strictly
between those of `(s, t)` and `(s', t')`, where `(s, t)` has norm at least 1. If the sums of
`(x, y)` with both vectors have norm less than 2, then `(s, t) + (s', t')` has norm less than 2. -/
theorem sum_lt_two_of_between {x y s t s' t' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : N.val x y = 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : 0 ≤ s') (ht' : 0 ≤ t') (hp : 1 ≤ N.val s t)
    (h1 : t * x < s * y) (h2 : s' * y < t' * x)
    (hpq : N.val (s + x) (t + y) < 2) (hpq' : N.val (s' + x) (t' + y) < 2) :
    N.val (s + s') (t + t') < 2 := by
  have hy0 : 0 < y := by
    rcases hy.eq_or_lt with rfl | h
    · nlinarith [mul_nonneg ht hx]
    · exact h
  have hx0 : 0 < x := by
    rcases hx.eq_or_lt with rfl | h
    · nlinarith [mul_nonneg hs' hy]
    · exact h
  have hΔ : 0 < s * t' - t * s' := by
    have h3 : (t * x) * (s' * y) < (s * y) * (t' * x) :=
      mul_lt_mul'' h1 h2 (by positivity) (by positivity)
    have h4 : 0 < (s * t' - t * s') * (x * y) := by linarith
    exact pos_of_mul_pos_left h4 (by positivity)
  obtain ⟨a, ha⟩ : ∃ a, a = (x * t' - y * s') / (s * t' - t * s') := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (s * y - t * x) / (s * t' - t * s') := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact div_pos (by linarith) hΔ
  have hb0 : 0 < b := by rw [hb]; exact div_pos (by linarith) hΔ
  have hΔ' := hΔ.ne'
  have ex : a * s + b * s' = x := by
    rw [ha, hb, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ']; ring
  have ey : a * t + b * t' = y := by
    rw [ha, hb, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ']; ring
  have ha1 : a ≤ 1 := by
    have h5 : N.val (a * s) (a * t) ≤ N.val x y :=
      N.val_mono (by positivity) (by nlinarith [mul_nonneg hb0.le hs']) (by positivity)
        (by nlinarith [mul_nonneg hb0.le ht'])
    rw [val_smul, abs_of_pos ha0, hq] at h5
    nlinarith
  have hc : 1 < a + b := by
    have h6 := N.val_combo ha0.le hb0.le (s + x) (t + y) (s' + x) (t' + y)
    have e1 : a * (s + x) + b * (s' + x) = (1 + (a + b)) * x := by linear_combination ex
    have e2 : a * (t + y) + b * (t' + y) = (1 + (a + b)) * y := by linear_combination ey
    rw [e1, e2, val_smul, hq, abs_of_pos (by positivity)] at h6
    have := mul_lt_mul_of_pos_left hpq ha0
    have := mul_lt_mul_of_pos_left hpq' hb0
    linarith
  have h7 := N.val_combo (sub_nonneg.2 ha1) ha0.le (s + x) (t + y) (s' + x) (t' + y)
  have e1 : (1 - a) * (s + x) + a * (s' + x) = s + (a + b) * s' := by linear_combination -ex
  have e2 : (1 - a) * (t + y) + a * (t' + y) = t + (a + b) * t' := by linear_combination -ey
  rw [e1, e2] at h7
  have h8 : N.val (s + s') (t + t') ≤ N.val (s + (a + b) * s') (t + (a + b) * t') :=
    N.val_mono (by positivity) (by nlinarith) (by positivity) (by nlinarith)
  have h9 := mul_lt_mul_of_pos_left hpq' ha0
  have h10 := mul_le_mul_of_nonneg_left hpq.le (sub_nonneg.2 ha1)
  linarith

/-- **Lemma 6.** For a family of points of the quadrant with norms at least 1 and pairwise sums of
norm at least 2, some unit vector of the quadrant has a sum of norm at least 2 with every one of
the points. The unit vectors are parametrized by the segment from `(1, 0)` to `(0, 1)`. -/
theorem exists_unit_vector {I : Type*} (s t : I → ℝ) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    (h1 : ∀ i, 1 ≤ N.val (s i) (t i))
    (h2 : ∀ i j, i ≠ j → 2 ≤ N.val (s i + s j) (t i + t j)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ N.val a b = 1 ∧ ∀ i, 2 ≤ N.val (s i + a) (t i + b) := by
  let n : ℝ → ℝ := fun θ => N.val (1 - θ) θ
  have hn : ∀ θ, 0 < n θ := fun θ => N.val_pos (by
    by_cases h : θ = 0
    · left; simp [h]
    · exact Or.inr h)
  have hnc : Continuous n := N.continuous.comp (by fun_prop)
  let x : ℝ → ℝ := fun θ => (n θ)⁻¹ * (1 - θ)
  let y : ℝ → ℝ := fun θ => (n θ)⁻¹ * θ
  have hinv : Continuous fun θ => (n θ)⁻¹ := hnc.inv₀ fun θ => (hn θ).ne'
  have hxc : Continuous x := hinv.mul (by fun_prop)
  have hyc : Continuous y := hinv.mul continuous_id
  have hxy : ∀ θ, N.val (x θ) (y θ) = 1 := by
    intro θ
    simp only [x, y]
    rw [val_smul, abs_of_pos (inv_pos.2 (hn θ))]
    exact inv_mul_cancel₀ (hn θ).ne'
  have hclose : ∀ i, IsOpen {θ | N.val (s i + x θ) (t i + y θ) < 2} := fun i =>
    isOpen_lt (N.continuous.comp ((continuous_const.add hxc).prodMk (continuous_const.add hyc)))
      continuous_const
  let U : Set ℝ := ⋃ i, {θ | t i * x θ < s i * y θ} ∩ {θ | N.val (s i + x θ) (t i + y θ) < 2}
  let V : Set ℝ := ⋃ i, {θ | s i * y θ < t i * x θ} ∩ {θ | N.val (s i + x θ) (t i + y θ) < 2}
  have hU : IsOpen U := isOpen_iUnion fun i =>
    (isOpen_lt (continuous_const.mul hxc) (continuous_const.mul hyc)).inter (hclose i)
  have hV : IsOpen V := isOpen_iUnion fun i =>
    (isOpen_lt (continuous_const.mul hyc) (continuous_const.mul hxc)).inter (hclose i)
  have hx0 : ∀ θ ∈ Icc (0 : ℝ) 1, 0 ≤ x θ := fun θ hθ =>
    mul_nonneg (inv_pos.2 (hn θ)).le (by linarith [hθ.2])
  have hy0 : ∀ θ ∈ Icc (0 : ℝ) 1, 0 ≤ y θ := fun θ hθ =>
    mul_nonneg (inv_pos.2 (hn θ)).le hθ.1
  by_contra! hc
  have hcov : Icc (0 : ℝ) 1 ⊆ U ∪ V := by
    intro θ hθ
    obtain ⟨i, hi⟩ := hc (x θ) (y θ) (hx0 θ hθ) (hy0 θ hθ) (hxy θ)
    rcases lt_trichotomy (t i * x θ) (s i * y θ) with h | h | h
    · exact Or.inl (mem_iUnion.2 ⟨i, h, hi⟩)
    · exfalso
      -- here `(s i, t i)` is a multiple of the unit vector
      have hr : (n θ)⁻¹ * (t i * (1 - θ)) = (n θ)⁻¹ * (s i * θ) := by
        simp only [x, y] at h; linarith
      have hr' := mul_left_cancel₀ (inv_pos.2 (hn θ)).ne' hr
      obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (s i + t i) * n θ := ⟨_, rfl⟩
      have hρ0 : 0 ≤ ρ := by
        rw [hρ]; exact mul_nonneg (add_nonneg (hs i) (ht i)) (hn θ).le
      have hnθ := (hn θ).ne'
      have ex : s i = ρ * x θ := by
        simp only [x, hρ]; field_simp; linarith
      have ey : t i = ρ * y θ := by
        simp only [y, hρ]; field_simp; linarith
      have e1 := h1 i
      rw [ex, ey, val_smul, hxy, abs_of_nonneg hρ0, mul_one] at e1
      have e2 : N.val (s i + x θ) (t i + y θ) = ρ + 1 := by
        have : N.val ((ρ + 1) * x θ) ((ρ + 1) * y θ) = ρ + 1 := by
          rw [val_smul, hxy, abs_of_nonneg (by linarith), mul_one]
        rw [← this]; congr 1 <;> linarith
      linarith
    · exact Or.inr (mem_iUnion.2 ⟨i, h, hi⟩)
  have h0U : (0 : ℝ) ∉ U := by
    intro h
    obtain ⟨i, hi, -⟩ := mem_iUnion.1 h
    have hi' : t i * x 0 < s i * y 0 := hi
    have : y 0 = 0 := by simp [y]
    rw [this, mul_zero] at hi'
    exact absurd hi' (not_lt.2 (mul_nonneg (ht i) (hx0 0 (by simp))))
  have h1V : (1 : ℝ) ∉ V := by
    intro h
    obtain ⟨i, hi, -⟩ := mem_iUnion.1 h
    have hi' : s i * y 1 < t i * x 1 := hi
    have : x 1 = 0 := by simp [x]
    rw [this, mul_zero] at hi'
    exact absurd hi' (not_lt.2 (mul_nonneg (hs i) (hy0 1 (by simp))))
  have hV0 : (Icc (0 : ℝ) 1 ∩ V).Nonempty :=
    ⟨0, by simp, (hcov (by simp)).resolve_left h0U⟩
  have hU1 : (Icc (0 : ℝ) 1 ∩ U).Nonempty :=
    ⟨1, by simp, (hcov (by simp)).resolve_right h1V⟩
  obtain ⟨θ, hθ, hθU, hθV⟩ := isPreconnected_Icc U V hU hV hcov hU1 hV0
  obtain ⟨i, hi, hi2⟩ := mem_iUnion.1 hθU
  obtain ⟨j, hj, hj2⟩ := mem_iUnion.1 hθV
  have hij : i ≠ j := by
    rintro rfl
    exact lt_asymm (show t i * x θ < s i * y θ from hi) hj
  exact absurd (N.sum_lt_two_of_between (hx0 θ hθ) (hy0 θ hθ) (hxy θ) (hs i) (ht i) (hs j) (ht j) (h1 i)
    hi hj hi2 hj2) (not_lt.2 (h2 i j hij))

end AbsoluteNorm

/-- The space `Y × Z` with the norm `N(‖y‖, ‖z‖)`. -/
def AbsSum (_N : AbsoluteNorm) (Y Z : Type*) : Type _ := Y × Z

namespace AbsSum

variable {N : AbsoluteNorm} {Y Z : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Z]

instance : AddCommGroup (AbsSum N Y Z) := inferInstanceAs (AddCommGroup (Y × Z))

noncomputable instance : NormedAddCommGroup (AbsSum N Y Z) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x : Y × Z => N.val ‖x.1‖ ‖x.2‖
      map_zero' := by
        change N.val ‖(0 : Y)‖ ‖(0 : Z)‖ = 0
        simp [N.val_zero]
      add_le' := fun x y =>
        (N.val_mono (norm_nonneg _) (norm_add_le _ _) (norm_nonneg _) (norm_add_le _ _)).trans
          (N.val_add _ _ _ _)
      neg' := fun x => by
        change N.val ‖-x.1‖ ‖-x.2‖ = _
        rw [norm_neg, norm_neg]
      eq_zero_of_map_eq_zero' := fun x h => by
        have := N.val_eq_zero h
        exact Prod.ext (norm_eq_zero.1 this.1) (norm_eq_zero.1 this.2) }

/-- The defining formula of the norm. -/
theorem norm_def (x : AbsSum N Y Z) : ‖x‖ = N.val ‖x.1‖ ‖x.2‖ := rfl

variable [NormedSpace ℝ Y] [NormedSpace ℝ Z]

instance : Module ℝ (AbsSum N Y Z) := inferInstanceAs (Module ℝ (Y × Z))

noncomputable instance : NormedSpace ℝ (AbsSum N Y Z) where
  norm_smul_le c x := by
    change N.val ‖c • x.1‖ ‖c • x.2‖ ≤ ‖c‖ * N.val ‖x.1‖ ‖x.2‖
    rw [norm_smul, norm_smul, AbsoluteNorm.val_smul, abs_norm]

end AbsSum

end L1SumsPackingConstant
