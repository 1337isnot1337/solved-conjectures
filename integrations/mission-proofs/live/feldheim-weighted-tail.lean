import Mathlib
import Definitions.Def_Prove2MeFeldheimWeightedTail

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
files lean/Conjectures/FeldheimWeightedTail*.lean (20 modules), curated by OpenAI Codex and
Cinna Davis (the formalized argument is the repository proof recorded by Cinna Davis,
results/feldheim-weighted-tail/PROOF.md). The final step follows the repository's replay term
in integrations/prove2me/check_showcase_proofs.py. Used under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Changes for Prove2Me: the 20 modules merged into one file in dependency order (imports removed,
each module wrapped in its own `section`); for the platform's Lean v4.33.1 / Mathlib 0df444a,
two `isProbabilityMeasure_map` instances added before `tailRatio_limsup_eq_top` in the last module
(the repository's own replay patch); and the final theorem `solution`, which applies
`tailRatio_arbitrarily_large` to the platform's `tail` and `weightedTail`.
-/

-- ===== from lean/Conjectures/FeldheimWeightedTailBasic.lean =====
section
/-!
# Feldheim–Feldheim’s weighted tail conjecture

Elementary analytic interfaces for the existing recorded proof in
`results/feldheim-weighted-tail/PROOF.md`, commit
`2f800fa5191a1d747f126fa20f7e9c2b3730b085`.

Naomi Dvora Feldheim and Ohad Noy Feldheim posed Conjecture 1 in
*Mean and Minimum of Independent Random Variables*, §1.1,
arXiv:1609.03004v3, Israel J. Math. 244 (2021), 857–882.
Cinna Davis recorded the argument used here. The source credits the
authors' earlier equal-weight and identical-law results and does not
infer worldwide priority from its bounded literature search.

These definitions and algebraic lemmas are ingredients. They do not by
themselves assert the probability theorem.
-/

open Set

namespace Conjectures.FeldheimWeightedTail

noncomputable section

/-- The fixed-weight approximate Wright inequality in the recorded proof. -/
def WrightBoundOn (F : ℝ → ℝ) (S : Set ℝ) (t e : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S,
    F ((1-t)*x+t*y) + F (t*x+(1-t)*y) ≤ F x+F y+e

/-- The rectangle inequality forced by an eventually bounded probability ratio. -/
def RectangleBoundOn (f g : ℝ → ℝ) (S : Set ℝ) (t L : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S,
    f (t*x+(1-t)*y) + g (t*x+(1-t)*y) ≤ f x+g y+L

def wrightConstant (t : ℝ) : ℝ := max 3 (1+(1-t)/t^2)

/-- A uniform additive upper bound above every chord on a half-line. -/
def ChordBoundOn (F : ℝ → ℝ) (T E : ℝ) : Prop :=
  ∀ a, T ≤ a → ∀ b, a < b → ∀ z ∈ Icc a b,
    F z ≤ ((b-z)/(b-a))*F a+((z-a)/(b-a))*F b+E

theorem convexCombination_mem_unit {t x y : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : (1-t)*x+t*y ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hx.1) (mul_nonneg ht hy.1)
  · have h₁ := mul_le_mul_of_nonneg_left hx.2 (by linarith : 0 ≤ 1-t)
    have h₂ := mul_le_mul_of_nonneg_left hy.2 ht
    nlinarith

theorem WrightBoundOn.mono {F : ℝ → ℝ} {S T : Set ℝ} {t e : ℝ}
    (h : WrightBoundOn F S t e) (hTS : T ⊆ S) : WrightBoundOn F T t e := by
  intro x hx y hy
  exact h x (hTS hx) y (hTS hy)

theorem WrightBoundOn.symm_weight {F : ℝ → ℝ} {S : Set ℝ} {t e : ℝ}
    (h : WrightBoundOn F S t e) : WrightBoundOn F S (1-t) e := by
  intro x hx y hy
  have hh := h x hx y hy
  simp only [sub_sub_cancel] at *
  linarith

theorem RectangleBoundOn.wright {f g : ℝ → ℝ} {S : Set ℝ} {t L : ℝ}
    (h : RectangleBoundOn f g S t L) :
    WrightBoundOn (fun x => f x+g x) S t (2*L) := by
  intro x hx y hy
  have h₁ := h x hx y hy
  have h₂ := h y hy x hx
  have he : t*y+(1-t)*x = (1-t)*x+t*y := by ring
  rw [he] at h₂
  dsimp only
  linarith

theorem WrightBoundOn.sub_affine {F : ℝ → ℝ} {S : Set ℝ} {t e : ℝ}
    (h : WrightBoundOn F S t e) (s c : ℝ) :
    WrightBoundOn (fun x => F x-(s*x+c)) S t e := by
  intro x hx y hy
  have hh := h x hx y hy
  dsimp only
  nlinarith

theorem WrightBoundOn.comp_affine {F : ℝ → ℝ} {S T : Set ℝ} {t e a b : ℝ}
    (h : WrightBoundOn F S t e) (hmap : ∀ x ∈ T, a*x+b ∈ S) :
    WrightBoundOn (fun x => F (a*x+b)) T t e := by
  intro x hx y hy
  have hh := h (a*x+b) (hmap x hx) (a*y+b) (hmap y hy)
  have he₁ : (1-t)*(a*x+b)+t*(a*y+b) = a*((1-t)*x+t*y)+b := by ring
  have he₂ : t*(a*x+b)+(1-t)*(a*y+b) = a*(t*x+(1-t)*y)+b := by ring
  simpa only [he₁, he₂] using hh

theorem WrightBoundOn.reflect_unit {F : ℝ → ℝ} {t e : ℝ}
    (h : WrightBoundOn F (Icc (0 : ℝ) 1) t e) :
    WrightBoundOn (fun x => F (1-x)) (Icc (0 : ℝ) 1) t e := by
  have hh := h.comp_affine (a := -1) (b := 1) (T := Icc (0 : ℝ) 1) (by
    intro x hx
    constructor <;> linarith [hx.1, hx.2])
  simpa only [neg_one_mul, neg_add_eq_sub] using hh

theorem wrightConstant_ge_three (t : ℝ) : 3 ≤ wrightConstant t := le_max_left _ _

theorem wrightConstant_ge_interior (t : ℝ) :
    1+(1-t)/t^2 ≤ wrightConstant t := le_max_right _ _

end

end Conjectures.FeldheimWeightedTail
end

-- ===== from lean/Conjectures/FeldheimWeightedTailWrightIntegral.lean =====
section
/-!
# Feldheim–Feldheim’s weighted tail conjecture

The integral estimate in §2 of the recorded proof: a nonnegative continuous
deviation on the unit interval, zero at both endpoints, has a bounded mean
under the fixed-weight approximate Wright inequality. All interval integrals
are the actual Lebesgue integrals.
-/

open Set MeasureTheory

namespace Conjectures.FeldheimWeightedTail

noncomputable section

theorem unit_intervalIntegrable {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (0 : ℝ) 1)) : IntervalIntegrable F volume 0 1 :=
  hF.intervalIntegrable_of_Icc (by norm_num)

theorem unit_comp_intervalIntegrable {F u : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (0 : ℝ) 1))
    (hu : ContinuousOn u (Icc (0 : ℝ) 1))
    (hmap : ∀ x ∈ Icc (0 : ℝ) 1, u x ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun x => F (u x)) volume 0 1 :=
  (hF.comp hu hmap).intervalIntegrable_of_Icc (by norm_num)

theorem unit_subinterval_integrable {F : ℝ → ℝ} {a b : ℝ}
    (hF : ContinuousOn F (Icc (0 : ℝ) 1)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable F volume a b :=
  (hF.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab

/-- The integral of a nonnegative endpoint-zero deviation is controlled by its Wright error. -/
theorem wright_unit_integral_le {F : ℝ → ℝ} {t e : ℝ}
    (ht : 0 < t) (ht2 : t ≤ 1/2)
    (hF : ContinuousOn F (Icc (0 : ℝ) 1))
    (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ F x)
    (h0 : F 0 = 0) (h1 : F 1 = 0)
    (hW : WrightBoundOn F (Icc (0 : ℝ) 1) t e) :
    (∫ x in (0 : ℝ)..1, F x) ≤ ((1-t)/t)*e := by
  have ht1 : t ≤ 1 := by linarith
  have hs : 0 < 1-t := by linarith
  have hI := unit_intervalIntegrable hF
  have htx : IntervalIntegrable (fun x => F (t*x)) volume 0 1 :=
    unit_comp_intervalIntegrable hF (by fun_prop) (by
      intro x hx
      constructor
      · exact mul_nonneg ht.le hx.1
      · nlinarith [hx.1, hx.2])
  have hsx : IntervalIntegrable (fun x => F ((1-t)*x)) volume 0 1 :=
    unit_comp_intervalIntegrable hF (by fun_prop) (by
      intro x hx
      constructor
      · exact mul_nonneg hs.le hx.1
      · nlinarith [hx.1, hx.2])
  have hatx : IntervalIntegrable (fun x => F (1-t+t*x)) volume 0 1 :=
    unit_comp_intervalIntegrable hF (by fun_prop) (by
      intro x hx
      constructor <;> nlinarith [hx.1, hx.2])
  have hatsx : IntervalIntegrable (fun x => F (t+(1-t)*x)) volume 0 1 :=
    unit_comp_intervalIntegrable hF (by fun_prop) (by
      intro x hx
      constructor <;> nlinarith [hx.1, hx.2])
  have hleft := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1)
    (by norm_num) (htx.add hsx) (hI.add intervalIntegrable_const) (by
      intro x hx
      have hh := hW 0 (by norm_num) x hx
      simpa only [mul_zero, zero_add, h0] using hh)
  have hright := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1)
    (by norm_num) (hatx.add hatsx) (hI.add intervalIntegrable_const) (by
      intro x hx
      have hh := hW 1 (by norm_num) x hx
      simpa only [mul_one, h1, zero_add] using hh)
  rw [intervalIntegral.integral_add htx hsx,
    intervalIntegral.integral_add hI intervalIntegrable_const,
    intervalIntegral.integral_comp_mul_left F ht.ne',
    intervalIntegral.integral_comp_mul_left F hs.ne'] at hleft
  rw [intervalIntegral.integral_add hatx hatsx,
    intervalIntegral.integral_add hI intervalIntegrable_const,
    intervalIntegral.integral_comp_add_mul F ht.ne' (1-t),
    intervalIntegral.integral_comp_add_mul F hs.ne' t] at hright
  simp only [mul_zero, mul_one, add_zero, sub_zero, intervalIntegral.integral_const,
    smul_eq_mul, sub_add_cancel] at hleft hright
  have htend : t + (1-t) = 1 := by ring
  rw [htend] at hright
  have hu := unit_subinterval_integrable hF (a := 0) (b := t) (by norm_num) ht.le ht1
  have hsu := unit_subinterval_integrable hF (a := 0) (b := 1-t) (by norm_num) hs.le (by linarith)
  have hv := unit_subinterval_integrable hF (a := 1-t) (b := 1) hs.le (by linarith) le_rfl
  have hsv := unit_subinterval_integrable hF (a := t) (b := 1) ht.le ht1 le_rfl
  have hsplit₁ := intervalIntegral.integral_add_adjacent_intervals hu hsv
  have hsplit₂ := intervalIntegral.integral_add_adjacent_intervals hsu hv
  have hnonneg₁ : 0 ≤ ∫ x in (0 : ℝ)..t, F x :=
    intervalIntegral.integral_nonneg ht.le (fun x hx => hpos x ⟨hx.1, hx.2.trans ht1⟩)
  have hnonneg₂ : 0 ≤ ∫ x in (1-t)..1, F x :=
    intervalIntegral.integral_nonneg (by linarith) (fun x hx => hpos x ⟨hs.le.trans hx.1, hx.2⟩)
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hleft hright)
    (by positivity : 0 ≤ t*(1-t))
  have he₁ : t*(1-t)*(t⁻¹*(∫ x in (0 : ℝ)..t, F x) +
      (1-t)⁻¹*(∫ x in (0 : ℝ)..(1-t), F x) +
      (t⁻¹*(∫ x in (1-t)..1, F x) +
      (1-t)⁻¹*(∫ x in t..1, F x))) =
      (1-t)*((∫ x in (0 : ℝ)..t, F x)+(∫ x in (1-t)..1, F x)) +
      t*((∫ x in (0 : ℝ)..(1-t), F x)+(∫ x in t..1, F x)) := by
    field_simp [ht.ne', hs.ne']
    ring
  rw [he₁] at hsum
  have hB : 0 ≤ (1-2*t)*((∫ x in (0 : ℝ)..t, F x)+(∫ x in (1-t)..1, F x)) :=
    mul_nonneg (by linarith) (add_nonneg hnonneg₁ hnonneg₂)
  have hpoly : (2*t)*(t*(∫ x in (0 : ℝ)..1, F x)) ≤ (2*t)*((1-t)*e) := by
    nlinarith [hsplit₁, hsplit₂]
  have hcancel : t*(∫ x in (0 : ℝ)..1, F x) ≤ (1-t)*e := by
    nlinarith only [hpoly, ht]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ ht).mpr
  simpa only [mul_comm (∫ x in (0 : ℝ)..1, F x) t] using hcancel

end

end Conjectures.FeldheimWeightedTail
end

-- ===== from lean/Conjectures/FeldheimWeightedTailWrightUnit.lean =====
section
/-!
# Feldheim–Feldheim’s weighted tail conjecture

The complete unit-interval stability estimate from the recorded proof's
§2. Interior points are controlled by averaging the Wright inequality;
boundary points are controlled by its three finite applications.
-/

open Set MeasureTheory

namespace Conjectures.FeldheimWeightedTail

noncomputable section

theorem wright_unit_boundary_le {F : ℝ → ℝ} {t e M z : ℝ}
    (ht : 0 < t) (ht2 : t ≤ 1/2)
    (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ F x)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, F x ≤ M)
    (h0 : F 0 = 0) (hW : WrightBoundOn F (Icc (0 : ℝ) 1) t e)
    (hz0 : 0 ≤ z) (hzt : z ≤ t) : 3*F z ≤ 2*M+3*e := by
  have ht1 : t ≤ 1 := by linarith
  have hs : 0 < 1-t := by linarith
  have hz1 : z ≤ 1 := hzt.trans ht1
  have hR : z/t ∈ Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · exact (div_le_one ht).mpr hzt
  have hL : z/(1-t) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · apply (div_le_one hs).mpr
      linarith
  let wR := (1-t)*(z/t)
  let wL := t*(z/(1-t))
  have hwR : wR ∈ Icc (0 : ℝ) 1 := by
    constructor
    · dsimp only [wR]; positivity
    · dsimp only [wR]; nlinarith [hR.1, hR.2]
  have hwL : wL ∈ Icc (0 : ℝ) 1 := by
    constructor
    · dsimp only [wL]; positivity
    · dsimp only [wL]; nlinarith [hL.1, hL.2]
  have heR : t*(z/t) = z := by field_simp
  have heL : (1-t)*(z/(1-t)) = z := by field_simp
  have hA := hW 0 (by norm_num) (z/t) hR
  have hB := hW 0 (by norm_num) (z/(1-t)) hL
  simp only [mul_zero, zero_add, h0, heR, heL] at hA hB
  have heC : (1-t)*wL+t*wR = z := by
    dsimp only [wL, wR]
    field_simp
    ring
  have hC := hW wL hwL wR hwR
  rw [heC] at hC
  have hn := hpos (t*wL+(1-t)*wR) (by
    convert convexCombination_mem_unit (x := wL) (y := wR)
      (t := 1-t) hs.le (by linarith) hwL hwR using 1; ring)
  have hmR := hmax (z/t) hR
  have hmL := hmax (z/(1-t)) hL
  change F z+F wR ≤ F (z/t)+e at hA
  change F wL+F z ≤ F (z/(1-t))+e at hB
  linarith

theorem wright_unit_interior_le {F : ℝ → ℝ} {t e z : ℝ}
    (ht : 0 < t) (ht2 : t ≤ 1/2)
    (hF : ContinuousOn F (Icc (0 : ℝ) 1))
    (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ F x)
    (h0 : F 0 = 0) (h1 : F 1 = 0)
    (hW : WrightBoundOn F (Icc (0 : ℝ) 1) t e)
    (hzt : t ≤ z) (hzs : z ≤ 1-t) :
    F z ≤ (1+(1-t)/t^2)*e := by
  have hs : 0 < 1-t := by linarith
  have ht1 : t ≤ 1 := by linarith
  let u : ℝ → ℝ := fun y => (z-t*y)/(1-t)
  let a := (z-t)/(1-t)
  let b := z/(1-t)
  have hu (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : u y ∈ Icc (0 : ℝ) 1 := by
    constructor
    · apply div_nonneg _ hs.le
      nlinarith [hy.1, hy.2]
    · apply (div_le_one hs).mpr
      nlinarith [hy.1, hy.2]
  have huc : ContinuousOn u (Icc (0 : ℝ) 1) := by dsimp only [u]; fun_prop
  have hI := unit_intervalIntegrable hF
  have hUI := unit_comp_intervalIntegrable hF huc hu
  have hpoint (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : F z ≤ F (u y)+F y+e := by
    have h := hW (u y) (hu y hy) y hy
    have he : (1-t)*u y+t*y = z := by dsimp only [u]; field_simp; ring
    rw [he] at h
    have hn := hpos (t*u y+(1-t)*y) (by
      convert convexCombination_mem_unit (x := u y) (y := y)
        (t := 1-t) hs.le (by linarith) (hu y hy) hy using 1; ring)
    linarith
  have hi := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1)
    (by norm_num) (intervalIntegrable_const (c := F z))
    ((hUI.add hI).add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_add (hUI.add hI) intervalIntegrable_const,
    intervalIntegral.integral_add hUI hI] at hi
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hi
  have huEq : u = fun y => b-(t/(1-t))*y := by
    funext y
    dsimp only [u, b]
    ring
  have htr : t/(1-t) ≠ 0 := div_ne_zero ht.ne' hs.ne'
  have hbta : b-t/(1-t) = a := by dsimp only [a,b]; ring
  have hint : (∫ y in (0 : ℝ)..1, F (u y)) =
      ((1-t)/t)*(∫ x in a..b, F x) := by
    rw [huEq, intervalIntegral.integral_comp_sub_mul F htr b]
    simp only [mul_one, mul_zero, sub_zero, hbta, inv_div, smul_eq_mul]
  rw [hint] at hi
  have ha0 : 0 ≤ a := by dsimp only [a]; positivity
  have hab : a ≤ b := by
    dsimp only [a,b]
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  have hb1 : b ≤ 1 := (div_le_one hs).mpr hzs
  have hsub : (∫ x in a..b, F x) ≤ ∫ x in (0 : ℝ)..1, F x := by
    apply intervalIntegral.integral_mono_interval ha0 hab hb1 _ hI
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hpos x ⟨hx.1.le, hx.2⟩
  have hbound := wright_unit_integral_le ht ht2 hF hpos h0 h1 hW
  have hscale : 0 ≤ (1-t)/t := div_nonneg hs.le ht.le
  calc
    F z ≤ ((1-t)/t)*(∫ x in a..b, F x)+(∫ x in (0 : ℝ)..1, F x)+e := hi
    _ ≤ ((1-t)/t)*(∫ x in (0 : ℝ)..1, F x)+(∫ x in (0 : ℝ)..1, F x)+e := by
      gcongr
    _ = (1/t)*(∫ x in (0 : ℝ)..1, F x)+e := by field_simp; ring
    _ ≤ (1/t)*(((1-t)/t)*e)+e := by gcongr
    _ = (1+(1-t)/t^2)*e := by field_simp; ring

/-- Quantitative fixed-weight Wright stability for a single nonnegative deviation component. -/
theorem wright_unit_le {F : ℝ → ℝ} {t e : ℝ}
    (ht : 0 < t) (ht2 : t ≤ 1/2) (he : 0 ≤ e)
    (hF : ContinuousOn F (Icc (0 : ℝ) 1))
    (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ F x)
    (h0 : F 0 = 0) (h1 : F 1 = 0)
    (hW : WrightBoundOn F (Icc (0 : ℝ) 1) t e) :
    ∀ z ∈ Icc (0 : ℝ) 1, F z ≤ wrightConstant t*e := by
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩) hF
  have hM : F z ≤ wrightConstant t*e := by
    by_cases hl : z ≤ t
    · have hh := wright_unit_boundary_le ht ht2 hpos hmax h0 hW hz.1 hl
      have hK := mul_le_mul_of_nonneg_right (wrightConstant_ge_three t) he
      linarith
    · by_cases hr : 1-t ≤ z
      · have hpos' : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ F (1-x) := by
          intro x hx
          apply hpos
          constructor <;> linarith [hx.1, hx.2]
        have hmax' : ∀ x ∈ Icc (0 : ℝ) 1, F (1-x) ≤ F z := by
          intro x hx
          apply hmax
          constructor <;> linarith [hx.1, hx.2]
        have hh := wright_unit_boundary_le (F := fun x => F (1-x)) ht ht2 hpos' hmax'
          (by simpa using h1) hW.reflect_unit (z := 1-z) (by linarith [hz.2]) (by linarith)
        have hz' : 1-(1-z) = z := by ring
        rw [hz'] at hh
        have hK := mul_le_mul_of_nonneg_right (wrightConstant_ge_three t) he
        linarith
      · exact (wright_unit_interior_le ht ht2 hF hpos h0 h1 hW (by linarith) (by linarith)).trans
          (mul_le_mul_of_nonneg_right (wrightConstant_ge_interior t) he)
  intro x hx
  exact (hmax hx).trans hM

end

end Conjectures.FeldheimWeightedTail
end

-- ===== from lean/Conjectures/FeldheimWeightedTailWrightChord.lean =====
section
/-!
# Feldheim–Feldheim’s weighted tail conjecture

The positive-deviation component reduction in §2 of the recorded proof.
Every continuous fixed-weight approximate Wright function lies a uniformly
bounded distance above each of its chords, on every compact interval.
-/

open Set

namespace Conjectures.FeldheimWeightedTail

noncomputable section

theorem exists_nonnegative_zero_interval {D : ℝ → ℝ} {a z b : ℝ}
    (hz : z ∈ Icc a b) (hD : ContinuousOn D (Icc a b))
    (ha : D a = 0) (hb : D b = 0) (hp : 0 < D z) :
    ∃ u v : ℝ, a ≤ u ∧ u < z ∧ z < v ∧ v ≤ b ∧
      D u = 0 ∧ D v = 0 ∧ ∀ x ∈ Icc u v, 0 ≤ D x := by
  let L := Icc a z ∩ D ⁻¹' ({0} : Set ℝ)
  let R := Icc z b ∩ D ⁻¹' ({0} : Set ℝ)
  have hDL : ContinuousOn D (Icc a z) := hD.mono (Icc_subset_Icc le_rfl hz.2)
  have hDR : ContinuousOn D (Icc z b) := hD.mono (Icc_subset_Icc hz.1 le_rfl)
  have hLc : IsCompact L := isCompact_Icc.of_isClosed_subset
    (hDL.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hRc : IsCompact R := isCompact_Icc.of_isClosed_subset
    (hDR.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hLn : L.Nonempty := ⟨a, ⟨le_rfl, hz.1⟩, ha⟩
  have hRn : R.Nonempty := ⟨b, ⟨hz.2, le_rfl⟩, hb⟩
  obtain ⟨u, hu, hU⟩ := hLc.exists_isMaxOn hLn (f := id) continuousOn_id
  obtain ⟨v, hv, hV⟩ := hRc.exists_isMinOn hRn (f := id) continuousOn_id
  have hu0 : D u = 0 := hu.2
  have hv0 : D v = 0 := hv.2
  have huz : u < z := by
    have hle := hu.1.2
    by_contra h
    have he : u = z := le_antisymm hle (by linarith)
    rw [he] at hu0
    linarith
  have hzv : z < v := by
    have hle := hv.1.1
    by_contra h
    have he : v = z := le_antisymm (by linarith) hle
    rw [he] at hv0
    linarith
  refine ⟨u, v, hu.1.1, huz, hzv, hv.1.2, hu0, hv0, ?_⟩
  intro x hx
  by_contra hneg
  have hn : D x < 0 := lt_of_not_ge hneg
  rcases le_total x z with hxz | hzx
  · have hux : u < x := by
      by_contra h
      have he : x = u := le_antisymm (by linarith) hx.1
      rw [he, hu0] at hn
      linarith
    have hDc : ContinuousOn D (Icc x z) :=
      hD.mono (Icc_subset_Icc (hu.1.1.trans hx.1) hz.2)
    obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hxz hDc (show 0 ∈ Icc (D x) (D z) from ⟨hn.le, hp.le⟩)
    have hwL : w ∈ L := ⟨⟨(hu.1.1.trans hx.1).trans hw.1, hw.2⟩, hw0⟩
    have hwu := hU hwL
    change w ≤ u at hwu
    linarith [hw.1]
  · have hxv : x < v := by
      by_contra h
      have he : x = v := le_antisymm hx.2 (by linarith)
      rw [he, hv0] at hn
      linarith
    have hDc : ContinuousOn D (Icc z x) :=
      hD.mono (Icc_subset_Icc hz.1 (hx.2.trans hv.1.2))
    obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hzx hDc (show 0 ∈ Icc (D x) (D z) from ⟨hn.le, hp.le⟩)
    have hwR : w ∈ R := ⟨⟨hw.1, hw.2.trans (hx.2.trans hv.1.2)⟩, hw0⟩
    have hvw := hV hwR
    change v ≤ w at hvw
    linarith [hw.2]

/-- The full compact-interval chord estimate, with no nonnegativity assumption on the function. -/
theorem wright_chord_le {F : ℝ → ℝ} {a b t e z : ℝ}
    (hab : a < b) (ht : 0 < t) (ht2 : t ≤ 1/2) (he : 0 ≤ e)
    (hF : ContinuousOn F (Icc a b)) (hW : WrightBoundOn F (Icc a b) t e)
    (hz : z ∈ Icc a b) :
    F z ≤ ((b-z)/(b-a))*F a+((z-a)/(b-a))*F b+wrightConstant t*e := by
  let s := (F b-F a)/(b-a)
  let c := F a-s*a
  let D : ℝ → ℝ := fun x => F x-(s*x+c)
  have hD : ContinuousOn D (Icc a b) := by dsimp only [D]; fun_prop
  have hDa : D a = 0 := by dsimp only [D,c]; ring
  have hDb : D b = 0 := by
    dsimp only [D,c,s]
    field_simp [sub_ne_zero.mpr hab.ne']
    ring
  have hWD : WrightBoundOn D (Icc a b) t e := hW.sub_affine s c
  have hKe : 0 ≤ wrightConstant t*e :=
    mul_nonneg (le_trans (by norm_num) (wrightConstant_ge_three t)) he
  have hDz : D z ≤ wrightConstant t*e := by
    by_cases hp : 0 < D z
    · obtain ⟨u, v, hau, huz, hzv, hvb, hu0, hv0, hpos⟩ :=
        exists_nonnegative_zero_interval hz hD hDa hDb hp
      have huv : u < v := huz.trans hzv
      let A : ℝ → ℝ := fun x => u+(v-u)*x
      have hmap (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : A x ∈ Icc u v := by
        dsimp only [A]
        constructor <;> nlinarith [hx.1, hx.2]
      have hmap' (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : A x ∈ Icc a b :=
        ⟨hau.trans (hmap x hx).1, (hmap x hx).2.trans hvb⟩
      have hcont : ContinuousOn (fun x => D (A x)) (Icc (0 : ℝ) 1) :=
        hD.comp (by dsimp only [A]; fun_prop) hmap'
      have hW' : WrightBoundOn (fun x => D (A x)) (Icc (0 : ℝ) 1) t e := by
        have hh := hWD.comp_affine (a := v-u) (b := u) (T := Icc (0 : ℝ) 1) (by
          intro x hx
          simpa only [add_comm] using hmap' x hx)
        simpa only [A, add_comm] using hh
      have hzero : D (A 0) = 0 := by simpa only [A, mul_zero, add_zero] using hu0
      have hone : D (A 1) = 0 := by
        have hA1 : A 1 = v := by dsimp only [A]; ring
        rwa [hA1]
      have hunit := wright_unit_le ht ht2 he hcont (fun x hx => hpos (A x) (hmap x hx)) hzero hone hW'
      have hx : (z-u)/(v-u) ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg (sub_nonneg.mpr huz.le) (sub_nonneg.mpr huv.le)
        · apply (div_le_one (sub_pos.mpr huv)).mpr
          linarith
      have hh := hunit ((z-u)/(v-u)) hx
      have hAz : A ((z-u)/(v-u)) = z := by
        dsimp only [A]
        field_simp [sub_ne_zero.mpr huv.ne']
        ring
      rwa [hAz] at hh
    · exact (le_of_not_gt hp).trans hKe
  have hchord : s*z+c = ((b-z)/(b-a))*F a+((z-a)/(b-a))*F b := by
    dsimp only [s,c]
    field_simp [sub_ne_zero.mpr hab.ne']
    ring
  dsimp only [D] at hDz
  rw [hchord] at hDz
  linarith

theorem wright_chordBoundOn {F : ℝ → ℝ} {T t e : ℝ}
    (ht : 0 < t) (ht2 : t ≤ 1/2) (he : 0 ≤ e)
    (hF : ContinuousOn F (Ici T)) (hW : WrightBoundOn F (Ici T) t e) :
    ChordBoundOn F T (wrightConstant t*e) := by
  intro a ha b hab z hz
  have hsub : Icc a b ⊆ Ici T := fun x hx => ha.trans hx.1
  exact wright_chord_le hab ht ht2 he (hF.mono hsub) (hW.mono hsub) hz

end

end Conjectures.FeldheimWeightedTail
end

-- ===== from lean/Conjectures/FeldheimWeightedTailConvex.lean =====
section
/-!
# Feldheim–Feldheim’s weighted tail conjecture

A direct supporting-slope construction of the bounded convex approximation
used in §2 of the existing proof. A uniform chord error produces an actual
affine minorant through the value minus that error. Taking the supremum of
all affine minorants then gives the required convex function. This proves
the needed envelope bound without assuming a linear-programming reduction.
-/

open Set

namespace Conjectures.FeldheimWeightedTail

noncomputable section

theorem chord_slope_le {F : ℝ → ℝ} {T E x z y : ℝ}
    (hF : ChordBoundOn F T E) (hx : T ≤ x) (hxz : x < z) (hzy : z < y) :
    (F z-E-F x)/(z-x) ≤ (F y-(F z-E))/(y-z) := by
  have hxy : x < y := hxz.trans hzy
  have hh := hF x hx y hxy z ⟨hxz.le, hzy.le⟩
  have halg : ((y-z)/(y-x))*F x+((z-x)/(y-x))*F y =
      ((y-z)*F x+(z-x)*F y)/(y-x) := by ring
  rw [halg] at hh
  have hh' : F z-E ≤ ((y-z)*F x+(z-x)*F y)/(y-x) := by linarith
  have hm := (le_div_iff₀ (sub_pos.mpr hxy)).mp hh'
  apply (div_le_div_iff₀ (sub_pos.mpr hxz) (sub_pos.mpr hzy)).mpr
  nlinarith

/-- Every interior value minus the uniform chord error admits a global affine minorant. -/
theorem exists_affine_minorant_of_chord {F : ℝ → ℝ} {T E z : ℝ}
    (hF : ChordBoundOn F T E) (hE : 0 ≤ E) (hz : T < z) :
    ∃ s c : ℝ, (∀ x, T ≤ x → s*x+c ≤ F x) ∧ s*z+c = F z-E := by
  let L : Set ℝ := {p | ∃ x : ℝ, T ≤ x ∧ x < z ∧ p = (F z-E-F x)/(z-x)}
  have hL : L.Nonempty := ⟨(F z-E-F T)/(z-T), T, le_rfl, hz, rfl⟩
  have hB : BddAbove L := by
    refine ⟨(F (z+1)-(F z-E))/((z+1)-z), ?_⟩
    rintro p ⟨x, hx, hxz, rfl⟩
    exact chord_slope_le hF hx hxz (by linarith)
  let s := sSup L
  have hleft (x : ℝ) (hx : T ≤ x) (hxz : x < z) :
      (F z-E-F x)/(z-x) ≤ s := le_csSup hB ⟨x, hx, hxz, rfl⟩
  have hright (y : ℝ) (hzy : z < y) : s ≤ (F y-(F z-E))/(y-z) := by
    apply csSup_le hL
    rintro p ⟨x, hx, hxz, rfl⟩
    exact chord_slope_le hF hx hxz hzy
  refine ⟨s, F z-E-s*z, ?_, by ring⟩
  intro x hx
  rcases lt_trichotomy x z with hxz | rfl | hzx
  · have hh := (div_le_iff₀ (sub_pos.mpr hxz)).mp (hleft x hx hxz)
    nlinarith
  · linarith
  · have hh := (le_div_iff₀ (sub_pos.mpr hzx)).mp (hright x hzx)
    nlinarith

def minorantValues (F : ℝ → ℝ) (T x : ℝ) : Set ℝ :=
  {v | ∃ s c : ℝ, (∀ y, T ≤ y → s*y+c ≤ F y) ∧ v = s*x+c}

/-- The actual supremum of all affine minorants on the indicated half-line. -/
def convexMinorant (F : ℝ → ℝ) (T x : ℝ) : ℝ := sSup (minorantValues F T x)

theorem minorantValues_nonempty {F : ℝ → ℝ} {T x : ℝ}
    (hpos : ∀ y, T ≤ y → 0 ≤ F y) : (minorantValues F T x).Nonempty := by
  refine ⟨0, 0, 0, ?_, by ring⟩
  intro y hy
  simpa only [zero_mul, zero_add] using hpos y hy

theorem minorantValues_bddAbove {F : ℝ → ℝ} {T x : ℝ} (hx : T ≤ x) :
    BddAbove (minorantValues F T x) := by
  refine ⟨F x, ?_⟩
  rintro v ⟨s, c, hsc, rfl⟩
  exact hsc x hx

theorem convexMinorant_le {F : ℝ → ℝ} {T x : ℝ}
    (hpos : ∀ y, T ≤ y → 0 ≤ F y) (hx : T ≤ x) : convexMinorant F T x ≤ F x := by
  apply csSup_le (minorantValues_nonempty hpos)
  rintro v ⟨s, c, hsc, rfl⟩
  exact hsc x hx

theorem convexMinorant_nonneg {F : ℝ → ℝ} {T x : ℝ}
    (hpos : ∀ y, T ≤ y → 0 ≤ F y) (hx : T ≤ x) : 0 ≤ convexMinorant F T x := by
  apply le_csSup (minorantValues_bddAbove hx)
  refine ⟨0, 0, ?_, by ring⟩
  intro y hy
  simpa only [zero_mul, zero_add] using hpos y hy

/-- The constructed minorant is convex, with no envelope property left as a premise. -/
theorem convexMinorant_convex {F : ℝ → ℝ} {T : ℝ}
    (hpos : ∀ y, T ≤ y → 0 ≤ F y) :
    ConvexOn ℝ (Ici T) (convexMinorant F T) := by
  refine ⟨convex_Ici T, ?_⟩
  intro x hx y hy a b ha hb hab
  change convexMinorant F T (a*x+b*y) ≤ a*convexMinorant F T x+b*convexMinorant F T y
  apply csSup_le (minorantValues_nonempty hpos)
  rintro v ⟨s, c, hsc, rfl⟩
  have hx' : s*x+c ≤ convexMinorant F T x :=
    le_csSup (minorantValues_bddAbove hx) ⟨s, c, hsc, rfl⟩
  have hy' : s*y+c ≤ convexMinorant F T y :=
    le_csSup (minorantValues_bddAbove hy) ⟨s, c, hsc, rfl⟩
  calc
    s*(a*x+b*y)+c = a*(s*x+c)+b*(s*y+c) := by
      nlinarith [congrArg (fun u : ℝ => u*c) hab]
    _ ≤ a*convexMinorant F T x+b*convexMinorant F T y :=
      add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)

theorem le_convexMinorant_add {F : ℝ → ℝ} {T E x : ℝ}
    (hF : ChordBoundOn F T E) (hE : 0 ≤ E) (hx : T < x) :
    F x-E ≤ convexMinorant F T x := by
  obtain ⟨s, c, hsc, hvalue⟩ := exists_affine_minorant_of_chord hF hE hx
  apply le_csSup (minorantValues_bddAbove hx.le)
  exact ⟨s, c, hsc, hvalue.symm⟩

/-- The proved chord bound gives a bounded approximation on every interior point of the half-line. -/
theorem convexMinorant_approx {F : ℝ → ℝ} {T E x : ℝ}
    (hpos : ∀ y, T ≤ y → 0 ≤ F y)
    (hF : ChordBoundOn F T E) (hE : 0 ≤ E) (hx : T < x) :
    |F x-convexMinorant F T x| ≤ E := by
  have hlo := le_convexMinorant_add hF hE hx
  have hhi := convexMinorant_le hpos hx.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end

end Conjectures.FeldheimWeightedTail
end

-- ===== from lean/Conjectures/FeldheimWeightedTailAverage.lean =====
section
/-!
# Feldheim–Feldheim’s weighted tail conjecture

Right-continuous monotone functions satisfy the same quantitative chord
bound as their continuous moving averages. This supplies the arbitrary-law
continuity bridge in the recorded proof. Averaging preserves the actual
fixed-weight Wright inequality, and monotonicity and right continuity give
the pointwise limit. No atom-free premise is used.
-/

open Set MeasureTheory Filter
open scoped Topology

namespace Conjectures.FeldheimWeightedTail

noncomputable section

def forwardAverage (F : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, F (x+ε*u)

theorem monotone_halfline_intervalIntegrable {F : ℝ → ℝ} {T a b : ℝ}
    (hF : MonotoneOn F (Ici T)) (ha : T ≤ a) (hab : a ≤ b) :
    IntervalIntegrable F volume a b := by
  apply MonotoneOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hF.mono (fun x hx => ha.trans hx.1)

theorem forwardAverage_integrable {F : ℝ → ℝ} {T ε x : ℝ}
    (hF : MonotoneOn F (Ici T)) (hε : 0 ≤ ε) (hx : T ≤ x) :
    IntervalIntegrable (fun u => F (x+ε*u)) volume 0 1 := by
  apply MonotoneOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  intro u hu v hv huv
  apply hF
  · change T ≤ x+ε*u
    have hh : 0 ≤ ε*u := mul_nonneg hε hu.1
    linarith
  · change T ≤ x+ε*v
    have hh : 0 ≤ ε*v := mul_nonneg hε hv.1
    linarith
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left huv hε)

theorem forwardAverage_eq_interval {F : ℝ → ℝ} {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    forwardAverage F ε x = ε⁻¹*(∫ y in x..(x+ε), F y) := by
  unfold forwardAverage
  rw [intervalIntegral.integral_comp_add_mul F hε x]
  simp only [mul_zero, mul_one, add_zero, smul_eq_mul]

/-- Moving averages of an actual monotone function are continuous on every compact subinterval. -/
theorem forwardAverage_continuousOn {F : ℝ → ℝ} {T ε a b : ℝ}
    (hF : MonotoneOn F (Ici T)) (hε : 0 < ε) (ha : T ≤ a) (hab : a ≤ b) :
    ContinuousOn (forwardAverage F ε) (Icc a b) := by
  have habε : a ≤ b+ε := by linarith
  have hI := monotone_halfline_intervalIntegrable hF ha habε
  let K : ℝ → ℝ := fun x => ∫ u in a..x, F u
  have hK : ContinuousOn K (Icc a (b+ε)) := by
    simpa only [uIcc_of_le habε] using
      (intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc)
  have hKshift : ContinuousOn (fun x => K (x+ε)) (Icc a b) :=
    hK.comp (by fun_prop) (by intro x hx; constructor <;> linarith [hx.1,hx.2])
  have hKid : ContinuousOn K (Icc a b) :=
    hK.mono (Icc_subset_Icc le_rfl (by linarith))
  have hC : ContinuousOn (fun x => ε⁻¹*(K (x+ε)-K x)) (Icc a b) :=
    continuousOn_const.mul (hKshift.sub hKid)
  apply hC.congr
  intro x hx
  have hax := monotone_halfline_intervalIntegrable hF ha hx.1
  have hxx := monotone_halfline_intervalIntegrable hF (ha.trans hx.1)
    (show x ≤ x+ε by linarith)
  have he := intervalIntegral.integral_add_adjacent_intervals hax hxx
  rw [forwardAverage_eq_interval hε.ne' x]
  dsimp only [K]
  congr 1
  linarith

theorem forwardAverage_bounds {F : ℝ → ℝ} {T ε x : ℝ}
    (hF : MonotoneOn F (Ici T)) (hε : 0 ≤ ε) (hx : T ≤ x) :
    F x ≤ forwardAverage F ε x ∧ forwardAverage F ε x ≤ F (x+ε) := by
  have hI := forwardAverage_integrable hF hε hx
  constructor
  · have hh := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1)
      (by norm_num) (intervalIntegrable_const (c := F x)) hI (by
        intro u hu
        apply hF hx
        · change T ≤ x+ε*u
          nlinarith [hu.1]
        · nlinarith [hu.1])
    simpa only [forwardAverage, intervalIntegral.integral_const, sub_zero, one_smul] using hh
  · have hh := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1)
      (by norm_num) hI (intervalIntegrable_const (c := F (x+ε))) (by
        intro u hu
        apply hF
        · change T ≤ x+ε*u
          nlinarith [hu.1]
        · change T ≤ x+ε
          linarith
        · nlinarith [hu.1,hu.2])
    simpa only [forwardAverage, intervalIntegral.integral_const, sub_zero, one_smul] using hh

theorem forwardAverage_wright {F : ℝ → ℝ} {T t e ε : ℝ}
    (hF : MonotoneOn F (Ici T)) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hε : 0 ≤ ε)
    (hW : WrightBoundOn F (Ici T) t e) :
    WrightBoundOn (forwardAverage F ε) (Ici T) t e := by
  intro x hx y hy
  have hp : T ≤ (1-t)*x+t*y := by
    have h₁ := mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ 1-t)
    have h₂ := mul_le_mul_of_nonneg_left hy ht
    nlinarith
  have hq : T ≤ t*x+(1-t)*y := by
    have h₁ := mul_le_mul_of_nonneg_left hx ht
    have h₂ := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ 1-t)
    nlinarith
  have hIp := forwardAverage_integrable hF hε hp
  have hIq := forwardAverage_integrable hF hε hq
  have hIx := forwardAverage_integrable hF hε hx
  have hIy := forwardAverage_integrable hF hε hy
  have hi := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1)
    (by norm_num) (hIp.add hIq) ((hIx.add hIy).add intervalIntegrable_const) (by
      intro u hu
      have hxu : x+ε*u ∈ Ici T :=
        (show T ≤ x from hx).trans (le_add_of_nonneg_right (mul_nonneg hε hu.1))
      have hyu : y+ε*u ∈ Ici T :=
        (show T ≤ y from hy).trans (le_add_of_nonneg_right (mul_nonneg hε hu.1))
      have hh := hW (x+ε*u) hxu (y+ε*u) hyu
      have he₁ : (1-t)*(x+ε*u)+t*(y+ε*u) = (1-t)*x+t*y+ε*u := by ring
      have he₂ : t*(x+ε*u)+(1-t)*(y+ε*u) = t*x+(1-t)*y+ε*u := by ring
      simpa only [he₁,he₂] using hh)
  rw [intervalIntegral.integral_add hIp hIq,
    intervalIntegral.integral_add (hIx.add hIy) intervalIntegrable_const,
    intervalIntegral.integral_add hIx hIy] at hi
  simpa only [forwardAverage, intervalIntegral.integral_const, sub_zero, one_smul] using hi

theorem forwardAverage_tendsto {F : ℝ → ℝ} {T x : ℝ}
    (hF : MonotoneOn F (Ici T)) (hx : T ≤ x)
    (hRight : ContinuousWithinAt F (Ici x) x) :
    Tendsto (fun n : ℕ => forwardAverage F (1/((n : ℝ)+1)) x) atTop (𝓝 (F x)) := by
  have hseq : Tendsto (fun n : ℕ => x+1/((n : ℝ)+1)) atTop (𝓝 x) := by
    simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add x
  have hseq' : Tendsto (fun n : ℕ => x+1/((n : ℝ)+1)) atTop (𝓝[Ici x] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hseq, Filter.Eventually.of_forall ?_⟩
    intro n
    change x ≤ x+1/((n : ℝ)+1)
    exact le_add_of_nonneg_right (by positivity)
  have hupper := hRight.tendsto.comp hseq'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
  · intro n
    exact (forwardAverage_bounds hF (by positivity : 0 ≤ 1/((n : ℝ)+1)) hx).1
  · intro n
    exact (forwardAverage_bounds hF (by positivity : 0 ≤ 1/((n : ℝ)+1)) hx).2

/-- The full chord bound for right-continuous monotone functions, including jump discontinuities. -/
theorem monotone_wright_chordBoundOn {F : ℝ → ℝ} {T t e : ℝ}
    (hF : MonotoneOn F (Ici T))
    (hRight : ∀ x, T ≤ x → ContinuousWithinAt F (Ici x) x)
    (ht : 0 < t) (ht2 : t ≤ 1/2) (he : 0 ≤ e)
    (hW : WrightBoundOn F (Ici T) t e) :
    ChordBoundOn F T (wrightConstant t*e) := by
  intro a ha b hab z hz
  have hb : T ≤ b := ha.trans hab.le
  have hzz : T ≤ z := ha.trans hz.1
  have hlimA := forwardAverage_tendsto hF ha (hRight a ha)
  have hlimB := forwardAverage_tendsto hF hb (hRight b hb)
  have hlimZ := forwardAverage_tendsto hF hzz (hRight z hzz)
  apply le_of_tendsto_of_tendsto' hlimZ
    (((hlimA.const_mul ((b-z)/(b-a))).add (hlimB.const_mul ((z-a)/(b-a)))).add_const (wrightConstant t*e))
  intro n
  have hε : 0 < 1/((n : ℝ)+1) := by positivity
  have hcont := forwardAverage_continuousOn hF hε ha hab.le
  have hW' := forwardAverage_wright hF ht.le (show t ≤ 1 by linarith) hε.le hW
  exact wright_chord_le hab ht ht2 he hcont
    (hW'.mono (fun x hx => ha.trans hx.1)) hz

end

end Conjectures.FeldheimWeightedTail
end

-- ===== from lean/Conjectures/FeldheimWeightedTailWindowsSequence.lean =====
section
/-!
# Feldheim–Feldheim's weighted tail conjecture

The inverse-unit-increment selection in Section 3 of the recorded proof,
`results/feldheim-weighted-tail/PROOF.md`, commit
`2f800fa5191a1d747f126fa20f7e9c2b3730b085`, recorded by Cinna Davis.
The source credits the inverse-increment idea to N. D. Feldheim and
O. N. Feldheim, Lemma 2.7. This module is a component of the arbitrary-law
and arbitrary-positive-weight proof, not a separate completed conjecture.
-/

namespace Conjectures.FeldheimWeightedTail

open Filter Finset

theorem window_increment_not_summable {q : ℕ → ℝ} (hq : StrictMono q)
    (htop : Tendsto q atTop atTop) :
    ¬ Summable (fun n => q (n + 1) - q n) := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => sub_nonneg.mpr (hq.monotone (by omega)))).mpr
  simp_rw [Finset.sum_range_sub]
  simpa only [sub_eq_add_neg] using
    tendsto_atTop_add_const_right atTop (-q 0) htop

/-- A decreasing divergent series cannot decay geometrically on every fixed-step block. -/
theorem window_exists_slow_increment {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 ≤ δ n) (hmono : Antitone δ) (hdiv : ¬ Summable δ)
    {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : r < 1) (N : ℕ) :
    ∃ n, N ≤ n ∧ r * δ n ≤ δ (n + k) := by
  by_contra h
  push Not at h
  let _ : NeZero k := ⟨by omega⟩
  have habs : ∀ n, |δ n| = δ n := fun n => abs_of_nonneg (hδ n)
  have hs : Summable (fun n : ℕ => δ (k * n + N)) := by
    apply summable_of_ratio_norm_eventually_le hr
    filter_upwards [] with n
    simp only [Real.norm_eq_abs, habs]
    have hn := (h (k * n + N) (by omega)).le
    have heq : k * (n + 1) + N = k * n + N + k := by ring
    rw [heq]
    exact hn
  have hind : Summable ({n : ℕ | (n : ZMod k) = (N : ZMod k)}.indicator δ) :=
    (summable_indicator_mod_iff_summable k N δ).mpr hs
  exact hdiv ((summable_indicator_mod_iff hmono (N : ZMod k)).mp hind)

theorem window_sum_increments (q : ℕ → ℝ) (n k : ℕ) :
    (∑ i ∈ range k, (q (n + i + 1) - q (n + i))) = q (n + k) - q n := by
  simpa only [Nat.add_zero, Nat.add_assoc] using
    (Finset.sum_range_sub (fun i => q (n + i)) k)

theorem window_increment_sum_upper {q : ℕ → ℝ}
    (hmono : Antitone (fun n => q (n + 1) - q n)) (n k : ℕ) :
    q (n + k) - q n ≤ (k : ℝ) * (q (n + 1) - q n) := by
  rw [← window_sum_increments]
  calc
    (∑ i ∈ range k, (q (n + i + 1) - q (n + i))) ≤
        ∑ _i ∈ range k, (q (n + 1) - q n) := by
      apply sum_le_sum
      intro i _
      exact hmono (by omega)
    _ = _ := by simp [mul_sub]

theorem window_increment_sum_lower {q : ℕ → ℝ}
    (hmono : Antitone (fun n => q (n + 1) - q n)) (n k : ℕ) :
    (k : ℝ) * (q (n + k) - q (n + k - 1)) ≤ q (n + k) - q n := by
  rw [← window_sum_increments]
  calc
    (k : ℝ) * (q (n + k) - q (n + k - 1)) =
        ∑ _i ∈ range k, (q (n + k) - q (n + k - 1)) := by simp [mul_sub]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have hi' : i < k := mem_range.mp hi
      have hn : n + k - 1 + 1 = n + k := by omega
      simpa only [hn] using hmono (show n + i ≤ n + k - 1 by omega)

/-- The source's asymmetric inverse-level window fits around its middle level. -/
theorem window_exists_balanced_levels {q : ℕ → ℝ}
    (hq : StrictMono q) (htop : Tendsto q atTop atTop)
    (hmono : Antitone (fun n => q (n + 1) - q n))
    {j : ℕ} (hj : 1 ≤ j) (N : ℕ) :
    ∃ n, N ≤ n ∧
      q (n + j) - q n ≤ q (n + 2 * j + 1) - q (n + j) := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hr : (j : ℝ) / (j + 1) < 1 := by
    apply (div_lt_one (by positivity)).mpr
    linarith
  obtain ⟨n, hn, hslow⟩ := window_exists_slow_increment
    (fun i => (sub_pos.mpr (hq (by omega))).le) hmono
    (window_increment_not_summable hq htop) (by omega : 0 < 2 * j) hr N
  refine ⟨n, hn, ?_⟩
  have hupper := window_increment_sum_upper hmono n j
  have hlower := window_increment_sum_lower hmono (n + j) (j + 1)
  have heq₁ : n + j + (j + 1) = n + 2 * j + 1 := by omega
  have heq₂ : n + j + (j + 1) - 1 = n + 2 * j := by omega
  rw [heq₂, heq₁] at hlower
  push_cast at hlower
  have hs : (j : ℝ) * (q (n + 1) - q n) ≤
      (j + 1) * (q (n + 2 * j + 1) - q (n + 2 * j)) := by
    have hs' : (j : ℝ) * (q (n + 1) - q n) / (j + 1) ≤
        q (n + 2 * j + 1) - q (n + 2 * j) := by
      convert hslow using 1
      ring
    nlinarith [(div_le_iff₀ (show (0 : ℝ) < j + 1 by positivity)).mp hs']
  linarith

end Conjectures.FeldheimWeightedTail
end

-- ===== from lean/Conjectures/FeldheimWeightedTailWindowsConvex.lean =====
section
/-!
# Feldheim–Feldheim's weighted tail conjecture

Supporting affine functions and the endpoint-defect estimate for the
inverse-increment windows in Section 3 of the recorded argument.
No differentiability of the convex function is assumed.
-/

namespace Conjectures.FeldheimWeightedTail

open Set

theorem window_exists_support {h : ℝ → ℝ} {T m : ℝ}
    (hc : ConvexOn ℝ (Ici T) h) (hm : T < m) :
    ∃ s : ℝ, ∀ x ∈ Ici T, h m + s * (x - m) ≤ h x := by
  let slopes : Set ℝ := (fun x => (h m - h x) / (m - x)) '' Ico T m
  have hne : slopes.Nonempty :=
    ⟨(h m - h T) / (m - T), T, ⟨le_rfl, hm⟩, rfl⟩
  have hbdd : BddAbove slopes := by
    refine ⟨h (m + 1) - h m, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    have hs := hc.slope_mono_adjacent hx.1
      (show m + 1 ∈ Ici T by simp only [mem_Ici]; linarith) hx.2
      (show m < m + 1 by linarith)
    simpa using hs
  refine ⟨sSup slopes, ?_⟩
  intro x hx
  rcases lt_trichotomy x m with hxm | rfl | hmx
  · have hs : (h m - h x) / (m - x) ≤ sSup slopes :=
      le_csSup hbdd ⟨x, ⟨hx, hxm⟩, rfl⟩
    have hs' := (div_le_iff₀ (sub_pos.mpr hxm)).mp hs
    nlinarith
  · simp
  · have hs : sSup slopes ≤ (h x - h m) / (x - m) := by
      apply csSup_le hne
      rintro y ⟨a, ha, rfl⟩
      exact hc.slope_mono_adjacent ha.1 hx ha.2 hmx
    have hs' := (le_div_iff₀ (sub_pos.mpr hmx)).mp hs
    linarith

theorem window_affine_concave (T s c : ℝ) :
    ConcaveOn ℝ (Ici T) (fun x => s * x + c) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x _ y _ a b _ _ hab
  simp only [smul_eq_mul]
  apply le_of_eq
  linear_combination c * hab

theorem window_endpoint_defects {h : ℝ → ℝ} {T m d j s : ℝ}
    (hc : ConvexOn ℝ (Ici T) h) (hd : 0 < d) (hT : T ≤ m - d)
    (hleft : h (m - d) = h m - j)
    (hright : h (m + d) ≤ h m + j + 1)
    (hs : ∀ x ∈ Ici T, h m + s * (x - m) ≤ h x) :
    j ≤ s * d ∧
      ∀ x ∈ Icc (m - d) (m + d),
        0 ≤ h x - (s * x + (h m - s * m)) ∧
          h x - (s * x + (h m - s * m)) ≤ 1 := by
  have hleft_nonneg := hs (m - d) hT
  have hright_nonneg := hs (m + d) (by simp only [mem_Ici]; linarith)
  have hj : j ≤ s * d := by rw [hleft] at hleft_nonneg; nlinarith
  have hleft_upper : h (m - d) - (s * (m - d) + (h m - s * m)) ≤ 1 := by
    rw [hleft]
    nlinarith
  have hright_upper : h (m + d) - (s * (m + d) + (h m - s * m)) ≤ 1 := by
    nlinarith
  have hdefect := hc.sub (window_affine_concave T s (h m - s * m))
  refine ⟨hj, ?_⟩
  intro x hx
  have hxT : x ∈ Ici T := hT.trans hx.1
  have hnonneg := hs x hxT
  have hupper := hdefect.le_max_of_mem_Icc hT
    (show m + d ∈ Ici T by simp only [mem_Ici]; linarith) hx
  change h x - (s * x + (h m - s * m)) ≤
    max (h (m - d) - (s * (m - d) + (h m - s * m)))
      (h (m + d) - (s * (m + d) + (h m - s * m))) at hupper
  exact ⟨by nlinarith, hupper.trans (max_le hleft_upper hright_upper)⟩

end Conjectures.FeldheimWeightedTail
end

-- ===== from lean/Conjectures/FeldheimWeightedTailWindowsInverse.lean =====
section
/-!
# Feldheim–Feldheim's weighted tail conjecture

Actual inverse unit levels of an arbitrary convex function tending to
infinity. Continuity, eventual strict increase, unboundedness of the
inverse levels, and decreasing positive increments are proved here.
-/

namespace Conjectures.FeldheimWeightedTail

open Set Filter

theorem window_inverse_levels {h : ℝ → ℝ} {T : ℝ}
    (hc : ConvexOn ℝ (Ici T) h) (htop : Tendsto h atTop atTop) (M : ℝ) :
    ∃ (a : ℝ) (q : ℕ → ℝ), max T M < a ∧
      StrictMonoOn h (Ici a) ∧
      (∀ n, a ≤ q n) ∧ (∀ n, h (q n) = h a + n) ∧
      StrictMono q ∧ Tendsto q atTop atTop ∧
      Antitone (fun n => q (n + 1) - q n) := by
  obtain ⟨a, ha, hha⟩ :=
    ((eventually_gt_atTop (max T M)).and
      (htop.eventually (eventually_gt_atTop (h T)))).exists
  have hTa : T < a := (le_max_left T M).trans_lt ha
  have hstrict : StrictMonoOn h (Ici a) :=
    (hc.strictMonoOn (show T ∈ Ici T from self_mem_Ici) hTa hha).mono
      (fun _ hx => ⟨hTa.le.trans hx, hx⟩)
  have hcont : ContinuousOn h (Ici a) := by
    have h := hc.continuousOn_interior
    rw [interior_Ici] at h
    exact h.mono (fun _ hx => hTa.trans_le hx)
  have hex : ∀ n : ℕ, ∃ x : ℝ, a ≤ x ∧ h x = h a + n := by
    intro n
    exact intermediate_value_Ici hcont htop
      (show h a ≤ h a + (n : ℝ) from le_add_of_nonneg_right (Nat.cast_nonneg n))
  choose q hqa hqv using hex
  have hq : StrictMono q := by
    intro i j hij
    by_contra hnot
    have hh := hstrict.monotoneOn (hqa j) (hqa i) (le_of_not_gt hnot)
    rw [hqv i, hqv j] at hh
    have hcij : (i : ℝ) < j := by exact_mod_cast hij
    linarith
  have hqtop : Tendsto q atTop atTop := by
    apply tendsto_atTop.2
    intro B
    obtain ⟨N, hN⟩ := exists_nat_gt (h (max a B) - h a)
    refine eventually_atTop.2 ⟨N, ?_⟩
    intro n hn
    by_contra hnot
    have hqn : q n ≤ max a B := (le_of_lt (lt_of_not_ge hnot)).trans (le_max_right a B)
    have hh := hstrict.monotoneOn (hqa n) (le_max_left a B) hqn
    rw [hqv n] at hh
    have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hinc : Antitone (fun n => q (n + 1) - q n) := by
    apply antitone_nat_of_succ_le
    intro n
    have hn₀ : q n < q (n + 1) := hq (by omega)
    have hn₁ : q (n + 1) < q (n + 1 + 1) := hq (by omega)
    have hs := hc.slope_mono_adjacent
      (hTa.le.trans (hqa n)) (hTa.le.trans (hqa (n + 1 + 1))) hn₀ hn₁
    have he₀ : h (q (n + 1)) - h (q n) = 1 := by
      rw [hqv (n + 1), hqv n]
      push_cast
      ring
    have he₁ : h (q (n + 1 + 1)) - h (q (n + 1)) = 1 := by
      rw [hqv (n + 1 + 1), hqv (n + 1)]
      push_cast
      ring
    rw [he₀, he₁] at hs
    exact (one_div_le_one_div (sub_pos.mpr hn₀) (sub_pos.mpr hn₁)).mp hs
  exact ⟨a, q, ha, hstrict, hqa, hqv, hq, hqtop, hinc⟩

end Conjectures.FeldheimWeightedTail
end

-- ===== from lean/Conjectures/FeldheimWeightedTailWindows.lean =====
section
/-!
# Feldheim–Feldheim's weighted tail conjecture

The complete convex hazard-window lemma of Section 3. Its hypotheses are
the actual convexity and divergence of the function; neither an inverse
sequence nor an affine-window condition is assumed.
-/

namespace Conjectures.FeldheimWeightedTail

open Set Filter

/-- Arbitrarily far near-affine windows with arbitrarily large affine rise. -/
theorem convex_hazard_windows {h : ℝ → ℝ} {T : ℝ}
    (hc : ConvexOn ℝ (Ici T) h) (htop : Tendsto h atTop atTop)
    (j : ℕ) (hj : 1 ≤ j) (M : ℝ) :
    ∃ m d s c : ℝ, 0 < d ∧ max T M < m - d ∧ (j : ℝ) ≤ s * d ∧
      ∀ x ∈ Icc (m - d) (m + d),
        0 ≤ h x - (s * x + c) ∧ h x - (s * x + c) ≤ 1 := by
  obtain ⟨a, q, ha, hmono, hqa, hqv, hq, hqtop, hinc⟩ :=
    window_inverse_levels hc htop M
  obtain ⟨n, _, hbalanced⟩ := window_exists_balanced_levels hq hqtop hinc hj 0
  let m := q (n + j)
  let d := m - q n
  have hm : a ≤ m := hqa (n + j)
  have hd : 0 < d := sub_pos.mpr (hq (by omega))
  have heq : m - d = q n := by dsimp [d]; ring
  have hfar : max T M < m - d := by rw [heq]; exact ha.trans_le (hqa n)
  have hleft : h (m - d) = h m - j := by
    rw [heq]
    dsimp [m]
    rw [hqv n, hqv (n + j)]
    push_cast
    ring
  have hrightpos : a ≤ m + d := by linarith
  have hrightle : m + d ≤ q (n + 2 * j + 1) := by
    dsimp [d, m]
    linarith
  have hright : h (m + d) ≤ h m + j + 1 := by
    have hh := hmono.monotoneOn hrightpos (hqa (n + 2 * j + 1)) hrightle
    rw [hqv (n + 2 * j + 1)] at hh
    dsimp [m]
    rw [hqv (n + j)]
    push_cast at hh ⊢
    linarith
  have hTm : T < m := (le_max_left T M).trans_lt (ha.trans_le hm)
  obtain ⟨s, hs⟩ := window_exists_support hc hTm
  obtain ⟨hrise, herror⟩ := window_endpoint_defects hc hd
    ((le_max_left T M).trans hfar.le) hleft hright hs
  exact ⟨m, d, s, h m - s * m, hd, hfar, hrise, herror⟩

end Conjectures.FeldheimWeightedTail
end

-- ===== from lean/Conjectures/FeldheimWeightedTailOscillation.lean =====
section
/-!
# Feldheim–Feldheim’s weighted tail conjecture

The deterministic window argument of §4. The rectangle inequality controls
each separate centered log tail on a common affine window; the weighted
slice then has a bounded combined defect and an arbitrarily large increment.
-/

open Set

namespace Conjectures.FeldheimWeightedTail

noncomputable section

theorem rectangle_window_oscillation {f g : ℝ → ℝ} {t L m d s c E : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hR : RectangleBoundOn f g (Icc (m-d) (m+d)) t L)
    (hH : ∀ x ∈ Icc (m-d) (m+d), |f x+g x-(s*x+c)| ≤ E) :
    ∀ x ∈ Icc (m-d) (m+d), ∀ y ∈ Icc (m-d) (m+d),
      |(f x-t*s*x)-(f y-t*s*y)| ≤ 2*E+L ∧
      |(g x-(1-t)*s*x)-(g y-(1-t)*s*y)| ≤ 2*E+L := by
  have hcross (x : ℝ) (hx : x ∈ Icc (m-d) (m+d))
      (y : ℝ) (hy : y ∈ Icc (m-d) (m+d)) :
      t*s*x+(1-t)*s*y+c-E-L ≤ f x+g y := by
    have hm : t*x+(1-t)*y ∈ Icc (m-d) (m+d) := by
      constructor
      · have ha := mul_le_mul_of_nonneg_left hx.1 ht
        have hb := mul_le_mul_of_nonneg_left hy.1 (sub_nonneg.mpr ht1)
        linarith only [ha,hb]
      · have ha := mul_le_mul_of_nonneg_left hx.2 ht
        have hb := mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.mpr ht1)
        linarith only [ha,hb]
    have hlow := (abs_le.mp (hH _ hm)).1
    have hrect := hR x hx y hy
    linarith only [hlow,hrect]
  intro x hx y hy
  have hxy := hcross x hx y hy
  have hyx := hcross y hy x hx
  have hxx := (abs_le.mp (hH x hx)).2
  have hyy := (abs_le.mp (hH y hy)).2
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [hxy,hyx,hxx,hyy]

def sliceWidth (t d : ℝ) : ℝ := d*min 1 ((1-t)/t)

theorem sliceWidth_pos {t d : ℝ} (ht : 0 < t) (ht1 : t < 1) (hd : 0 < d) :
    0 < sliceWidth t d :=
  mul_pos hd (lt_min zero_lt_one (div_pos (sub_pos.mpr ht1) ht))

theorem sliceWidth_le {t d : ℝ} (hd : 0 ≤ d) : sliceWidth t d ≤ d := by
  dsimp only [sliceWidth]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 ((1-t)/t)) hd

theorem mul_sliceWidth {t d : ℝ} (ht : 0 < t) :
    t*sliceWidth t d = min t (1-t)*d := by
  dsimp only [sliceWidth]
  have hfrac : t*((1-t)/t) = 1-t := by field_simp
  rw [mul_left_comm, mul_min_of_nonneg 1 ((1-t)/t) ht.le, mul_one, hfrac]
  ring

theorem slice_points_mem {t m d x : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hd : 0 < d) (hx : x ∈ Icc (m-sliceWidth t d) m) :
    x ∈ Icc (m-d) (m+d) ∧ (m-t*x)/(1-t) ∈ Icc (m-d) (m+d) := by
  have hd0 := sliceWidth_pos ht ht1 hd
  have hdd := sliceWidth_le (t := t) hd.le
  have htdd : t*sliceWidth t d ≤ (1-t)*d := by
    rw [mul_sliceWidth ht]
    exact mul_le_mul_of_nonneg_right (min_le_right t (1-t)) hd.le
  constructor
  · constructor <;> linarith [hx.1,hx.2]
  · constructor
    · apply (le_div_iff₀ (sub_pos.mpr ht1)).mpr
      have h := mul_le_mul_of_nonneg_left hx.2 ht.le
      nlinarith only [h,hd,ht1]
    · apply (div_le_iff₀ (sub_pos.mpr ht1)).mpr
      have h := mul_le_mul_of_nonneg_left hx.1 ht.le
      nlinarith only [h,htdd]

/-- Both estimates in equation (8), with every weight and window length retained. -/
theorem weighted_window_estimates {f g : ℝ → ℝ} {t L m d s c E j : ℝ}
    (ht : 0 < t) (ht1 : t < 1) (hd : 0 < d) (hrise : j ≤ s*d)
    (hR : RectangleBoundOn f g (Icc (m-d) (m+d)) t L)
    (hH : ∀ x ∈ Icc (m-d) (m+d), |f x+g x-(s*x+c)| ≤ E) :
    (∀ x ∈ Icc (m-sliceWidth t d) m,
      f x+g ((m-t*x)/(1-t))-(f m+g m) ≤ 2*(2*E+L)) ∧
    min t (1-t)*j-(2*E+L) ≤ f m-f (m-sliceWidth t d) := by
  have hosc := rectangle_window_oscillation ht.le ht1.le hR hH
  have hm : m ∈ Icc (m-d) (m+d) := by constructor <;> linarith
  have hd0 := sliceWidth_pos ht ht1 hd
  have hleft : m-sliceWidth t d ∈ Icc (m-sliceWidth t d) m :=
    ⟨le_rfl, by linarith⟩
  have hmin : 0 ≤ min t (1-t) := le_min ht.le (sub_nonneg.mpr ht1.le)
  constructor
  · intro x hx
    obtain ⟨hxI, hyI⟩ := slice_points_mem ht ht1 hd hx
    have hf := (abs_le.mp (hosc x hxI m hm).1).2
    have hg := (abs_le.mp (hosc ((m-t*x)/(1-t)) hyI m hm).2).2
    have he : (1-t)*((m-t*x)/(1-t)) = m-t*x := by
      field_simp [sub_ne_zero.mpr ht1.ne']
    linarith only [hf,hg,congrArg (fun u : ℝ => s*u) he]
  · have hlo := (slice_points_mem ht ht1 hd hleft).1
    have hh := (abs_le.mp (hosc m hm (m-sliceWidth t d) hlo).1).1
    have hscale := mul_le_mul_of_nonneg_left hrise hmin
    have he : t*s*sliceWidth t d = min t (1-t)*(s*d) := by
      calc
        t*s*sliceWidth t d = s*(t*sliceWidth t d) := by ring
        _ = _ := by rw [mul_sliceWidth ht]; ring
    linarith only [hh,hscale,he]

end

end Conjectures.FeldheimWeightedTail
end

-- ===== from lean/Conjectures/FeldheimWeightedTailAnalysis.lean =====
section
/-!
# Feldheim–Feldheim’s weighted tail conjecture

The analytic reduction for arbitrary right-continuous monotone log tails.
Actual forward averages yield the fixed-weight Wright chord bound; an actual
supremum of affine minorants yields the convex function; its proved inverse
levels yield near-affine windows. No stability or window hypothesis remains.
-/

open Set Filter
open scoped Topology

namespace Conjectures.FeldheimWeightedTail

noncomputable section

/-- All analytic bridges needed for the actual probability theorem. -/
theorem monotone_rectangle_windows {f g : ℝ → ℝ} {T t L : ℝ}
    (ht : 0 < t) (ht1 : t < 1) (hL : 0 ≤ L)
    (hf : Monotone f) (hg : Monotone g)
    (hfpos : ∀ x, 0 ≤ f x) (hgpos : ∀ x, 0 ≤ g x)
    (hfRight : ∀ x, ContinuousWithinAt f (Ici x) x)
    (hgRight : ∀ x, ContinuousWithinAt g (Ici x) x)
    (hftop : Tendsto f atTop atTop)
    (hR : RectangleBoundOn f g (Ici T) t L) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ j : ℕ, 1 ≤ j → ∀ M : ℝ,
      ∃ m d s c : ℝ, 0 < d ∧ max T M < m-d ∧ (j : ℝ) ≤ s*d ∧
        ∀ x ∈ Icc (m-d) (m+d), |f x+g x-(s*x+c)| ≤ E := by
  let H : ℝ → ℝ := fun x => f x+g x
  let u := min t (1-t)
  have hu : 0 < u := lt_min ht (sub_pos.mpr ht1)
  have hu2 : u ≤ 1/2 := by
    have ha := min_le_left t (1-t)
    have hb := min_le_right t (1-t)
    dsimp only [u]
    linarith
  have hW : WrightBoundOn H (Ici T) u (2*L) := by
    by_cases h : t ≤ 1-t
    · simpa only [u, min_eq_left h] using hR.wright
    · simpa only [u, min_eq_right (le_of_not_ge h)] using hR.wright.symm_weight
  have hpos : ∀ x, 0 ≤ H x := fun x => add_nonneg (hfpos x) (hgpos x)
  have hRight : ∀ x, T ≤ x → ContinuousWithinAt H (Ici x) x :=
    fun x _ => (hfRight x).add (hgRight x)
  have hmono : Monotone H := hf.add hg
  let B := wrightConstant u*(2*L)
  have hB : 0 ≤ B :=
    mul_nonneg (le_trans (by norm_num) (wrightConstant_ge_three u)) (by linarith)
  have hchord : ChordBoundOn H T B :=
    monotone_wright_chordBoundOn (hmono.monotoneOn (Ici T)) hRight hu hu2 (by linarith) hW
  let h : ℝ → ℝ := convexMinorant H T
  have hconv : ConvexOn ℝ (Ici T) h := convexMinorant_convex (fun x _ => hpos x)
  have htop : Tendsto h atTop atTop := by
    apply tendsto_atTop.2
    intro A
    filter_upwards [hftop.eventually (eventually_ge_atTop (A+B)), eventually_gt_atTop T] with x hx hxT
    have hminor := le_convexMinorant_add hchord hB hxT
    have hnonneg := hgpos x
    change H x-B ≤ h x at hminor
    dsimp only [H] at hminor
    linarith
  refine ⟨B+1, by linarith, ?_⟩
  intro j hj M
  obtain ⟨m,d,s,c,hd,hfar,hrise,hwin⟩ := convex_hazard_windows hconv htop j hj M
  refine ⟨m,d,s,c,hd,hfar,hrise,?_⟩
  intro x hx
  have hxT : T < x := (le_max_left T M).trans_lt (hfar.trans_le hx.1)
  have hminor := le_convexMinorant_add hchord hB hxT
  have hmajor := convexMinorant_le (fun y _ => hpos y) hxT.le
  have hw := hwin x hx
  change H x-B ≤ h x at hminor
  change h x ≤ H x at hmajor
  dsimp only [H] at hminor hmajor
  exact abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩

end

end Conjectures.FeldheimWeightedTail
end

-- ===== from lean/Conjectures/FeldheimWeightedTailLaw.lean =====
section
/-!
# Feldheim–Feldheim’s weighted tail conjecture

Actual probability-law tails, their right-continuous monotone logarithms,
and the rectangle inequality forced by an eventually bounded weighted-tail
ratio. The laws are arbitrary probability measures, including measures with
atoms and singular continuous measures.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Conjectures.FeldheimWeightedTail

noncomputable section

def survival (μ : Measure ℝ) (x : ℝ) : ℝ := μ.real (Ioi x)

/-- Every finite upper threshold has positive probability. -/
def UnboundedLaw (μ : Measure ℝ) : Prop := ∀ x : ℝ, 0 < survival μ x

def logTail (μ : Measure ℝ) (x : ℝ) : ℝ := -Real.log (survival μ x)

def weightedTail (μ ν : Measure ℝ) (t m : ℝ) : ℝ :=
  (μ.prod ν).real {p : ℝ × ℝ | m < t*p.1+(1-t)*p.2}

def tailRatio (μ ν : Measure ℝ) (t m : ℝ) : ℝ :=
  weightedTail μ ν t m/(survival μ m*survival ν m)

theorem survival_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ survival μ x := measureReal_nonneg

theorem survival_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    survival μ x ≤ 1 := measureReal_le_one

theorem survival_antitone (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Antitone (survival μ) := by
  intro x y hxy
  exact measureReal_mono (Ioi_subset_Ioi hxy)

theorem survival_eq_one_sub_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    survival μ x = 1-cdf μ x := by
  rw [cdf_eq_real]
  simpa only [survival, compl_Iic] using
    (probReal_compl_eq_one_sub (μ := μ) (s := Iic x) measurableSet_Iic)

theorem survival_right_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    ContinuousWithinAt (survival μ) (Ici x) x := by
  have he : survival μ = fun y => 1-cdf μ y := funext (survival_eq_one_sub_cdf μ)
  rw [he]
  exact continuousWithinAt_const.sub ((cdf μ).right_continuous x)

theorem survival_tendsto_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (survival μ) atTop (𝓝 0) := by
  have he : survival μ = fun y => 1-cdf μ y := funext (survival_eq_one_sub_cdf μ)
  rw [he]
  simpa only [sub_self] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub
      (tendsto_cdf_atTop μ)

theorem logTail_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    0 ≤ logTail μ x := by
  exact neg_nonneg.mpr (Real.log_nonpos (survival_nonneg μ x) (survival_le_one μ x))

theorem logTail_monotone (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : UnboundedLaw μ) :
    Monotone (logTail μ) := by
  intro x y hxy
  exact neg_le_neg (Real.log_le_log (hμ y) (survival_antitone μ hxy))

theorem logTail_right_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : UnboundedLaw μ) (x : ℝ) :
    ContinuousWithinAt (logTail μ) (Ici x) x := by
  exact ((survival_right_continuous μ x).log (hμ x).ne').neg

theorem logTail_tendsto_atTop (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : UnboundedLaw μ) : Tendsto (logTail μ) atTop atTop := by
  have hs : Tendsto (survival μ) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨survival_tendsto_zero μ, Filter.Eventually.of_forall hμ⟩
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hs)

theorem logTail_measurable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : UnboundedLaw μ) : Measurable (logTail μ) := (logTail_monotone μ hμ).measurable

theorem exp_neg_logTail (μ : Measure ℝ) (hμ : UnboundedLaw μ) (x : ℝ) :
    Real.exp (-logTail μ x) = survival μ x := by
  simp only [logTail, neg_neg, Real.exp_log (hμ x)]

theorem exp_logTail (μ : Measure ℝ) (hμ : UnboundedLaw μ) (x : ℝ) :
    Real.exp (logTail μ x) = (survival μ x)⁻¹ := by
  rw [logTail, Real.exp_neg, Real.exp_log (hμ x)]

/-- Independence is literal product measure in the law formulation. -/
theorem rectangle_probability_le (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (x y : ℝ) :
    survival μ x*survival ν y ≤ weightedTail μ ν t (t*x+(1-t)*y) := by
  rw [survival, survival, ← measureReal_prod_prod]
  refine measureReal_mono ?_ (by finiteness)
  intro p hp
  change t*x+(1-t)*y < t*p.1+(1-t)*p.2
  have h₁ := mul_lt_mul_of_pos_left hp.1 ht
  have h₂ := mul_lt_mul_of_pos_left hp.2 (by linarith : 0 < 1-t)
  linarith

/-- An actual eventual probability comparison gives the exact log-tail rectangle inequality. -/
theorem rectangleBound_of_probability_bound (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : UnboundedLaw μ) (hν : UnboundedLaw ν)
    {t T C : ℝ} (ht : 0 < t) (ht1 : t < 1) (hC : 0 < C)
    (hbound : ∀ m, T ≤ m → weightedTail μ ν t m ≤ C*survival μ m*survival ν m) :
    RectangleBoundOn (logTail μ) (logTail ν) (Ici T) t (Real.log C) := by
  intro x hx y hy
  let m := t*x+(1-t)*y
  have hm : T ≤ m := by
    have h₁ := mul_le_mul_of_nonneg_left hx ht.le
    have h₂ := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ 1-t)
    dsimp only [m]
    nlinarith
  have hp := (rectangle_probability_le μ ν ht ht1 x y).trans (hbound m hm)
  have hl := Real.log_le_log (mul_pos (hμ x) (hν y)) hp
  rw [Real.log_mul (hμ x).ne' (hν y).ne',
    Real.log_mul (mul_ne_zero hC.ne' (hμ m).ne') (hν m).ne',
    Real.log_mul hC.ne' (hμ m).ne'] at hl
  dsimp only [logTail]
  dsimp only [m] at hl
  linarith

end

end Conjectures.FeldheimWeightedTail
end

-- ===== from lean/Conjectures/FeldheimWeightedTailProbability.lean =====
section
/-!
# Feldheim–Feldheim’s weighted tail conjecture

The actual product-measure conditioning identity and finite-window lower
bound from §4 of the recorded proof. The integral uses the laws themselves,
so atoms and singular laws are included without a density assumption.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Conjectures.FeldheimWeightedTail

noncomputable section

theorem conditional_survival_integrable (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (t m : ℝ) :
    Integrable (fun x => survival ν ((m-t*x)/(1-t))) μ := by
  have hm : Measurable (fun x : ℝ => survival ν ((m-t*x)/(1-t))) :=
    (survival_antitone ν).measurable.comp (by fun_prop)
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (survival_nonneg ν _)]
  exact survival_le_one ν _

/-- Fubini's theorem for the literal weighted-sum upper-tail event. -/
theorem weightedTail_eq_integral (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {t : ℝ} (ht1 : t < 1) (m : ℝ) :
    weightedTail μ ν t m = ∫ x, survival ν ((m-t*x)/(1-t)) ∂μ := by
  let E : Set (ℝ × ℝ) := {p | m < t*p.1+(1-t)*p.2}
  have hE : MeasurableSet E := by
    apply measurableSet_lt measurable_const
    fun_prop
  have hI : Integrable (E.indicator (1 : ℝ × ℝ → ℝ)) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hE
  change (μ.prod ν).real E = _
  rw [← integral_indicator_one hE, integral_prod _ hI]
  apply integral_congr_ae
  filter_upwards [] with x
  have he : (fun y : ℝ => E.indicator (1 : ℝ × ℝ → ℝ) (x,y)) =
      (Ioi ((m-t*x)/(1-t))).indicator (1 : ℝ → ℝ) := by
    funext y
    have hy : m < t*x+(1-t)*y ↔ (m-t*x)/(1-t) < y := by
      rw [div_lt_iff₀ (show 0 < 1-t by linarith)]
      constructor <;> intro h <;> nlinarith
    simp only [indicator_apply, E, mem_ofPred_eq, mem_Ioi, Pi.one_apply, hy]
  rw [he, integral_indicator_one measurableSet_Ioi]
  rfl

theorem inverse_survival_integrableOn (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : UnboundedLaw μ) (a b : ℝ) :
    IntegrableOn (fun x => (survival μ x)⁻¹) (Ioc a b) μ := by
  have hm : Measurable (fun x => (survival μ x)⁻¹) := (survival_antitone μ).measurable.inv
  apply (integrable_const ((survival μ b)⁻¹)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hμ x))]
  exact inv_anti₀ (hμ b) (survival_antitone μ hx.2)

/-- A pointwise log-tail window estimate yields an actual conditional probability lower bound. -/
theorem tailRatio_lower_integral (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : UnboundedLaw μ) (hν : UnboundedLaw ν)
    {t a m B : ℝ} (ht1 : t < 1)
    (hB : ∀ x ∈ Ioc a m,
      logTail μ x+logTail ν ((m-t*x)/(1-t))-(logTail μ m+logTail ν m) ≤ B) :
    Real.exp (-B)*(∫ x in Ioc a m, (survival μ x)⁻¹ ∂μ) ≤ tailRatio μ ν t m := by
  let K := Real.exp (-B)*survival μ m*survival ν m
  have hI := inverse_survival_integrableOn μ hμ a m
  have hJ := conditional_survival_integrable μ ν t m
  have hpoint (x : ℝ) (hx : x ∈ Ioc a m) :
      K*(survival μ x)⁻¹ ≤ survival ν ((m-t*x)/(1-t)) := by
    dsimp only [K]
    rw [← exp_neg_logTail μ hμ m, ← exp_neg_logTail ν hν m,
      ← exp_logTail μ hμ x, ← exp_neg_logTail ν hν ((m-t*x)/(1-t))]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [hB x hx]
  have hcomp := setIntegral_mono_on (hI.const_mul K) hJ.integrableOn
    measurableSet_Ioc hpoint
  rw [integral_const_mul] at hcomp
  have hfull : (∫ x in Ioc a m, survival ν ((m-t*x)/(1-t)) ∂μ) ≤
      ∫ x, survival ν ((m-t*x)/(1-t)) ∂μ :=
    setIntegral_le_integral hJ (Eventually.of_forall (fun x => survival_nonneg ν _))
  rw [← weightedTail_eq_integral μ ν ht1 m] at hfull
  have hprob := hcomp.trans hfull
  change _ ≤ weightedTail μ ν t m/(survival μ m*survival ν m)
  apply (le_div_iff₀ (mul_pos (hμ m) (hν m))).mpr
  convert hprob using 1
  dsimp only [K]
  ring

end

end Conjectures.FeldheimWeightedTail
end

-- ===== from lean/Conjectures/FeldheimWeightedTailReduction.lean =====
section
/-!
# Feldheim–Feldheim’s weighted tail conjecture

The final contradiction in §4, with all analytic and product-measure
bridges instantiated. This intermediate lemma exposes only the atom-safe
log-tail integral inequality, which the Stieltjes module proves for the
actual law before the final unconditional theorem invokes this reduction.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Conjectures.FeldheimWeightedTail

noncomputable section

theorem exists_large_tailRatio_of_log_integral (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : UnboundedLaw μ) (hν : UnboundedLaw ν)
    (hIntegral : ∀ a b : ℝ, a < b →
      logTail μ b-logTail μ a ≤ ∫ x in Ioc a b, (survival μ x)⁻¹ ∂μ)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (C M : ℝ) :
    ∃ m : ℝ, M ≤ m ∧ C < tailRatio μ ν t m := by
  by_contra hnot
  push Not at hnot
  let D := max C 1
  have hD1 : 1 ≤ D := le_max_right C 1
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hbound (m : ℝ) (hm : M ≤ m) :
      weightedTail μ ν t m ≤ D*survival μ m*survival ν m := by
    have hh : tailRatio μ ν t m ≤ D := (hnot m hm).trans (le_max_left C 1)
    have hh' := (div_le_iff₀ (mul_pos (hμ m) (hν m))).mp hh
    simpa only [mul_assoc] using hh'
  have hR := rectangleBound_of_probability_bound μ ν hμ hν ht ht1 hD hbound
  obtain ⟨E,hE,hwin⟩ := monotone_rectangle_windows ht ht1 hL
    (logTail_monotone μ hμ) (logTail_monotone ν hν)
    (logTail_nonneg μ) (logTail_nonneg ν)
    (logTail_right_continuous μ hμ) (logTail_right_continuous ν hν)
    (logTail_tendsto_atTop μ hμ) hR
  let P := 2*E+Real.log D
  let η := min t (1-t)
  have hη : 0 < η := lt_min ht (sub_pos.mpr ht1)
  have he : 0 < Real.exp (-(2*P)) := Real.exp_pos _
  obtain ⟨j,hj⟩ := exists_nat_gt
    (max 1 ((D+Real.exp (-(2*P))*P)/(Real.exp (-(2*P))*η)))
  have hj1 : 1 ≤ j := by
    have hh : (1 : ℝ) < j := (le_max_left _ _).trans_lt hj
    have hh' : (1 : ℝ) ≤ j := hh.le
    exact_mod_cast hh'
  have hlarge : D < Real.exp (-(2*P))*(η*(j : ℝ)-P) := by
    have hh := (le_max_right 1 ((D+Real.exp (-(2*P))*P)/(Real.exp (-(2*P))*η))).trans_lt hj
    have hh' := (div_lt_iff₀ (mul_pos he hη)).mp hh
    nlinarith only [hh']
  obtain ⟨m,d,s,c,hd,hfar,hrise,hH⟩ := hwin j hj1 M
  have hmM : M ≤ m := by
    have hh := (le_max_left M M).trans_lt hfar
    linarith
  have hRw : RectangleBoundOn (logTail μ) (logTail ν) (Icc (m-d) (m+d)) t (Real.log D) := by
    intro x hx y hy
    exact hR x ((le_max_left M M).trans (hfar.le.trans hx.1))
      y ((le_max_left M M).trans (hfar.le.trans hy.1))
  have hest := weighted_window_estimates ht ht1 hd hrise hRw hH
  have hlower := tailRatio_lower_integral μ ν hμ hν ht1
    (a := m-sliceWidth t d) (m := m) (B := 2*P) (by
      intro x hx
      exact hest.1 x ⟨hx.1.le,hx.2⟩)
  have hint := hIntegral (m-sliceWidth t d) m
    (sub_lt_self m (sliceWidth_pos ht ht1 hd))
  have hinc : η*(j : ℝ)-P ≤ ∫ x in Ioc (m-sliceWidth t d) m, (survival μ x)⁻¹ ∂μ :=
    hest.2.trans hint
  have hcomp := (mul_le_mul_of_nonneg_left hinc he.le).trans hlower
  have hbounded : tailRatio μ ν t m ≤ D := (hnot m hmM).trans (le_max_left C 1)
  exact (not_lt_of_ge (hcomp.trans hbounded)) hlarge

end

end Conjectures.FeldheimWeightedTail
end

-- ===== from lean/Conjectures/FeldheimWeightedTailLimits.lean =====
section
/-!
# Feldheim–Feldheim’s weighted tail conjecture

The literal infinite limsup and the passage between independent random
variables and their probability laws. Unboundedness is expressed by positive
upper tails, with its equivalence to absence of an almost-sure upper bound.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Conjectures.FeldheimWeightedTail

noncomputable section

theorem limsup_ofReal_eq_top_of_unbounded {F : ℝ → ℝ}
    (hF : ∀ C M : ℝ, ∃ m : ℝ, M ≤ m ∧ C < F m) :
    Filter.limsup (fun m => ENNReal.ofReal (F m)) atTop = ⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  rw [frequently_atTop]
  intro M
  obtain ⟨m,hm,hr⟩ := hF r M
  refine ⟨m,hm,?_⟩
  have hh := ENNReal.ofReal_le_ofReal hr.le
  simpa only [ENNReal.ofReal_coe_nnreal] using hh

theorem real_tail_positive_iff_not_bounded {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) :
    (∀ m : ℝ, 0 < P.real {ω | m < X ω}) ↔ ¬ ∃ m : ℝ, ∀ᵐ ω ∂P, X ω ≤ m := by
  constructor
  · intro h ⟨m,hm⟩
    have hzero : P {ω | m < X ω} = 0 := by
      simpa only [ae_iff, not_le] using hm
    have hz : P.real {ω | m < X ω} = 0 := (measureReal_eq_zero_iff (by finiteness)).mpr hzero
    linarith [h m]
  · intro h m
    by_contra hnot
    have hz : P.real {ω | m < X ω} = 0 := le_antisymm (le_of_not_gt hnot) measureReal_nonneg
    have hz' := (measureReal_eq_zero_iff (by finiteness)).mp hz
    apply h
    refine ⟨m,?_⟩
    simpa only [ae_iff, not_le] using hz'

/-- For a nonnegative variable, compact support is exactly an almost-sure upper bound. -/
theorem not_compactly_supported_iff_not_bounded {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) (hX : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    (¬ ∃ K : Set ℝ, IsCompact K ∧ ∀ᵐ ω ∂P, X ω ∈ K) ↔
      ¬ ∃ m : ℝ, ∀ᵐ ω ∂P, X ω ≤ m := by
  constructor
  · intro h ⟨m,hm⟩
    apply h
    refine ⟨Icc 0 m,isCompact_Icc,?_⟩
    filter_upwards [hX,hm] with ω hω hω'
    exact ⟨hω,hω'⟩
  · intro h ⟨K,hK,hXK⟩
    obtain ⟨m,hm⟩ := hK.bddAbove
    apply h
    refine ⟨m,?_⟩
    filter_upwards [hXK] with ω hω
    exact hm hω

theorem survival_map {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) (hX : Measurable X) (m : ℝ) :
    survival (P.map X) m = P.real {ω | m < X ω} := by
  rw [survival, measureReal_def, Measure.map_apply hX measurableSet_Ioi]
  rfl

theorem weightedTail_map {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hInd : IndepFun X Y P) (t m : ℝ) :
    weightedTail (P.map X) (P.map Y) t m = P.real {ω | m < t*X ω+(1-t)*Y ω} := by
  have he := hInd.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hE : MeasurableSet {p : ℝ × ℝ | m < t*p.1+(1-t)*p.2} := by
    apply measurableSet_lt measurable_const
    fun_prop
  rw [weightedTail, ← he, measureReal_def, Measure.map_apply (hX.prodMk hY) hE]
  rfl

theorem tailRatio_map {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hInd : IndepFun X Y P) (t m : ℝ) :
    tailRatio (P.map X) (P.map Y) t m =
      P.real {ω | m < t*X ω+(1-t)*Y ω}/
        (P.real {ω | m < X ω}*P.real {ω | m < Y ω}) := by
  rw [tailRatio, weightedTail_map P X Y hX hY hInd,
    survival_map P X hX, survival_map P Y hY]

end

end Conjectures.FeldheimWeightedTail
end

-- ===== from lean/Conjectures/FeldheimWeightedTailStieltjesGrid.lean =====
section
/-!
# Feldheim–Feldheim’s weighted tail conjecture

Right-endpoint step functions for the atom-safe log-tail integral estimate
in §4, equation (9), of the recorded proof at
`results/feldheim-weighted-tail/PROOF.md`, commit
`2f800fa5191a1d747f126fa20f7e9c2b3730b085`.

The half-open cells retain their right endpoints. This is essential when
the probability measure has atoms. These lemmas are components of the
weighted-tail proof and do not by themselves settle that conjecture.
-/

open Set MeasureTheory Filter Finset
open scoped Topology

namespace Conjectures.FeldheimWeightedTail

noncomputable section

def stieltjesGrid (a b : ℝ) (N i : ℕ) : ℝ := a + (b-a)*(i:ℝ)/(N:ℝ)

@[simp] theorem stieltjesGrid_zero (a b : ℝ) (N : ℕ) : stieltjesGrid a b N 0 = a := by
  simp [stieltjesGrid]

theorem stieltjesGrid_last (a b : ℝ) {N : ℕ} (hN : 0 < N) :
    stieltjesGrid a b N N = b := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [stieltjesGrid, hn]

theorem stieltjesGrid_strictMono {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) :
    StrictMono (stieltjesGrid a b N) := by
  intro i j hij
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hc : (i:ℝ) < j := by exact_mod_cast hij
  simpa only [stieltjesGrid, add_comm] using add_lt_add_left (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left hc (sub_pos.mpr hab)) hn) a

theorem stieltjesGrid_step (a b : ℝ) (N i : ℕ) :
    stieltjesGrid a b N (i+1) - stieltjesGrid a b N i = (b-a)/(N:ℝ) := by
  simp only [stieltjesGrid, Nat.cast_add, Nat.cast_one]
  ring

theorem stieltjesGrid_cell_subset {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {i : ℕ} (hi : i < N) :
    Ioc (stieltjesGrid a b N i) (stieltjesGrid a b N (i+1)) ⊆ Ioc a b := by
  have hm := (stieltjesGrid_strictMono hab hN).monotone
  intro x hx
  refine ⟨lt_of_le_of_lt ?_ hx.1, hx.2.trans ?_⟩
  · simpa using hm (Nat.zero_le i)
  · simpa [stieltjesGrid_last a b hN] using hm (Nat.succ_le_of_lt hi)

theorem exists_stieltjesGrid_cell {a b x : ℝ} {N : ℕ} (hN : 0 < N)
    (hx : x ∈ Ioc a b) :
    ∃ i ∈ range N, x ∈ Ioc (stieltjesGrid a b N i) (stieltjesGrid a b N (i+1)) := by
  have hx' : x ∈ Ioc (stieltjesGrid a b N 0) (stieltjesGrid a b N N) := by
    simpa [stieltjesGrid_last a b hN] using hx
  have hh := Ioc_subset_biUnion_Ioc N (stieltjesGrid a b N) hx'
  obtain ⟨i, hi⟩ := mem_iUnion.mp hh
  obtain ⟨hi, hc⟩ := mem_iUnion.mp hi
  exact ⟨i, hi, hc⟩

theorem stieltjesGrid_cell_unique {a b x : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {i j : ℕ}
    (hi : x ∈ Ioc (stieltjesGrid a b N i) (stieltjesGrid a b N (i+1)))
    (hj : x ∈ Ioc (stieltjesGrid a b N j) (stieltjesGrid a b N (j+1))) : i = j := by
  have hm := (stieltjesGrid_strictMono hab hN).monotone
  rcases lt_trichotomy i j with h | h | h
  · have := hm (Nat.succ_le_of_lt h)
    exact False.elim (not_lt_of_ge (hi.2.trans this) hj.1)
  · exact h
  · have := hm (Nat.succ_le_of_lt h)
    exact False.elim (not_lt_of_ge (hj.2.trans this) hi.1)

def stieltjesStep (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range N, (Ioc (stieltjesGrid a b N i) (stieltjesGrid a b N (i+1))).indicator
    (fun _ => f (stieltjesGrid a b N (i+1))) x

theorem stieltjesStep_eq_of_mem {f : ℝ → ℝ} {a b x : ℝ} (hab : a < b)
    {N : ℕ} (hN : 0 < N) {i : ℕ} (hi : i ∈ range N)
    (hx : x ∈ Ioc (stieltjesGrid a b N i) (stieltjesGrid a b N (i+1))) :
    stieltjesStep f a b N x = f (stieltjesGrid a b N (i+1)) := by
  unfold stieltjesStep
  rw [sum_eq_single i]
  · exact indicator_of_mem hx _
  · intro j _ hji
    apply indicator_of_notMem
    intro hj
    exact hji (stieltjesGrid_cell_unique hab hN hj hx)
  · intro h
    exact False.elim (h hi)

theorem stieltjesStep_eq_zero_of_notMem {f : ℝ → ℝ} {a b x : ℝ} (hab : a < b)
    {N : ℕ} (hN : 0 < N) (hx : x ∉ Ioc a b) : stieltjesStep f a b N x = 0 := by
  apply sum_eq_zero
  intro i hi
  apply indicator_of_notMem
  intro hc
  exact hx (stieltjesGrid_cell_subset hab hN (mem_range.mp hi) hc)

theorem stieltjesStep_measurable (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    Measurable (stieltjesStep f a b N) := by
  exact Finset.measurable_sum _ (fun i _ => measurable_const.indicator measurableSet_Ioc)

theorem stieltjesStep_integrable (f : ℝ → ℝ) (a b : ℝ) (N : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (stieltjesStep f a b N) μ := by
  exact integrable_finsetSum _ (fun i _ => (integrable_const _).indicator measurableSet_Ioc)

theorem integral_stieltjesStep (f : ℝ → ℝ) (a b : ℝ) (N : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∫ x, stieltjesStep f a b N x ∂μ =
      ∑ i ∈ range N, μ.real (Ioc (stieltjesGrid a b N i) (stieltjesGrid a b N (i+1))) *
        f (stieltjesGrid a b N (i+1)) := by
  rw [show (fun x => stieltjesStep f a b N x) =
      fun x => ∑ i ∈ range N, (Ioc (stieltjesGrid a b N i)
        (stieltjesGrid a b N (i+1))).indicator
          (fun _ => f (stieltjesGrid a b N (i+1))) x from rfl]
  rw [integral_finsetSum _ (fun i _ => (integrable_const _).indicator measurableSet_Ioc)]
  apply sum_congr rfl
  intro i _
  rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]

theorem stieltjesStep_norm_le {f : ℝ → ℝ} {a b B : ℝ} (hab : a < b)
    {N : ℕ} (hN : 0 < N) (hB : 0 ≤ B)
    (hf : ∀ x ∈ Icc a b, ‖f x‖ ≤ B) (x : ℝ) :
    ‖stieltjesStep f a b N x‖ ≤ B := by
  by_cases hx : x ∈ Ioc a b
  · obtain ⟨i, hi, hcell⟩ := exists_stieltjesGrid_cell hN hx
    rw [stieltjesStep_eq_of_mem hab hN hi hcell]
    apply hf
    have hm := (stieltjesGrid_strictMono hab hN).monotone
    constructor
    · simpa using hm (Nat.zero_le (i+1))
    · simpa [stieltjesGrid_last a b hN] using hm (Nat.succ_le_of_lt (mem_range.mp hi))
  · rw [stieltjesStep_eq_zero_of_notMem hab hN hx, norm_zero]
    exact hB

end

end Conjectures.FeldheimWeightedTail
end

-- ===== from lean/Conjectures/FeldheimWeightedTailStieltjesLimit.lean =====
section
/-!
# Feldheim–Feldheim’s weighted tail conjecture

Convergence of the right-endpoint partition integrals, including at atoms.
This supplies the limiting step in §4, equation (9), of the recorded proof
at `2f800fa5191a1d747f126fa20f7e9c2b3730b085`.
-/

open Set MeasureTheory Filter Finset
open scoped Topology

namespace Conjectures.FeldheimWeightedTail

noncomputable section

theorem stieltjesStep_tendsto_of_mem {f : ℝ → ℝ} {a b x : ℝ} (hab : a < b)
    (hx : x ∈ Ioc a b) (hf : ContinuousWithinAt f (Ici x) x) :
    Tendsto (fun n : ℕ => stieltjesStep f a b (n+1) x) atTop (𝓝 (f x)) := by
  choose i hi hc using fun n : ℕ => exists_stieltjesGrid_cell (Nat.succ_pos n) hx
  let q : ℕ → ℝ := fun n => stieltjesGrid a b (n+1) (i n+1)
  have hlow (n : ℕ) : x ≤ q n := (hc n).2
  have hupp (n : ℕ) : q n ≤ x+(b-a)/(↑(n+1):ℝ) := by
    have hs := stieltjesGrid_step a b (n+1) (i n)
    have hl := (hc n).1
    dsimp only [q]
    linarith
  have hmesh : Tendsto (fun n : ℕ => (b-a)/(↑(n+1):ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one, mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b-a)
  have hu : Tendsto (fun n : ℕ => x+(b-a)/(↑(n+1):ℝ)) atTop (𝓝 x) := by
    simpa only [add_zero] using tendsto_const_nhds.add hmesh
  have hq : Tendsto q atTop (𝓝 x) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu hlow hupp
  have hqi : Tendsto q atTop (𝓝[Ici x] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq, Eventually.of_forall hlow⟩
  have hlim := hf.tendsto.comp hqi
  have heq : (fun n : ℕ => stieltjesStep f a b (n+1) x) = fun n => f (q n) := by
    funext n
    exact stieltjesStep_eq_of_mem hab (Nat.succ_pos n) (hi n) (hc n)
  rw [heq]
  exact hlim

theorem stieltjesStep_tendsto {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ x, ContinuousWithinAt f (Ici x) x) (x : ℝ) :
    Tendsto (fun n : ℕ => stieltjesStep f a b (n+1) x) atTop
      (𝓝 ((Ioc a b).indicator f x)) := by
  by_cases hx : x ∈ Ioc a b
  · rw [indicator_of_mem hx]
    exact stieltjesStep_tendsto_of_mem hab hx (hf x)
  · rw [indicator_of_notMem hx]
    have heq : (fun n : ℕ => stieltjesStep f a b (n+1) x) = fun _ => 0 := by
      funext n
      exact stieltjesStep_eq_zero_of_notMem hab (Nat.succ_pos n) hx
    rw [heq]
    exact tendsto_const_nhds

theorem integral_stieltjesStep_tendsto {f : ℝ → ℝ} {a b B : ℝ} (hab : a < b)
    (hf : ∀ x, ContinuousWithinAt f (Ici x) x) (hB : 0 ≤ B)
    (hbound : ∀ x ∈ Icc a b, ‖f x‖ ≤ B)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun n : ℕ => ∫ x, stieltjesStep f a b (n+1) x ∂μ) atTop
      (𝓝 (∫ x in Ioc a b, f x ∂μ)) := by
  have hh := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ : ℝ => B)
    (fun n => (stieltjesStep_measurable f a b (n+1)).aestronglyMeasurable)
    (integrable_const B)
    (fun n => Eventually.of_forall (stieltjesStep_norm_le hab (Nat.succ_pos n) hB hbound))
    (Eventually.of_forall (stieltjesStep_tendsto hab hf))
  simpa only [integral_indicator measurableSet_Ioc] using hh

end

end Conjectures.FeldheimWeightedTail
end

-- ===== from lean/Conjectures/FeldheimWeightedTailStieltjes.lean =====
section
/-!
# Feldheim–Feldheim’s weighted tail conjecture

The log-tail integral comparison for arbitrary probability laws, including
atoms and singular continuous laws. This follows §4, equation (9), of the
recorded proof at `2f800fa5191a1d747f126fa20f7e9c2b3730b085`, using right-endpoint
partition sums and dominated convergence. The underlying comparison is
also credited there to Feldheim–Feldheim, Observation 2.1.
-/

open Set MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace Conjectures.FeldheimWeightedTail

noncomputable section

theorem stieltjes_tail_right_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    ContinuousWithinAt (fun y => μ.real (Ioi y)) (Ici x) x := by
  have he : (fun y => μ.real (Ioi y)) = fun y => 1-cdf μ y := by
    funext y
    rw [cdf_eq_real]
    simpa only [compl_Iic] using
      (probReal_compl_eq_one_sub (μ := μ) (s := Iic y) measurableSet_Iic)
  rw [he]
  exact continuousWithinAt_const.sub ((cdf μ).right_continuous x)

theorem stieltjes_measureReal_Ioc (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a ≤ b) : μ.real (Ioc a b) = μ.real (Ioi a)-μ.real (Ioi b) := by
  rw [← Ioi_sdiff_Ioi]
  exact measureReal_sdiff (Ioi_subset_Ioi hab) measurableSet_Ioi

theorem stieltjes_log_sub_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.log u-Real.log v ≤ (u-v)*v⁻¹ := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hv)
  rw [Real.log_div hu.ne' hv.ne'] at h
  rw [sub_mul, mul_inv_cancel₀ hv.ne', ← div_eq_mul_inv]
  exact h

theorem stieltjes_inverse_tail_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ x : ℝ, 0 < μ.real (Ioi x)) {b x : ℝ} (hxb : x ≤ b) :
    ‖(μ.real (Ioi x))⁻¹‖ ≤ (μ.real (Ioi b))⁻¹ := by
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hμ x))]
  exact inv_anti₀ (hμ b) (measureReal_mono (Ioi_subset_Ioi hxb))

theorem stieltjes_inverse_tail_integrableOn (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ x : ℝ, 0 < μ.real (Ioi x)) (a b : ℝ) :
    IntegrableOn (fun x => (μ.real (Ioi x))⁻¹) (Ioc a b) μ := by
  have hs : Antitone (fun x : ℝ => μ.real (Ioi x)) :=
    fun _ _ hxy => measureReal_mono (Ioi_subset_Ioi hxy)
  refine (integrable_const ((μ.real (Ioi b))⁻¹)).mono'
    hs.measurable.inv.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact stieltjes_inverse_tail_bound μ hμ hx.2

theorem stieltjes_log_sub_le_step (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ x : ℝ, 0 < μ.real (Ioi x)) {a b : ℝ} (hab : a < b)
    {N : ℕ} (hN : 0 < N) :
    Real.log (μ.real (Ioi a))-Real.log (μ.real (Ioi b)) ≤
      ∫ x, stieltjesStep (fun y => (μ.real (Ioi y))⁻¹) a b N x ∂μ := by
  rw [integral_stieltjesStep]
  have htel : (∑ i ∈ range N,
      (Real.log (μ.real (Ioi (stieltjesGrid a b N i))) -
        Real.log (μ.real (Ioi (stieltjesGrid a b N (i+1)))))) =
      Real.log (μ.real (Ioi a))-Real.log (μ.real (Ioi b)) := by
    rw [sum_range_sub']
    simp [stieltjesGrid_last a b hN]
  rw [← htel]
  apply sum_le_sum
  intro i _
  rw [stieltjes_measureReal_Ioc μ ((stieltjesGrid_strictMono hab hN).monotone
    (Nat.le_succ i))]
  exact stieltjes_log_sub_le (hμ _) (hμ _)

/-- Atom-safe log-tail increment bound: all quantities are those of the actual law. -/
theorem log_tail_increment_le_inverse_tail_integral (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : ∀ x : ℝ, 0 < μ.real (Ioi x))
    {a b : ℝ} (hab : a < b) :
    (-Real.log (μ.real (Ioi b)))-(-Real.log (μ.real (Ioi a))) ≤
      ∫ x in Ioc a b, (μ.real (Ioi x))⁻¹ ∂μ := by
  have hc : ∀ x : ℝ, ContinuousWithinAt (fun y => (μ.real (Ioi y))⁻¹) (Ici x) x :=
    fun x => (stieltjes_tail_right_continuous μ x).inv₀ (hμ x).ne'
  have ht := integral_stieltjesStep_tendsto (f := fun y => (μ.real (Ioi y))⁻¹)
    hab hc (inv_nonneg.mpr (hμ b).le)
    (fun _ hx => stieltjes_inverse_tail_bound μ hμ hx.2) μ
  have hle := ge_of_tendsto' ht (fun n => stieltjes_log_sub_le_step μ hμ hab (Nat.succ_pos n))
  linarith

end

end Conjectures.FeldheimWeightedTail
end

-- ===== from lean/Conjectures/FeldheimWeightedTail.lean =====
section
/-!
# Feldheim–Feldheim’s weighted tail conjecture

Conjecture 1 of Naomi Dvora Feldheim and Ohad Noy Feldheim, *Mean and
Minimum of Independent Random Variables*, §1.1, arXiv:1609.03004v3,
Israel Journal of Mathematics 244 (2021), 857–882.

This formalizes the existing argument recorded by Cinna Davis in
`results/feldheim-weighted-tail/PROOF.md`, commit
`2f800fa5191a1d747f126fa20f7e9c2b3730b085`. The authors' earlier equal-weight
and iid results and inverse-increment idea are credited by that argument.
The entry's uncertainty about worldwide priority is preserved.

The theorem retains every weight 0 < t < 1, distinct arbitrary laws, atoms,
and singular laws. The final original statement uses nonnegative random
variables with no almost-sure finite upper bound. A stronger law theorem
and independent-variable theorem require only unboundedness above.
No stability, convex approximation, inverse-level, density, or Stieltjes
hypothesis remains in these endpoints.

The higher-dimensional norm and finite-threshold supplements are separate
and are not claimed as formalized here.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Conjectures.FeldheimWeightedTail

noncomputable section

/-- The weighted-tail ratio exceeds every bound arbitrarily far out, for arbitrary laws. -/
theorem tailRatio_arbitrarily_large (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : UnboundedLaw μ) (hν : UnboundedLaw ν)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (C M : ℝ) :
    ∃ m : ℝ, M ≤ m ∧ C < tailRatio μ ν t m := by
  apply exists_large_tailRatio_of_log_integral μ ν hμ hν ?_ ht ht1 C M
  intro a b hab
  simpa only [logTail,survival] using
    log_tail_increment_le_inverse_tail_integral μ hμ hab

/-- The literal infinite limsup of the actual probability-law ratio. -/
theorem tailRatio_limsup_eq_top (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : UnboundedLaw μ) (hν : UnboundedLaw ν)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    Filter.limsup (fun m => ENNReal.ofReal (tailRatio μ ν t m)) atTop = ⊤ :=
  limsup_ofReal_eq_top_of_unbounded (tailRatio_arbitrarily_large μ ν hμ hν ht ht1)

/-- The joint-law bridge gives the same statement for arbitrary independent random variables. -/
theorem independent_tail_limsup {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hInd : IndepFun X Y P)
    (hXunbounded : ¬ ∃ m : ℝ, ∀ᵐ ω ∂P, X ω ≤ m)
    (hYunbounded : ¬ ∃ m : ℝ, ∀ᵐ ω ∂P, Y ω ≤ m)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    Filter.limsup (fun m => ENNReal.ofReal
      (P.real {ω | m < t*X ω+(1-t)*Y ω}/
        (P.real {ω | m < X ω}*P.real {ω | m < Y ω}))) atTop = ⊤ := by
  have hμ : UnboundedLaw (P.map X) := by
    intro m
    rw [survival_map P X hX m]
    exact (real_tail_positive_iff_not_bounded P X).mpr hXunbounded m
  have hν : UnboundedLaw (P.map Y) := by
    intro m
    rw [survival_map P Y hY m]
    exact (real_tail_positive_iff_not_bounded P Y).mpr hYunbounded m
  let _ := P.isProbabilityMeasure_map hX.aemeasurable
  let _ := P.isProbabilityMeasure_map hY.aemeasurable
  have hh := tailRatio_limsup_eq_top (P.map X) (P.map Y) hμ hν ht ht1
  simpa only [tailRatio_map P X Y hX hY hInd] using hh

/-- The original full nonnegative, distinct-law, arbitrary-weight conjecture. -/
theorem feldheim_feldheim_conjecture {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hInd : IndepFun X Y P)
    (hXnonnegative : ∀ᵐ ω ∂P, 0 ≤ X ω) (hYnonnegative : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hXnoncompact : ¬ ∃ K : Set ℝ, IsCompact K ∧ ∀ᵐ ω ∂P, X ω ∈ K)
    (hYnoncompact : ¬ ∃ K : Set ℝ, IsCompact K ∧ ∀ᵐ ω ∂P, Y ω ∈ K)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    Filter.limsup (fun m => ENNReal.ofReal
      (P.real {ω | m < t*X ω+(1-t)*Y ω}/
        (P.real {ω | m < X ω}*P.real {ω | m < Y ω}))) atTop = ⊤ :=
  independent_tail_limsup P X Y hX hY hInd
    ((not_compactly_supported_iff_not_bounded P X hXnonnegative).mp hXnoncompact)
    ((not_compactly_supported_iff_not_bounded P Y hYnonnegative).mp hYnoncompact) ht ht1

end

end Conjectures.FeldheimWeightedTail
end

open Prove2MeFeldheimWeightedTail

open scoped BigOperators

theorem solution (μ ν : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0)
    (hu : ∀ x : ℝ, 0 < μ (Set.Ioi x)) (hv : ∀ x : ℝ, 0 < ν (Set.Ioi x))
    (weight : ℝ) (hweight_pos : 0 < weight) (hweight_lt : weight < 1) (C M : ℝ) (hC : 0 < C) :
    ∃ t ≥ M, C * tail μ t * tail ν t < weightedTail μ ν weight t := by
  have hU : Conjectures.FeldheimWeightedTail.UnboundedLaw μ :=
    fun x => ENNReal.toReal_pos (ne_of_gt (hu x)) (MeasureTheory.measure_ne_top μ _)
  have hV : Conjectures.FeldheimWeightedTail.UnboundedLaw ν :=
    fun x => ENNReal.toReal_pos (ne_of_gt (hv x)) (MeasureTheory.measure_ne_top ν _)
  obtain ⟨t, ht, hr⟩ := Conjectures.FeldheimWeightedTail.tailRatio_arbitrarily_large
    μ ν hU hV hweight_pos hweight_lt C M
  have hden : 0 < Prove2MeFeldheimWeightedTail.tail μ t * Prove2MeFeldheimWeightedTail.tail ν t :=
    mul_pos (hU t) (hV t)
  change C < Prove2MeFeldheimWeightedTail.weightedTail μ ν weight t /
    (Prove2MeFeldheimWeightedTail.tail μ t * Prove2MeFeldheimWeightedTail.tail ν t) at hr
  exact ⟨t, ht, by simpa only [mul_assoc] using (lt_div_iff₀ hden).mp hr⟩
