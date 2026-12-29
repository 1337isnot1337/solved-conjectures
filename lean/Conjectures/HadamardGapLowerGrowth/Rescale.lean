import Conjectures.HadamardGapLowerGrowth.Levels
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The rescaled series

The structure `Resc` collects the properties of the rescaled function `F_m` of Section 3 of the
written proof for one value of `m`. This file proves the estimates that are uniform in `m`: the
Lipschitz bound, the comparison at points outside the set `G_m`, and the extraction of one
coefficient by a mean value over an interval.
-/

open MeasureTheory Real Complex Filter Topology Finset

namespace HadamardGapLowerGrowth

/-- The properties of the rescaled series with coefficients `b` and frequencies `l`. In the written
proof `p = m`, `Y = x_m / h_m`, `ν = ν(x_m)`, and `B` is the set of all `u` for which
`θ_m + h_m u` is not in `G_m`. -/
structure Resc (q ℓ p : ℝ) (b : ℕ → ℂ) (l : ℕ → ℝ) (ν : ℕ) (B : Set ℝ) (Y : ℝ) : Prop where
  freq : Freq q l
  one_lt : 1 < Y
  summ : ∀ y, -Y < y → Summable fun k => c b l k y
  le_one : ∀ k, ‖b k‖ ≤ 1
  le_exp : ∀ k, ‖b k‖ ≤ 2 * rexp (-l k)
  top : ‖b ν‖ = 1
  two : ∃ k, ‖b k‖ = 2 * rexp (-l k)
  later : ∃ y, -Y < y ∧ y ≤ 0 ∧ ∃ k, ν < k ∧ c b l ν y ≤ c b l k y
  lower : ∀ u y, u ∉ B → -Y < y → y ≤ p → ∀ k, (1 - 2 / p) * ℓ * c b l k y ≤ ‖F b l y u‖
  ge_zero : (1 - 2 / p) * ℓ ≤ ‖F b l 0 0‖
  le_zero : ‖F b l 0 0‖ ≤ (1 + 2 / p) * ℓ
  meas : MeasurableSet B
  bad : ∀ ρ, 0 < ρ → ρ ≤ p → volume.real (B ∩ Set.Ioc (-ρ) ρ) ≤ 2 * ρ / p ^ 2

/-- The series as a function of `w = u + iy`. -/
noncomputable def Phi (b : ℕ → ℂ) (l : ℕ → ℝ) (w : ℂ) : ℂ := F b l w.im w.re

/-- The coefficients of `Φ(u) - Φ(u + i)`. -/
noncomputable def dif (b : ℕ → ℂ) (l : ℕ → ℝ) (k : ℕ) : ℂ := b k * ((1 - rexp (-l k) : ℝ) : ℂ)

lemma term_eq (b : ℕ → ℂ) (l : ℕ → ℝ) (k : ℕ) (w : ℂ) :
    coef b l w.im k * ex (l k) w.re = b k * cexp (I * l k * w) := by
  rw [coef, ex, mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  conv_rhs => rw [← Complex.re_add_im w]
  push_cast
  linear_combination (-(l k : ℂ) * w.im) * Complex.I_sq

lemma Phi_eq (b : ℕ → ℂ) (l : ℕ → ℝ) (w : ℂ) :
    Phi b l w = ∑' k, b k * cexp (I * l k * w) := by
  rw [Phi, F, G]; exact tsum_congr fun k => term_eq b l k w

lemma norm_cexp_sub_le {z w : ℂ} {M : ℝ} (hz : z.re ≤ M) (hw : w.re ≤ M) :
    ‖cexp z - cexp w‖ ≤ rexp M * ‖z - w‖ := by
  have hs : Convex ℝ {z : ℂ | z.re ≤ M} := convex_halfSpace_re_le M
  refine hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := cexp)
    (fun x _ => (Complex.hasDerivAt_exp x).hasDerivWithinAt) (fun x hx => ?_) hw hz
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.2 hx

namespace Resc
variable {q ℓ p : ℝ} {b : ℕ → ℂ} {l : ℕ → ℝ} {ν : ℕ} {B : Set ℝ} {Y : ℝ}
variable (H : Resc q ℓ p b l ν B Y)
include H

lemma summ_coef {y : ℝ} (hy : -Y < y) : Summable fun k => ‖coef b l y k‖ := by
  simp only [norm_coef]; exact H.summ y hy

lemma c_le {ρ y : ℝ} (hy : -1 + ρ ≤ y) (k : ℕ) : c b l k y ≤ 2 * rexp (-(l k * ρ)) := by
  have hl := H.freq.pos k
  calc _ ≤ 2 * rexp (-l k) * rexp (-(l k * y)) := by unfold c; gcongr; exact H.le_exp k
    _ = 2 * rexp (-l k + -(l k * y)) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ _ := by gcongr; nlinarith

lemma top_lt : l ν ≤ 1 := by
  have h := H.le_exp ν
  rw [H.top] at h
  by_contra hc
  push Not at hc
  have h1 : rexp (-l ν) < rexp (-1) := Real.exp_lt_exp.2 (by linarith)
  have h2 : rexp (-1) * rexp 1 = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-1), Real.add_one_le_exp 1]

lemma differentiableOn_Phi : DifferentiableOn ℂ (Phi b l) {w | -1 < w.im} := by
  intro w hw
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ, 0 < ρ ∧ -1 + ρ < w.im :=
    ⟨(w.im + 1) / 2, by have : -1 < w.im := hw; linarith, by have : -1 < w.im := hw; linarith⟩
  have ho : IsOpen {w : ℂ | -1 + ρ < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd : DifferentiableOn ℂ (fun w => ∑' k, b k * cexp (I * l k * w)) {w | -1 + ρ < w.im} := by
    refine differentiableOn_tsum_of_summable_norm (u := fun k => 2 * rexp (-(l k * ρ)))
      ((H.freq.summable_exp hρ0).mul_left 2) (fun k => by fun_prop) ho fun k w hw => ?_
    rw [← term_eq, norm_mul, norm_ex, mul_one, norm_coef]
    exact H.c_le (le_of_lt hw) k
  refine ((hd.differentiableAt (ho.mem_nhds hρ)).congr_of_eventuallyEq ?_).differentiableWithinAt
  exact Eventually.of_forall fun w => Phi_eq b l w

/-- The Lipschitz bound in the half-plane `Im w ≥ -1 + ρ`. -/
lemma Phi_lip {ρ : ℝ} (hρ : 0 < ρ) {w w' : ℂ} (hw : -1 + ρ ≤ w.im) (hw' : -1 + ρ ≤ w'.im) :
    ‖Phi b l w - Phi b l w'‖ ≤ 2 * gc q / ρ * ‖w - w'‖ := by
  have hs : ∀ v : ℂ, -1 + ρ ≤ v.im → Summable fun k => b k * cexp (I * l k * v) := fun v hv => by
    refine Summable.of_norm_bounded ((H.freq.summable_exp hρ).mul_left 2) fun k => ?_
    rw [← term_eq, norm_mul, norm_ex, mul_one, norm_coef]
    exact H.c_le hv k
  rw [Phi_eq, Phi_eq, ← (hs w hw).tsum_sub (hs w' hw')]
  have hle : ∀ k, ‖b k * cexp (I * l k * w) - b k * cexp (I * l k * w')‖
      ≤ 2 * ‖w - w'‖ * (l k * rexp (-(l k * ρ))) := by
    intro k
    have hl := H.freq.pos k
    have hre : ∀ v : ℂ, (I * l k * v).re = -(l k * v.im) := fun v => by simp
    rw [← mul_sub, norm_mul]
    have h1 : ‖cexp (I * l k * w) - cexp (I * l k * w')‖ ≤ rexp (l k * (1 - ρ))
        * (l k * ‖w - w'‖) := by
      refine (norm_cexp_sub_le (M := l k * (1 - ρ)) (by rw [hre]; nlinarith)
        (by rw [hre]; nlinarith)).trans_eq ?_
      rw [← mul_sub, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hl]
    calc _ ≤ 2 * rexp (-l k) * (rexp (l k * (1 - ρ)) * (l k * ‖w - w'‖)) := by
          gcongr; exact H.le_exp k
      _ = 2 * ‖w - w'‖ * (l k * (rexp (-l k) * rexp (l k * (1 - ρ)))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 4; ring
  refine (tsum_of_norm_bounded ((H.freq.summable_mul_exp hρ).mul_left _).hasSum hle).trans ?_
  rw [tsum_mul_left]
  calc _ ≤ 2 * ‖w - w'‖ * (gc q / ρ) := by gcongr; exact H.freq.tsum_mul_exp_le hρ
    _ = _ := by ring

/-- Near every point there is a point outside the exceptional set. -/
lemma exists_near (hp : 3 ≤ p) {u : ℝ} (hu : |u| + 2 / p ≤ p) :
    ∃ u', |u' - u| ≤ 2 / p ∧ u' ∉ B := by
  have hp0 : 0 < p := by linarith
  have h2 : 0 < 2 / p := by positivity
  by_contra hc
  push Not at hc
  have hu' := abs_le.1 (show |u| ≤ p - 2 / p by linarith)
  have hsub : Set.Ioc (u - 2 / p) (u + 2 / p) ⊆ B ∩ Set.Ioc (-p) p := fun t ht =>
    ⟨hc t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]),
      by linarith [ht.1], by linarith [ht.2]⟩
  have h3 := measureReal_mono (μ := volume) hsub
    ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top).ne
  rw [Real.volume_real_Ioc_of_le (by linarith)] at h3
  have h4 := h3.trans (H.bad p hp0 le_rfl)
  have h5 : 2 * p / p ^ 2 = 2 / p := by field_simp
  rw [h5] at h4
  linarith

/-! ### Extraction of a coefficient -/

lemma norm_dif_le (k : ℕ) : ‖dif b l k‖ ≤ 2 * (l k * rexp (-(l k * 1))) := by
  have hl := H.freq.pos k
  have h1 : 1 - rexp (-l k) ≤ l k := by linarith [Real.add_one_le_exp (-l k)]
  have h0 : 0 ≤ 1 - rexp (-l k) := by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hl.le)]
  rw [dif, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  calc _ ≤ 2 * rexp (-l k) * l k := by gcongr; exact H.le_exp k
    _ = _ := by rw [mul_one]; ring

lemma summ_dif : Summable fun k => ‖dif b l k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) H.norm_dif_le
    ((H.freq.summable_mul_exp one_pos).mul_left 2)

lemma Phi_sub_eq (u : ℝ) : Phi b l u - Phi b l (u + I) = G (dif b l) l u := by
  have h0 : (u : ℂ).im = 0 := Complex.ofReal_im u
  have h1 : ((u : ℂ) + I).im = 1 := by simp
  have h2 : (u : ℂ).re = u := Complex.ofReal_re u
  have h3 : ((u : ℂ) + I).re = u := by simp
  rw [Phi, Phi, h0, h1, h2, h3, F, F, G, G,
    ← (summable_term (H.summ_coef (by linarith [H.one_lt])) l u).tsum_sub
      (summable_term (H.summ_coef (by linarith [H.one_lt])) l u)]
  refine tsum_congr fun k => ?_
  rw [← sub_mul, coef, coef, dif]
  congr 1
  rw [← mul_sub]; simp

/-- The mean of `(Φ(u) - Φ(u + i)) e^{-i l_k u}` over `(-R, R]` is close to the coefficient. -/
lemma extract {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) {k : ℕ} (hk : δ ≤ l k) :
    ‖∫ u : ℝ, (Phi b l u - Phi b l (u + I)) * ex (-l k) u ∂iv (-R) R - dif b l k‖
      ≤ 2 * gc q ^ 2 / (R * δ) := by
  have hlt : -R < R := by linarith
  have := isProb_iv hlt
  have hq := H.freq.one_lt
  have hg := one_lt_gc hq
  have hsd := H.summ_dif
  have e1 : ∀ u : ℝ, (Phi b l u - Phi b l (u + I)) * ex (-l k) u
      = ∑' j, dif b l j * ex (l j - l k) u := by
    intro u
    rw [H.Phi_sub_eq, G, ← tsum_mul_right]
    exact tsum_congr fun j => by rw [mul_assoc, ex_mul, sub_eq_add_neg]
  simp only [e1]
  have i1 : ∀ j, Integrable (fun u => dif b l j * ex (l j - l k) u) (iv (-R) R) := fun j =>
    (HadamardGapDeficiency.integrable_ex _).const_mul _
  have n1 : ∀ j, ∫ u, ‖dif b l j * ex (l j - l k) u‖ ∂iv (-R) R = ‖dif b l j‖ := fun j => by
    simp only [norm_mul, norm_ex, mul_one]; simp
  rw [← integral_tsum_of_summable_integral_norm i1 (by simpa only [n1] using hsd)]
  simp only [integral_const_mul]
  let m : ℕ → ℂ := fun j => ∫ u, ex (l j - l k) u ∂iv (-R) R
  have hm1 : ∀ j, ‖m j‖ ≤ 1 := fun j => by
    have := norm_integral_le_of_norm_le_const (μ := iv (-R) R) (f := ex (l j - l k)) (C := 1)
      (Eventually.of_forall fun u => (norm_ex _ u).le)
    simpa using this
  have hs1 : Summable fun j => dif b l j * m j :=
    Summable.of_norm_bounded hsd fun j => by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hm1 j)
  have hs2 : Summable fun j => if j = k then dif b l k else 0 := (hasSum_ite_eq k _).summable
  have e2 : dif b l k = ∑' j, if j = k then dif b l k else 0 :=
    (tsum_ite_eq k fun _ => dif b l k).symm
  change ‖∑' j, dif b l j * m j - dif b l k‖ ≤ _
  rw [e2, ← hs1.tsum_sub hs2]
  have hle : ∀ j, ‖dif b l j * m j - (if j = k then dif b l k else 0)‖
      ≤ 2 * (gc q / (R * δ)) * (l j * rexp (-(l j * 1))) := by
    intro j
    have hlj := H.freq.pos j
    split_ifs with hj
    · subst hj
      have : m j = 1 := by simp [m, ex_zero]
      rw [this, mul_one, sub_self, norm_zero]; positivity
    · rw [sub_zero, norm_mul]
      have hgap := H.freq.le_abs_sub hj hk
      have hpos : 0 < δ / gc q := by positivity
      have h1 : ‖m j‖ ≤ gc q / (R * δ) := by
        refine (decay_iv hlt _ (abs_pos.1 (hpos.trans_le hgap))).trans ?_
        calc _ ≤ 2 / (R - -R) / (δ / gc q) := by
              have : 0 < R - -R := by linarith
              gcongr
          _ = _ := by field_simp; ring
      calc _ ≤ 2 * (l j * rexp (-(l j * 1))) * (gc q / (R * δ)) := by
            gcongr; exact H.norm_dif_le j
        _ = _ := by ring
  refine (tsum_of_norm_bounded ((H.freq.summable_mul_exp one_pos).mul_left _).hasSum hle).trans ?_
  rw [tsum_mul_left]
  calc _ ≤ 2 * (gc q / (R * δ)) * (gc q / 1) := by gcongr; exact H.freq.tsum_mul_exp_le one_pos
    _ = _ := by ring

end Resc

end HadamardGapLowerGrowth
