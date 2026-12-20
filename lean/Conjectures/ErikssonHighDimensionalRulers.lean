import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Eriksson's high-dimensional rulers: the entropy lower bound

Formalization of `results/eriksson-high-dimensional-rulers/PROOF.md`.

* `card_sq_lower_bound`: if `A ⊆ ℝ^d` is finite, `N ≥ 1` and `A - A` contains every integer
  vector with all coordinates in `[-N, N]`, then `|A|^2 ≥ (2N+1)^d / (1/2 + exp(-d/7682400))`.
  `card_sq_lower_bound_int` is the same statement for `A ⊆ ℤ^d`.
* `F_upper`: the face-corner construction gives `F_d(N) ≤ (2^((d+1)/2) + δ) N^(d/2)` eventually.
* `F_lower_normalised`, `F_lower_normalised_sharp`: unconditional lower bounds for
  `F_d(N)/N^(d/2)`, with factors `√2(1-ε)` and `√2/√(1+2ε)`, `ε = exp(-d/7682400)`.
* `eriksson_conjecture_4_3_of_limits_exist` (conditional on the existence of `c_d`): assuming the limits `c_d = lim F_d(N)/N^(d/2)` exist, one has
  `0 ≤ √2 - c_d/2^(d/2) ≤ √2 exp(-d/7682400)` and `c_d / 2^(d/2) → √2`.

The proof follows the repository argument: Pinsker's inequality (proved here from a
one-variable calculus inequality), entropy and mutual information of uniform laws on finite
cells, the one-bit increment of the conditional total correlation, the phase obstruction for
three complex numbers, the explicit character sum at frequency `3π/(2N+1)`, and the triangle
counting bound for a symmetric choice of one ordered pair per difference.

See `results/eriksson-high-dimensional-rulers/FORMALIZATION.md`.
-/

noncomputable section

namespace ErikssonHighDimensionalRulers

open Finset Real

/-! ## 1. A one-variable inequality and Pinsker's inequality -/

/-- `ψ x = (x+1) log x - 2(x-1)` is nondecreasing on `(0,∞)`. -/
lemma psi_mono : MonotoneOn (fun x : ℝ => (x + 1) * Real.log x - 2 * (x - 1)) (Set.Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => Real.log x + (x + 1) / x - 2)
    (convex_Ioi 0) ?_ ?_ ?_
  · intro x hx
    have hx' : x ≠ 0 := ne_of_gt hx
    exact ((((continuousAt_id.add continuousAt_const).mul
      (Real.continuousAt_log hx')).sub (continuousAt_const.mul
        (continuousAt_id.sub continuousAt_const)))).continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx' : x ≠ 0 := ne_of_gt hx
    have h1 : HasDerivAt (fun x : ℝ => (x + 1) * Real.log x) (1 * Real.log x + (x + 1) * x⁻¹) x :=
      ((hasDerivAt_id x).add_const 1).mul (Real.hasDerivAt_log hx')
    have h2 : HasDerivAt (fun x : ℝ => 2 * (x - 1)) (2 * 1) x :=
      ((hasDerivAt_id x).sub_const 1).const_mul 2
    have h3 := (h1.sub h2).hasDerivWithinAt (s := interior (Set.Ioi 0))
    convert h3 using 1
    field_simp
  · intro x hx
    rw [interior_Ioi] at hx
    have := Real.one_sub_inv_le_log_of_pos hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have e : (x + 1) / x = 1 + x⁻¹ := by field_simp
    rw [e]; linarith

lemma psi_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ (x + 1) * Real.log x - 2 * (x - 1) := by
  have := psi_mono (show (1:ℝ) ∈ Set.Ioi 0 by norm_num) (show x ∈ Set.Ioi 0 by
    simp only [Set.mem_Ioi]; linarith) hx
  simpa using this

lemma psi_nonpos {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1) : (x + 1) * Real.log x - 2 * (x - 1) ≤ 0 := by
  have := psi_mono (show x ∈ Set.Ioi 0 from hx0) (show (1:ℝ) ∈ Set.Ioi 0 by norm_num) hx
  simpa using this

/-- The function `φ x = (2x+4)(x log x - x + 1) - 3(x-1)^2`. -/
def phiK (x : ℝ) : ℝ := (2 * x + 4) * (x * Real.log x - x + 1) - 3 * (x - 1) ^ 2

lemma phiK_hasDeriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt phiK (4 * ((x + 1) * Real.log x - 2 * (x - 1))) x := by
  have hx' : x ≠ 0 := ne_of_gt hx
  have hl : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log hx')
  have h1 : HasDerivAt (fun x : ℝ => x * Real.log x - x + 1) (1 * Real.log x + x * x⁻¹ - 1) x :=
    (hl.sub (hasDerivAt_id x)).add_const 1
  have h2 : HasDerivAt (fun x : ℝ => 2 * x + 4) (2 * 1) x :=
    ((hasDerivAt_id x).const_mul 2).add_const 4
  have h3 : HasDerivAt (fun x : ℝ => 3 * (x - 1) ^ 2) (3 * (2 * (x - 1) ^ 1 * 1)) x := by
    have := ((hasDerivAt_id x).sub_const 1).pow 2
    simpa using this.const_mul 3
  have h := (h2.mul h1).sub h3
  unfold phiK
  convert h using 1
  field_simp
  ring

lemma phiK_continuousOn : ContinuousOn phiK (Set.Ioi 0) := by
  intro x hx
  exact (phiK_hasDeriv hx).continuousAt.continuousWithinAt

lemma phiK_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ phiK x := by
  have h1 : phiK 1 = 0 := by simp [phiK]
  rcases le_total 1 x with h | h
  · have hm : MonotoneOn phiK (Set.Ici 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x =>
        4 * ((x + 1) * Real.log x - 2 * (x - 1))) (convex_Ici 1) ?_ ?_ ?_
      · exact phiK_continuousOn.mono (fun y (hy : 1 ≤ y) => show (0:ℝ) < y by linarith)
      · intro y hy
        rw [interior_Ici] at hy
        exact (phiK_hasDeriv (show (0:ℝ) < y by simp only [Set.mem_Ioi] at hy; linarith)
          ).hasDerivWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        have := psi_nonneg (show (1:ℝ) ≤ y from le_of_lt hy)
        linarith
    have := hm (Set.mem_Ici.mpr (le_refl (1:ℝ))) (show x ∈ Set.Ici 1 from h) h
    linarith
  · have hm : AntitoneOn phiK (Set.Ioc 0 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x =>
        4 * ((x + 1) * Real.log x - 2 * (x - 1))) (convex_Ioc 0 1) ?_ ?_ ?_
      · exact phiK_continuousOn.mono (fun y hy => hy.1)
      · intro y hy
        rw [interior_Ioc] at hy
        exact (phiK_hasDeriv hy.1).hasDerivWithinAt
      · intro y hy
        rw [interior_Ioc] at hy
        have := psi_nonpos hy.1 (le_of_lt hy.2)
        linarith
    have := hm (show x ∈ Set.Ioc 0 1 from ⟨hx, h⟩) (show (1:ℝ) ∈ Set.Ioc 0 1 by
      constructor <;> norm_num) h
    linarith

/-- `3(x-1)^2 ≤ (2x+4)(x log x - x + 1)` for `x ≥ 0`. -/
lemma key_ineq {x : ℝ} (hx : 0 ≤ x) : 3 * (x - 1) ^ 2 ≤ (2 * x + 4) * (x * Real.log x - x + 1) := by
  rcases eq_or_lt_of_le hx with h | h
  · subst h; norm_num
  · have := phiK_nonneg h
    unfold phiK at this; linarith

/-- Pointwise form: `(3/2)(p-r)^2/(p+2r) ≤ p log(p/r) - p + r`. -/
lemma pointwise_pinsker {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) :
    3 / 2 * ((p - r) ^ 2 / (p + 2 * r)) ≤ p * Real.log (p / r) - p + r := by
  have hx : 0 ≤ p / r := div_nonneg hp hr.le
  have hk := key_ineq hx
  set x := p / r with hxdef
  have e1 : p = x * r := by rw [hxdef]; field_simp
  have hx2 : 0 < 2 * x + 4 := by linarith
  have l1 : 3 / 2 * ((p - r) ^ 2 / (p + 2 * r)) = r * (3 * (x - 1) ^ 2) / (2 * x + 4) := by
    rw [e1]; field_simp; ring
  have l2 : p * Real.log x - p + r = r * (x * Real.log x - x + 1) := by rw [e1]; ring
  rw [l1, l2, div_le_iff₀ hx2]
  nlinarith [mul_le_mul_of_nonneg_left hk hr.le]

/-- **Pinsker's inequality** for finitely supported distributions, tested against a complex
function bounded by one. -/
lemma pinsker {β : Type*} (S : Finset β) (p r : β → ℝ) (hp : ∀ x ∈ S, 0 ≤ p x)
    (hr : ∀ x ∈ S, 0 < r x) (hp1 : ∑ x ∈ S, p x = 1) (hr1 : ∑ x ∈ S, r x = 1)
    (f : β → ℂ) (hf : ∀ x ∈ S, ‖f x‖ ≤ 1) :
    ‖∑ x ∈ S, ((p x - r x : ℝ) : ℂ) * f x‖ ^ 2 ≤ 2 * ∑ x ∈ S, p x * Real.log (p x / r x) := by
  have h1 : ‖∑ x ∈ S, ((p x - r x : ℝ) : ℂ) * f x‖ ≤ ∑ x ∈ S, |p x - r x| := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun x hx => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf x hx)
  have hpos : ∀ x ∈ S, 0 < p x + 2 * r x := fun x hx => by linarith [hp x hx, hr x hx]
  have h2 := sq_sum_div_le_sum_sq_div S (fun x => |p x - r x|) hpos
  have h3 : ∑ x ∈ S, (p x + 2 * r x) = 3 := by
    rw [sum_add_distrib, ← mul_sum, hp1, hr1]; norm_num
  have h4 : ∑ x ∈ S, |p x - r x| ^ 2 / (p x + 2 * r x) ≤
      2 / 3 * ∑ x ∈ S, (p x * Real.log (p x / r x) - p x + r x) := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    have := pointwise_pinsker (hp x hx) (hr x hx)
    rw [sq_abs]; linarith
  have h5 : ∑ x ∈ S, (p x * Real.log (p x / r x) - p x + r x) =
      ∑ x ∈ S, p x * Real.log (p x / r x) := by
    rw [sum_add_distrib, sum_sub_distrib, hp1, hr1]; ring
  have h6 : (∑ x ∈ S, |p x - r x|) ^ 2 ≤ 2 * ∑ x ∈ S, p x * Real.log (p x / r x) := by
    have := h2.trans h4
    rw [h3, h5] at this
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3)] at this
    linarith
  have h0 : 0 ≤ ‖∑ x ∈ S, ((p x - r x : ℝ) : ℂ) * f x‖ := norm_nonneg _
  nlinarith

/-! ## 2. Empirical counts, entropy sums and Gibbs' inequality

All laws in the argument are uniform laws on finite sets `C` (cells of a partition of the set
of triangles).  For a function `F` and a point `ω ∈ C`, `cnt C F ω` is the number of points of
`C` on which `F` takes the value `F ω`; thus `log (|C| / cnt C F ω)` is the pointwise
information of `F`, and its sum over `C` is `|C|` times the Shannon entropy of `F` under the
uniform law on `C`. -/

section Counting

variable {ι β γ : Type*} [DecidableEq β] [DecidableEq γ]

/-- Number of points of `C` where `F` takes the value `x`. -/
def cntv (C : Finset ι) (F : ι → β) (x : β) : ℕ := (C.filter (fun ω => F ω = x)).card

/-- Number of points of `C` where `F` agrees with its value at `ω`. -/
def cnt (C : Finset ι) (F : ι → β) (ω : ι) : ℕ := cntv C F (F ω)

lemma cnt_pos {C : Finset ι} {F : ι → β} {ω : ι} (h : ω ∈ C) : 0 < cnt C F ω :=
  card_pos.mpr ⟨ω, mem_filter.mpr ⟨h, rfl⟩⟩

lemma cnt_pos_real {C : Finset ι} {F : ι → β} {ω : ι} (h : ω ∈ C) : (0:ℝ) < cnt C F ω := by
  exact_mod_cast cnt_pos h

lemma cntv_pos_of_mem_image {C : Finset ι} {F : ι → β} {x : β} (h : x ∈ C.image F) :
    0 < cntv C F x := by
  obtain ⟨ω, hω, rfl⟩ := mem_image.mp h
  exact cnt_pos hω

lemma cnt_le_card (C : Finset ι) (F : ι → β) (ω : ι) : cnt C F ω ≤ C.card :=
  card_filter_le _ _

lemma sum_cntv_smul {M : Type*} [AddCommMonoid M] (C : Finset ι) (F : ι → β) (S : Finset β)
    (hS : ∀ ω ∈ C, F ω ∈ S) (φ : β → M) :
    ∑ x ∈ S, cntv C F x • φ x = ∑ ω ∈ C, φ (F ω) := by
  rw [← sum_fiberwise_of_maps_to' hS φ]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_const]; rfl

lemma sum_cntv_mul (C : Finset ι) (F : ι → β) (S : Finset β)
    (hS : ∀ ω ∈ C, F ω ∈ S) (φ : β → ℝ) :
    ∑ x ∈ S, (cntv C F x : ℝ) * φ x = ∑ ω ∈ C, φ (F ω) := by
  rw [← sum_cntv_smul C F S hS φ]
  simp [nsmul_eq_mul]

lemma sum_cntv_mul_complex (C : Finset ι) (F : ι → β) (S : Finset β)
    (hS : ∀ ω ∈ C, F ω ∈ S) (φ : β → ℂ) :
    ∑ x ∈ S, ((cntv C F x : ℝ) : ℂ) * φ x = ∑ ω ∈ C, φ (F ω) := by
  rw [← sum_cntv_smul C F S hS φ]
  simp [nsmul_eq_mul]

lemma sum_cntv (C : Finset ι) (F : ι → β) (S : Finset β) (hS : ∀ ω ∈ C, F ω ∈ S) :
    ∑ x ∈ S, (cntv C F x : ℝ) = C.card := by
  have := sum_cntv_mul C F S hS (fun _ => 1)
  simpa using this

/-- Mean of a complex function under the uniform law on `C`. -/
def mean (C : Finset ι) (g : ι → ℂ) : ℂ := (∑ ω ∈ C, g ω) / (C.card : ℂ)

lemma mean_eq_sum_cntv (C : Finset ι) (F : ι → β) (S : Finset β)
    (hS : ∀ ω ∈ C, F ω ∈ S) (φ : β → ℂ) :
    mean C (fun ω => φ (F ω)) = ∑ x ∈ S, ((cntv C F x / C.card : ℝ) : ℂ) * φ x := by
  unfold mean
  rw [← sum_cntv_mul_complex C F S hS φ, Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  push_cast; ring

/-- Pinsker's inequality for the law of `F` under the uniform law on `C`, compared with a
reference law `r` on a finite set `S` containing the values of `F`. -/
lemma pinsker_pt (C : Finset ι) (hC : C.Nonempty) (F : ι → β) (S : Finset β)
    (hS : ∀ ω ∈ C, F ω ∈ S) (r : β → ℝ) (hr : ∀ x ∈ S, 0 < r x) (hr1 : ∑ x ∈ S, r x = 1)
    (f : β → ℂ) (hf : ∀ x ∈ S, ‖f x‖ ≤ 1) :
    (C.card : ℝ) * ‖mean C (fun ω => f (F ω)) - ∑ x ∈ S, (r x : ℂ) * f x‖ ^ 2 ≤
      2 * ∑ ω ∈ C, (Real.log (cnt C F ω) - Real.log C.card - Real.log (r (F ω))) := by
  have hn : (0:ℝ) < C.card := by exact_mod_cast card_pos.mpr hC
  have hp : ∀ x ∈ S, 0 ≤ (cntv C F x : ℝ) / C.card := fun x _ =>
    div_nonneg (Nat.cast_nonneg _) hn.le
  have hp1 : ∑ x ∈ S, (cntv C F x : ℝ) / C.card = 1 := by
    rw [← Finset.sum_div, sum_cntv C F S hS]; field_simp
  have hP := pinsker S (fun x => (cntv C F x : ℝ) / C.card) r hp hr hp1 hr1 f hf
  have e1 : ∑ x ∈ S, (((cntv C F x : ℝ) / C.card - r x : ℝ) : ℂ) * f x =
      mean C (fun ω => f (F ω)) - ∑ x ∈ S, (r x : ℂ) * f x := by
    rw [mean_eq_sum_cntv C F S hS f, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    push_cast; ring
  have e2 : ∑ x ∈ S, (cntv C F x : ℝ) / C.card * Real.log ((cntv C F x : ℝ) / C.card / r x) =
      (∑ ω ∈ C, (Real.log (cnt C F ω) - Real.log C.card - Real.log (r (F ω)))) / C.card := by
    have := sum_cntv_mul C F S hS
      (fun x => Real.log (cntv C F x) - Real.log C.card - Real.log (r x))
    simp only [cnt]
    rw [← this, Finset.sum_div]
    refine sum_congr rfl fun x hx => ?_
    rcases Nat.eq_zero_or_pos (cntv C F x) with h0 | h0
    · simp [h0]
    · have hc : (0:ℝ) < cntv C F x := by exact_mod_cast h0
      rw [Real.log_div (div_pos hc hn).ne' (hr x hx).ne', Real.log_div hc.ne' hn.ne']
      field_simp
  rw [e1, e2, mul_div_assoc'] at hP
  calc (C.card : ℝ) * ‖mean C (fun ω => f (F ω)) - ∑ x ∈ S, (r x : ℂ) * f x‖ ^ 2
      ≤ (C.card : ℝ) * (2 * (∑ ω ∈ C, (Real.log (cnt C F ω) - Real.log C.card
          - Real.log (r (F ω)))) / C.card) :=
        mul_le_mul_of_nonneg_left hP hn.le
    _ = _ := by field_simp

/-- Mutual information of `F` and `G` under the uniform law on `C`, times `|C|`. -/
def mi (C : Finset ι) (F : ι → β) (G : ι → γ) : ℝ :=
  ∑ ω ∈ C, (Real.log C.card + Real.log (cnt C (fun ω => (F ω, G ω)) ω)
    - Real.log (cnt C F ω) - Real.log (cnt C G ω))

/-- Pinsker's inequality for mutual information: a covariance of bounded test functions
forces mutual information. -/
lemma mi_ge (C : Finset ι) (F : ι → β) (G : ι → γ) (f1 : β → ℂ) (f2 : γ → ℂ)
    (h1 : ∀ x, ‖f1 x‖ ≤ 1) (h2 : ∀ y, ‖f2 y‖ ≤ 1) :
    (C.card : ℝ) * ‖mean C (fun ω => f1 (F ω) * f2 (G ω)) -
      mean C (fun ω => f1 (F ω)) * mean C (fun ω => f2 (G ω))‖ ^ 2 ≤ 2 * mi C F G := by
  rcases C.eq_empty_or_nonempty with hC | hC
  · subst hC; simp [mi]
  have hn : (0:ℝ) < C.card := by exact_mod_cast card_pos.mpr hC
  let S : Finset (β × γ) := C.image F ×ˢ C.image G
  have hS : ∀ ω ∈ C, (F ω, G ω) ∈ S := fun ω hω =>
    mem_product.mpr ⟨mem_image_of_mem F hω, mem_image_of_mem G hω⟩
  let r : β × γ → ℝ := fun xy => (cntv C F xy.1 / (C.card:ℝ)) * (cntv C G xy.2 / (C.card:ℝ))
  have hr : ∀ xy ∈ S, 0 < r xy := by
    intro xy hxy
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    have a := cntv_pos_of_mem_image hx
    have b := cntv_pos_of_mem_image hy
    have a' : (0:ℝ) < cntv C F xy.1 := by exact_mod_cast a
    have b' : (0:ℝ) < cntv C G xy.2 := by exact_mod_cast b
    positivity
  have hF1 : ∑ x ∈ C.image F, (cntv C F x / (C.card:ℝ)) = 1 := by
    rw [← Finset.sum_div, sum_cntv C F _ (fun ω hω => mem_image_of_mem F hω)]; field_simp
  have hG1 : ∑ y ∈ C.image G, (cntv C G y / (C.card:ℝ)) = 1 := by
    rw [← Finset.sum_div, sum_cntv C G _ (fun ω hω => mem_image_of_mem G hω)]; field_simp
  have hr1 : ∑ xy ∈ S, r xy = 1 := by
    simp only [S, r]
    rw [sum_product]
    dsimp only
    rw [← sum_mul_sum, hF1, hG1, one_mul]
  have hf : ∀ xy ∈ S, ‖f1 xy.1 * f2 xy.2‖ ≤ 1 := fun xy _ => by
    rw [norm_mul]
    calc ‖f1 xy.1‖ * ‖f2 xy.2‖ ≤ 1 * 1 :=
          mul_le_mul (h1 _) (h2 _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hP := pinsker_pt C hC (fun ω => (F ω, G ω)) S hS r hr hr1
    (fun xy => f1 xy.1 * f2 xy.2) hf
  have e1 : ∑ xy ∈ S, (r xy : ℂ) * (f1 xy.1 * f2 xy.2) =
      mean C (fun ω => f1 (F ω)) * mean C (fun ω => f2 (G ω)) := by
    rw [mean_eq_sum_cntv C F (C.image F) (fun ω hω => mem_image_of_mem F hω),
      mean_eq_sum_cntv C G (C.image G) (fun ω hω => mem_image_of_mem G hω)]
    simp only [S, r]
    rw [sum_product, sum_mul_sum]
    dsimp only
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    push_cast; ring
  rw [e1] at hP
  refine hP.trans (le_of_eq ?_)
  congr 1
  unfold mi
  refine sum_congr rfl fun ω hω => ?_
  simp only [r]
  have a : (0:ℝ) < cnt C F ω := cnt_pos_real hω
  have b : (0:ℝ) < cnt C G ω := cnt_pos_real hω
  have e : (cntv C F (F ω) : ℝ) = cnt C F ω := rfl
  have e' : (cntv C G (G ω) : ℝ) = cnt C G ω := rfl
  rw [e, e', Real.log_mul (div_pos a hn).ne' (div_pos b hn).ne', Real.log_div a.ne' hn.ne',
    Real.log_div b.ne' hn.ne']
  ring

lemma mi_nonneg (C : Finset ι) (F : ι → β) (G : ι → γ) : 0 ≤ mi C F G := by
  have := mi_ge C F G (fun _ => 0) (fun _ => 0) (by simp) (by simp)
  have h0 : (0:ℝ) ≤ (C.card : ℝ) * ‖mean C (fun ω => (0:ℂ) * 0) -
      mean C (fun ω => (0:ℂ)) * mean C (fun ω => (0:ℂ))‖ ^ 2 := by positivity
  linarith

/-- Gibbs' inequality in pointwise form. -/
lemma gibbs (C : Finset ι) (q : ι → ℝ) (hq : ∀ ω ∈ C, 0 < q ω) (hs : ∑ ω ∈ C, q ω ≤ 1) :
    ∑ ω ∈ C, Real.log (C.card * q ω) ≤ 0 := by
  rcases C.eq_empty_or_nonempty with hC | hC
  · subst hC; simp
  have hn : (0:ℝ) < C.card := by exact_mod_cast card_pos.mpr hC
  calc ∑ ω ∈ C, Real.log (C.card * q ω) ≤ ∑ ω ∈ C, ((C.card : ℝ) * q ω - 1) :=
        sum_le_sum fun ω hω => Real.log_le_sub_one_of_pos (mul_pos hn (hq ω hω))
    _ = C.card * ∑ ω ∈ C, q ω - C.card := by rw [sum_sub_distrib, mul_sum]; simp
    _ ≤ 0 := by nlinarith

/-- Entropy is at most the logarithm of the number of possible values. -/
lemma ent_le (C : Finset ι) (F : ι → β) (S : Finset β) (hS : ∀ ω ∈ C, F ω ∈ S) :
    ∑ ω ∈ C, (Real.log C.card - Real.log (cnt C F ω)) ≤ C.card * Real.log S.card := by
  rcases C.eq_empty_or_nonempty with hC | hC
  · subst hC; simp
  have hn : (0:ℝ) < C.card := by exact_mod_cast card_pos.mpr hC
  obtain ⟨ω0, hω0⟩ := hC
  have hK : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr ⟨F ω0, hS ω0 hω0⟩
  let q : ι → ℝ := fun ω => 1 / ((S.card:ℝ) * cnt C F ω)
  have hq : ∀ ω ∈ C, 0 < q ω := fun ω hω => by
    have := cnt_pos_real (F := F) hω; positivity
  have hs : ∑ ω ∈ C, q ω ≤ 1 := by
    have := sum_cntv_mul C F S hS (fun x => 1 / ((S.card:ℝ) * cntv C F x))
    simp only [q, cnt]
    rw [← this]
    calc ∑ x ∈ S, (cntv C F x : ℝ) * (1 / ((S.card:ℝ) * cntv C F x)) ≤ ∑ x ∈ S, 1 / (S.card:ℝ) := by
          refine sum_le_sum fun x _ => ?_
          rcases Nat.eq_zero_or_pos (cntv C F x) with h0 | h0
          · simp [h0]
          · have hc : (0:ℝ) < cntv C F x := by exact_mod_cast h0
            apply le_of_eq; field_simp
      _ = 1 := by rw [sum_const, nsmul_eq_mul]; field_simp
  have hg := gibbs C q hq hs
  have e : ∀ ω ∈ C, Real.log (C.card * q ω) =
      Real.log C.card - Real.log (S.card:ℝ) - Real.log (cnt C F ω) := fun ω hω => by
    have := cnt_pos_real (F := F) hω
    simp only [q]
    rw [mul_one_div, Real.log_div hn.ne' (by positivity), Real.log_mul hK.ne' this.ne']
    ring
  rw [sum_congr rfl e] at hg
  have : ∑ ω ∈ C, (Real.log C.card - Real.log (S.card:ℝ) - Real.log (cnt C F ω)) =
      ∑ ω ∈ C, (Real.log C.card - Real.log (cnt C F ω)) - C.card * Real.log (S.card:ℝ) := by
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
  linarith

/-- Subadditivity of entropy over the coordinates of a vector-valued function. -/
lemma subadd {d : ℕ} {R : Type*} [DecidableEq R] (C : Finset ι) (Y : ι → (Fin d → R)) :
    ∑ ω ∈ C, (∑ j, Real.log (cnt C (fun ω => Y ω j) ω) - Real.log (cnt C Y ω)
      - ((d:ℝ) - 1) * Real.log C.card) ≤ 0 := by
  rcases C.eq_empty_or_nonempty with hC | hC
  · subst hC; simp
  have hn : (0:ℝ) < C.card := by exact_mod_cast card_pos.mpr hC
  let q : ι → ℝ := fun ω =>
    (∏ j, (cnt C (fun ω => Y ω j) ω : ℝ) / C.card) / cnt C Y ω
  have hq : ∀ ω ∈ C, 0 < q ω := fun ω hω => by
    have h1 : ∀ j, (0:ℝ) < cnt C (fun ω => Y ω j) ω := fun j => cnt_pos_real hω
    have h2 : (0:ℝ) < cnt C Y ω := cnt_pos_real hω
    exact div_pos (prod_pos fun j _ => div_pos (h1 j) hn) h2
  have hs : ∑ ω ∈ C, q ω ≤ 1 := by
    have hS : ∀ ω ∈ C, Y ω ∈ C.image Y := fun ω hω => mem_image_of_mem Y hω
    have := sum_cntv_mul C Y (C.image Y) hS
      (fun y => (∏ j, (cntv C (fun ω => Y ω j) (y j) : ℝ) / C.card) / cntv C Y y)
    simp only [q, cnt]
    rw [← this]
    calc ∑ y ∈ C.image Y, (cntv C Y y : ℝ) *
          ((∏ j, (cntv C (fun ω => Y ω j) (y j) : ℝ) / C.card) / cntv C Y y)
        = ∑ y ∈ C.image Y, ∏ j, (cntv C (fun ω => Y ω j) (y j) : ℝ) / C.card := by
          refine sum_congr rfl fun y hy => ?_
          have : (0:ℝ) < cntv C Y y := by exact_mod_cast cntv_pos_of_mem_image hy
          field_simp
      _ ≤ ∑ y ∈ Fintype.piFinset (fun j => C.image (fun ω => Y ω j)),
            ∏ j, (cntv C (fun ω => Y ω j) (y j) : ℝ) / C.card := by
          refine sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro y hy
            obtain ⟨ω, hω, rfl⟩ := mem_image.mp hy
            exact Fintype.mem_piFinset.mpr fun j => mem_image_of_mem (fun ω => Y ω j) hω
          · intro y _ _
            exact prod_nonneg fun j _ => div_nonneg (Nat.cast_nonneg _) hn.le
      _ = ∏ j, ∑ v ∈ C.image (fun ω => Y ω j), (cntv C (fun ω => Y ω j) v : ℝ) / C.card := by
          rw [prod_univ_sum]
      _ = 1 := by
          refine prod_eq_one fun j _ => ?_
          rw [← Finset.sum_div, sum_cntv C _ _ (fun ω hω => mem_image_of_mem _ hω)]
          field_simp
  have hg := gibbs C q hq hs
  refine le_trans (le_of_eq (sum_congr rfl fun ω hω => ?_)) hg
  have h1 : ∀ j, (0:ℝ) < cnt C (fun ω => Y ω j) ω := fun j => cnt_pos_real hω
  have h2 : (0:ℝ) < cnt C Y ω := cnt_pos_real hω
  simp only [q]
  have hP : (0:ℝ) < ∏ j, (cnt C (fun ω => Y ω j) ω : ℝ) / C.card :=
    prod_pos fun j _ => div_pos (h1 j) hn
  rw [mul_div_assoc', Real.log_div (mul_pos hn hP).ne' h2.ne', Real.log_mul hn.ne' hP.ne',
    Real.log_prod (fun j _ => (div_pos (h1 j) hn).ne')]
  simp only [Real.log_div (h1 _).ne' hn.ne', sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Covariance of two complex functions under the uniform law on `C`. -/
def covar (C : Finset ι) (g h : ι → ℂ) : ℂ := mean C (fun ω => g ω * h ω) - mean C g * mean C h

lemma covar_eq (C : Finset ι) (F : ι → β) (ψ : β → ℂ) (h : ι → ℂ) :
    covar C (fun ω => ψ (F ω)) h = (∑ x ∈ C.image F, ψ x *
      ∑ ω ∈ C.filter (fun ω => F ω = x), (h ω - mean C h)) / (C.card : ℂ) := by
  have e1 : ∑ x ∈ C.image F, ψ x * ∑ ω ∈ C.filter (fun ω => F ω = x), (h ω - mean C h) =
      ∑ ω ∈ C, ψ (F ω) * (h ω - mean C h) := by
    rw [← sum_fiberwise_of_maps_to (fun ω hω => mem_image_of_mem F hω)]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun ω hω => ?_
    rw [(mem_filter.mp hω).2]
  rw [e1]
  unfold covar mean
  dsimp only
  have e2 : ∑ ω ∈ C, ψ (F ω) * (h ω - (∑ ω ∈ C, h ω) / (C.card : ℂ)) =
      ∑ ω ∈ C, ψ (F ω) * h ω - (∑ ω ∈ C, ψ (F ω)) * ((∑ ω ∈ C, h ω) / (C.card : ℂ)) := by
    simp only [mul_sub, sum_sub_distrib, sum_mul]
  rw [e2]
  ring

/-- The `±1` value of a bit. -/
def sgn (b : Bool) : ℂ := if b then 1 else -1

lemma norm_sgn (b : Bool) : ‖sgn b‖ ≤ 1 := by cases b <;> simp [sgn]

/-- Choosing a bit: a covariance with a function of `F` bounded by one is at most twice the
covariance with some `±1`-valued function of `F`. -/
lemma sign_select (C : Finset ι) (F : ι → β) (φ : β → ℂ) (hφ : ∀ x, ‖φ x‖ ≤ 1) (h : ι → ℂ) :
    ∃ β' : β → Bool, ‖covar C (fun ω => φ (F ω)) h‖ ≤
      2 * ‖covar C (fun ω => sgn (β' (F ω))) h‖ := by
  set G : β → ℂ := fun x => ∑ ω ∈ C.filter (fun ω => F ω = x), (h ω - mean C h) with hG
  have hn : (0:ℝ) ≤ C.card := Nat.cast_nonneg _
  have hφb : ‖covar C (fun ω => φ (F ω)) h‖ ≤
      (∑ x ∈ C.image F, (|(G x).re| + |(G x).im|)) / C.card := by
    rw [covar_eq, norm_div, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ?_ hn
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
    rw [norm_mul]
    calc ‖φ x‖ * ‖G x‖ ≤ 1 * ‖G x‖ := mul_le_mul_of_nonneg_right (hφ x) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact Complex.norm_le_abs_re_add_abs_im _
  rcases le_total (∑ x ∈ C.image F, |(G x).im|) (∑ x ∈ C.image F, |(G x).re|) with hc | hc
  · refine ⟨fun x => decide (0 ≤ (G x).re), ?_⟩
    have hre : (∑ x ∈ C.image F, sgn (decide (0 ≤ (G x).re)) * G x).re =
        ∑ x ∈ C.image F, |(G x).re| := by
      rw [Complex.re_sum]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : 0 ≤ (G x).re
      · simp [sgn, hx, abs_of_nonneg hx]
      · simp [sgn, hx, abs_of_neg (lt_of_not_ge hx)]
    have : (∑ x ∈ C.image F, |(G x).re|) / C.card ≤
        ‖covar C (fun ω => sgn (decide (0 ≤ (G (F ω)).re))) h‖ := by
      rw [covar_eq (ψ := fun x => sgn (decide (0 ≤ (G x).re))), norm_div, Complex.norm_natCast]
      refine div_le_div_of_nonneg_right ?_ hn
      rw [← hre]
      exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have h2 : (∑ x ∈ C.image F, (|(G x).re| + |(G x).im|)) / C.card ≤
        2 * ((∑ x ∈ C.image F, |(G x).re|) / C.card) := by
      rw [sum_add_distrib, mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) hn
    linarith
  · refine ⟨fun x => decide (0 ≤ (G x).im), ?_⟩
    have him : (∑ x ∈ C.image F, sgn (decide (0 ≤ (G x).im)) * G x).im =
        ∑ x ∈ C.image F, |(G x).im| := by
      rw [Complex.im_sum]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : 0 ≤ (G x).im
      · simp [sgn, hx, abs_of_nonneg hx]
      · simp [sgn, hx, abs_of_neg (lt_of_not_ge hx)]
    have : (∑ x ∈ C.image F, |(G x).im|) / C.card ≤
        ‖covar C (fun ω => sgn (decide (0 ≤ (G (F ω)).im))) h‖ := by
      rw [covar_eq (ψ := fun x => sgn (decide (0 ≤ (G x).im))), norm_div, Complex.norm_natCast]
      refine div_le_div_of_nonneg_right ?_ hn
      rw [← him]
      exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    have h2 : (∑ x ∈ C.image F, (|(G x).re| + |(G x).im|)) / C.card ≤
        2 * ((∑ x ∈ C.image F, |(G x).im|) / C.card) := by
      rw [sum_add_distrib, mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) hn
    linarith

end Counting

/-! ## 3. Triples, total correlation and revealing one bit -/

section Triples

variable {α : Type*}

/-- The three vertices of a triple. -/
def proj : Fin 3 → α × α × α → α
  | ⟨0, _⟩ => fun ω => ω.1
  | ⟨1, _⟩ => fun ω => ω.2.1
  | ⟨2, _⟩ => fun ω => ω.2.2

@[simp] lemma proj_zero (ω : α × α × α) : proj 0 ω = ω.1 := rfl
@[simp] lemma proj_one (ω : α × α × α) : proj 1 ω = ω.2.1 := rfl
@[simp] lemma proj_two (ω : α × α × α) : proj 2 ω = ω.2.2 := rfl

variable [DecidableEq α]

/-- Total correlation of the three vertices under the uniform law on a cell `C`, times `|C|`
(the joint entropy is `log |C|` because the triple determines the point). -/
def tc (C : Finset (α × α × α)) : ℝ :=
  ∑ ω ∈ C, (2 * Real.log C.card - ∑ ℓ : Fin 3, Real.log (cnt C (proj ℓ) ω))

lemma cnt_triple {C : Finset (α × α × α)} {ω : α × α × α} (hω : ω ∈ C) :
    cnt C (fun ω => ((proj 0 ω, proj 1 ω), proj 2 ω)) ω = 1 := by
  apply le_antisymm _ (cnt_pos hω)
  unfold cnt cntv
  refine card_le_one.mpr fun a ha b hb => ?_
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  rw [← hb'] at ha'
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [proj_zero, proj_one, proj_two, Prod.mk.injEq] at ha'
  obtain ⟨⟨h1, h2⟩, h3⟩ := ha'
  rw [h1, h2, h3]

lemma tc_eq (C : Finset (α × α × α)) :
    tc C = mi C (proj 0) (proj 1) + mi C (fun ω => (proj 0 ω, proj 1 ω)) (proj 2) := by
  unfold tc mi
  rw [← sum_add_distrib]
  refine sum_congr rfl fun ω hω => ?_
  rw [cnt_triple hω, Fin.sum_univ_three]
  simp only [Nat.cast_one, Real.log_one]
  ring

lemma tc_nonneg (C : Finset (α × α × α)) : 0 ≤ tc C := by
  rw [tc_eq]
  exact add_nonneg (mi_nonneg _ _ _) (mi_nonneg _ _ _)

/-- The total correlation conditioned on a labelling `Z`, summed over all points. -/
def Phi {κ : Type*} [DecidableEq κ] (C : Finset (α × α × α)) (Z : α × α × α → κ) : ℝ :=
  ∑ ω ∈ C, (2 * Real.log (cnt C Z ω) -
    ∑ ℓ : Fin 3, Real.log (cnt C (fun ω => (Z ω, proj ℓ ω)) ω))

lemma cnt_restrict {ι β γ κ : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq κ]
    {F : ι → β} {Z : ι → κ} {G : ι → γ} (C : Finset ι) (ω : ι)
    (h : ∀ ω' ∈ C, (F ω' = F ω ↔ Z ω' = Z ω ∧ G ω' = G ω)) :
    cnt C F ω = cnt (C.filter (fun ω' => Z ω' = Z ω)) G ω := by
  unfold cnt cntv
  rw [filter_filter]
  exact congrArg card (filter_congr h)

lemma Phi_eq_sum {κ : Type*} [DecidableEq κ] (C : Finset (α × α × α)) (Z : α × α × α → κ)
    (U : Finset κ) (hU : ∀ ω ∈ C, Z ω ∈ U) :
    Phi C Z = ∑ z ∈ U, tc (C.filter (fun ω => Z ω = z)) := by
  unfold Phi
  rw [← sum_fiberwise_of_maps_to hU]
  refine sum_congr rfl fun z _ => ?_
  unfold tc
  refine sum_congr rfl fun ω hω => ?_
  have hz := (mem_filter.mp hω).2
  have e0 : cnt C Z ω = (C.filter (fun ω => Z ω = z)).card := by
    unfold cnt cntv; rw [hz]
  have e1 : ∀ ℓ, cnt C (fun ω => (Z ω, proj ℓ ω)) ω =
      cnt (C.filter (fun ω => Z ω = z)) (proj ℓ) ω := by
    intro ℓ
    rw [cnt_restrict (Z := Z) (G := proj ℓ) C ω (fun ω' _ => by rw [Prod.mk.injEq]), hz]
  simp only [e0, e1]

lemma drop_eq (C : Finset (α × α × α)) (B : α × α × α → Bool) :
    tc C - Phi C B = ∑ ℓ : Fin 3, mi C B (proj ℓ) - mi C B B := by
  have hBB : ∀ ω, cnt C (fun ω => (B ω, B ω)) ω = cnt C B ω := by
    intro ω; unfold cnt cntv
    exact congrArg card (filter_congr fun x _ => by simp)
  unfold tc Phi mi
  rw [← sum_sub_distrib, sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rw [hBB, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  ring

lemma mi_fun_self (C : Finset (α × α × α)) (β' : α → Bool) (s : Fin 3) :
    mi C (fun ω => β' (proj s ω)) (proj s) =
      mi C (fun ω => β' (proj s ω)) (fun ω => β' (proj s ω)) := by
  unfold mi
  refine sum_congr rfl fun ω _ => ?_
  have e1 : cnt C (fun ω => (β' (proj s ω), proj s ω)) ω = cnt C (proj s) ω := by
    unfold cnt cntv
    exact congrArg card (filter_congr fun x _ => by
      simp only [Prod.mk.injEq]
      constructor
      · exact fun h => h.2
      · intro h; rw [h]; exact ⟨rfl, rfl⟩)
  have e2 : cnt C (fun ω => (β' (proj s ω), β' (proj s ω))) ω =
      cnt C (fun ω => β' (proj s ω)) ω := by
    unfold cnt cntv
    exact congrArg card (filter_congr fun x _ => by simp)
  rw [e1, e2]
  ring

/-- Revealing a bit that is a function of vertex `s` lowers the conditional total correlation
by at least the information the bit carries about another vertex `t`. -/
lemma drop_ge (C : Finset (α × α × α)) (β' : α → Bool) {s t : Fin 3} (hst : s ≠ t) :
    mi C (fun ω => β' (proj s ω)) (proj t) ≤ tc C - Phi C (fun ω => β' (proj s ω)) := by
  rw [drop_eq, ← mi_fun_self]
  have h := sum_le_sum_of_subset_of_nonneg (subset_univ ({s, t} : Finset (Fin 3)))
    (fun ℓ _ _ => mi_nonneg C (fun ω => β' (proj s ω)) (proj ℓ))
  rw [sum_pair hst] at h
  linarith

/-- Existence of a good bit (Section 2.1 of the proof). -/
lemma bit_exists (C : Finset (α × α × α)) (s t : Fin 3) (v w : α → ℂ)
    (hv : ∀ x, ‖v x‖ ≤ 1) (hw : ∀ x, ‖w x‖ ≤ 1) :
    ∃ β' : α → Bool, (C.card : ℝ) *
      ‖covar C (fun ω => v (proj s ω)) (fun ω => w (proj t ω))‖ ^ 2 ≤
        8 * mi C (fun ω => β' (proj s ω)) (proj t) := by
  obtain ⟨β', hβ⟩ := sign_select C (proj s) v hv (fun ω => w (proj t ω))
  refine ⟨β', ?_⟩
  have hm := mi_ge C (fun ω => β' (proj s ω)) (proj t) sgn w norm_sgn hw
  have hn : (0:ℝ) ≤ C.card := Nat.cast_nonneg _
  have h0 := norm_nonneg (covar C (fun ω => v (proj s ω)) (fun ω => w (proj t ω)))
  have hsq : ‖covar C (fun ω => v (proj s ω)) (fun ω => w (proj t ω))‖ ^ 2 ≤
      4 * ‖covar C (fun ω => sgn (β' (proj s ω))) (fun ω => w (proj t ω))‖ ^ 2 := by
    nlinarith
  unfold covar at hsq ⊢
  calc (C.card : ℝ) * ‖mean C (fun ω => v (proj s ω) * w (proj t ω)) -
        mean C (fun ω => v (proj s ω)) * mean C (fun ω => w (proj t ω))‖ ^ 2
      ≤ (C.card : ℝ) * (4 * ‖mean C (fun ω => sgn (β' (proj s ω)) * w (proj t ω)) -
        mean C (fun ω => sgn (β' (proj s ω))) * mean C (fun ω => w (proj t ω))‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hn
    _ ≤ 8 * mi C (fun ω => β' (proj s ω)) (proj t) := by linarith

/-- Refining a labelling by one bit per cell. -/
lemma Phi_refine (Ω : Finset (α × α × α)) (Z : α × α × α → List Bool)
    (g : List Bool → α × α × α → Bool) :
    Phi Ω (fun ω => g (Z ω) ω :: Z ω) =
      ∑ z ∈ Ω.image Z, Phi (Ω.filter (fun ω => Z ω = z)) (g z) := by
  unfold Phi
  rw [← sum_fiberwise_of_maps_to (fun ω hω => mem_image_of_mem Z hω)]
  refine sum_congr rfl fun z _ => sum_congr rfl fun ω hω => ?_
  have hz := (mem_filter.mp hω).2
  have e0 : cnt Ω (fun ω => g (Z ω) ω :: Z ω) ω = cnt (Ω.filter (fun ω => Z ω = z)) (g z) ω := by
    rw [cnt_restrict (Z := Z) (G := g (Z ω)) Ω ω, hz]
    intro ω' _
    simp only [List.cons.injEq]
    constructor
    · rintro ⟨h1, h2⟩; rw [h2] at h1; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; rw [h1]; exact ⟨h2, rfl⟩
  have e1 : ∀ ℓ, cnt Ω (fun ω => (g (Z ω) ω :: Z ω, proj ℓ ω)) ω =
      cnt (Ω.filter (fun ω => Z ω = z)) (fun ω => (g z ω, proj ℓ ω)) ω := by
    intro ℓ
    rw [cnt_restrict (Z := Z) (G := fun ω' => (g (Z ω) ω', proj ℓ ω')) Ω ω, hz]
    intro ω' _
    simp only [List.cons.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [h2] at h1; exact ⟨h2, h1, h3⟩
    · rintro ⟨h1, h2, h3⟩; rw [h1]; exact ⟨⟨h2, rfl⟩, h3⟩
  simp only [e0, e1]

omit [DecidableEq α] in
lemma card_image_refine (Ω : Finset (α × α × α)) (Z : α × α × α → List Bool)
    (g : List Bool → α × α × α → Bool) :
    (Ω.image (fun ω => g (Z ω) ω :: Z ω)).card ≤ 2 * (Ω.image Z).card := by
  have hsub : Ω.image (fun ω => g (Z ω) ω :: Z ω) ⊆
      ((univ : Finset Bool) ×ˢ Ω.image Z).image (fun p => p.1 :: p.2) := by
    intro l hl
    obtain ⟨ω, hω, rfl⟩ := mem_image.mp hl
    exact mem_image.mpr ⟨(g (Z ω) ω, Z ω), mem_product.mpr ⟨mem_univ _,
      mem_image_of_mem Z hω⟩, rfl⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ((univ : Finset Bool) ×ˢ Ω.image Z).card := card_image_le
    _ = 2 * (Ω.image Z).card := by rw [card_product]; rfl

lemma Phi_nonneg {κ : Type*} [DecidableEq κ] (Ω : Finset (α × α × α)) (Z : α × α × α → κ) :
    0 ≤ Phi Ω Z := by
  rw [Phi_eq_sum Ω Z (Ω.image Z) (fun ω hω => mem_image_of_mem Z hω)]
  exact sum_nonneg fun z _ => tc_nonneg _

end Triples

/-! ## 4. The phase obstruction and the character sum -/

/-- The three cyclic ordered pairs of vertices of a triangle. -/
def edges : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2), (2, 0)}

lemma edges_card : edges.card = 3 := by decide

lemma phase_aux (x1 x2 x3 t1 t2 t3 : ℝ) (hx : x1 * x2 * x3 < 0) (h1 : |t1| < 1) (h2 : |t2| < 1)
    (hre : 0 ≤ x1 * x2 * x3 * (1 - (t1 * t2 + t1 * t3 + t2 * t3)))
    (him : x1 * x2 * x3 * (t1 + t2 + t3 - t1 * t2 * t3) = 0) : False := by
  have hs2 : 1 - (t1 * t2 + t1 * t3 + t2 * t3) ≤ 0 := by
    by_contra h; push Not at h; nlinarith
  have hs1 : t1 + t2 + t3 - t1 * t2 * t3 = 0 := by
    rcases mul_eq_zero.mp him with h | h
    · exact absurd h (ne_of_lt hx)
    · exact h
  have hP : |t1 * t2| < 1 := by
    rw [abs_mul]
    calc |t1| * |t2| ≤ |t1| * 1 := mul_le_mul_of_nonneg_left h2.le (abs_nonneg _)
      _ < 1 := by linarith
  have hP' : t1 * t2 < 1 := lt_of_abs_lt hP
  have key : (1 - t1 * t2) * ((t1 * t2 + t1 * t3 + t2 * t3) - 1) =
      -(1 - t1 * t2) ^ 2 - (t1 + t2) ^ 2 + (t1 + t2) * (t1 + t2 + t3 - t1 * t2 * t3) := by ring
  rw [hs1, mul_zero, add_zero] at key
  have hpos : 0 < 1 - t1 * t2 := by linarith
  have : 0 ≤ (1 - t1 * t2) * ((t1 * t2 + t1 * t3 + t2 * t3) - 1) :=
    mul_nonneg hpos.le (by linarith)
  nlinarith [sq_nonneg (t1 + t2)]

lemma re_im_bounds {u : ℂ} {a : ℝ} (h : ‖u + a‖ < a / 2) : u.re < -(a / 2) ∧ |u.im| < a / 2 := by
  have h1 := (Complex.abs_re_le_norm (u + a)).trans_lt h
  have h2 := (Complex.abs_im_le_norm (u + a)).trans_lt h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
    add_zero] at h1 h2
  exact ⟨by linarith [neg_abs_le (u.re + a), le_abs_self (u.re + a)], h2⟩

/-- **Phase obstruction** (4): for three complex numbers and `a > 0`, some cyclic pair has
`|z_s * conj z_t + a| ≥ a/2`. -/
lemma phase (z : Fin 3 → ℂ) {a : ℝ} (ha : 0 < a) :
    ∃ e ∈ edges, a / 2 ≤ ‖z e.1 * (starRingEnd ℂ) (z e.2) + a‖ := by
  by_contra hcon
  push Not at hcon
  set u1 := z 0 * (starRingEnd ℂ) (z 1)
  set u2 := z 1 * (starRingEnd ℂ) (z 2)
  set u3 := z 2 * (starRingEnd ℂ) (z 0)
  obtain ⟨r1, i1⟩ := re_im_bounds (hcon (0, 1) (by decide))
  obtain ⟨r2, i2⟩ := re_im_bounds (hcon (1, 2) (by decide))
  obtain ⟨r3, i3⟩ := re_im_bounds (hcon (2, 0) (by decide))
  have i1' : |u1.im| < a / 2 := i1
  have i2' : |u2.im| < a / 2 := i2
  have hprod : u1 * u2 * u3 = ((Complex.normSq (z 0) * Complex.normSq (z 1) *
      Complex.normSq (z 2) : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj]
    ring
  have hre : 0 ≤ (u1 * u2 * u3).re := by
    rw [hprod, Complex.ofReal_re]
    exact mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (Complex.normSq_nonneg _)
  have him : (u1 * u2 * u3).im = 0 := by rw [hprod, Complex.ofReal_im]
  set x1 := u1.re; set x2 := u2.re; set x3 := u3.re
  have hx1 : x1 ≠ 0 := by linarith
  have hx2 : x2 ≠ 0 := by linarith
  have hx3 : x3 ≠ 0 := by linarith
  have ht : ∀ {x y : ℝ}, x < -(a / 2) → |y| < a / 2 → |y / x| < 1 := by
    intro x y hx hy
    have hxpos : 0 < -x := by linarith
    rw [abs_div, abs_of_neg (by linarith : x < 0), div_lt_one hxpos]
    linarith
  have ey1 : u1.im = (u1.im / x1) * x1 := by field_simp
  have ey2 : u2.im = (u2.im / x2) * x2 := by field_simp
  have ey3 : u3.im = (u3.im / x3) * x3 := by field_simp
  have hre' : (u1 * u2 * u3).re = x1 * x2 * x3 * (1 - ((u1.im / x1) * (u2.im / x2) +
      (u1.im / x1) * (u3.im / x3) + (u2.im / x2) * (u3.im / x3))) := by
    simp only [Complex.mul_re, Complex.mul_im]
    rw [ey1, ey2, ey3]; field_simp; ring
  have him' : (u1 * u2 * u3).im = x1 * x2 * x3 * ((u1.im / x1) + (u2.im / x2) + (u3.im / x3)
      - (u1.im / x1) * (u2.im / x2) * (u3.im / x3)) := by
    simp only [Complex.mul_re, Complex.mul_im]
    rw [ey1, ey2, ey3]; field_simp; ring
  have hx : x1 * x2 * x3 < 0 := by
    have : 0 < x1 * x2 := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    exact mul_neg_of_pos_of_neg this (by linarith)
  exact phase_aux x1 x2 x3 _ _ _ hx (ht r1 i1') (ht r2 i2') (hre' ▸ hre) (him' ▸ him)

/-- The frequency `θ = 3π/(2N+1)`. -/
def theta (N : ℕ) : ℝ := 3 * π / (2 * N + 1)

/-- The character `y ↦ exp(iθy)`. -/
def chr (N : ℕ) (y : ℝ) : ℂ := Complex.exp ((theta N * y : ℝ) * Complex.I)

lemma norm_chr (N : ℕ) (y : ℝ) : ‖chr N y‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma chr_sub (N : ℕ) (x y : ℝ) : chr N (x - y) = chr N x * (starRingEnd ℂ) (chr N y) := by
  unfold chr
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-- The one-dimensional box `B_N = {-N, …, N}` as a set of reals. -/
def SN (N : ℕ) : Finset ℝ := (range (2 * N + 1)).image (fun k : ℕ => (k : ℝ) - N)

lemma SN_card (N : ℕ) : (SN N).card = 2 * N + 1 := by
  unfold SN
  rw [card_image_of_injective _ (fun a b h => by simpa using h), card_range]

/-- The positive constant `a_N` with `E_{B_N} chr = -a_N`. -/
def aN (N : ℕ) : ℝ := 1 / ((2 * N + 1) * Real.sin (theta N / 2))

lemma exp_sub_exp_neg (x : ℝ) : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I)
    = 2 * Complex.I * (Real.sin x : ℂ) := by
  have e : -(x : ℂ) = ((-x : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

lemma theta_half_pos (N : ℕ) : 0 < theta N / 2 := by
  unfold theta; positivity

lemma sin_theta_half_pos (N : ℕ) (hN : 1 ≤ N) : 0 < Real.sin (theta N / 2) := by
  apply Real.sin_pos_of_pos_of_lt_pi (theta_half_pos N)
  unfold theta
  rw [div_div, div_lt_iff₀ (by positivity)]
  have : (1:ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [Real.pi_pos]

/-- The explicit character sum (5). -/
lemma char_sum (N : ℕ) :
    (∑ k ∈ range (2 * N + 1), chr N ((k : ℝ) - N)) * (Real.sin (theta N / 2) : ℂ) = -1 := by
  set c := theta N / 2 with hc
  have hstep : ∀ k : ℕ, chr N ((k : ℝ) - N) * (2 * Complex.I * (Real.sin c : ℂ)) =
      Complex.exp (((theta N * (((k + 1 : ℕ) : ℝ) - N) - c : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((theta N * ((k : ℝ) - N) - c : ℝ) : ℂ) * Complex.I) := by
    intro k
    rw [← exp_sub_exp_neg, chr, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    · rw [hc]; push_cast; ring
    · rw [hc]; push_cast; ring
  have htel := Finset.sum_range_sub
    (fun k : ℕ => Complex.exp (((theta N * ((k : ℝ) - N) - c : ℝ) : ℂ) * Complex.I)) (2 * N + 1)
  rw [← sum_congr rfl (fun k _ => hstep k), ← sum_mul] at htel
  have e1 : theta N * (((2 * N + 1 : ℕ) : ℝ) - N) - c = 3 * π / 2 := by
    rw [hc]; unfold theta; push_cast; field_simp; ring
  have e2 : theta N * (((0 : ℕ) : ℝ) - N) - c = -(3 * π / 2) := by
    rw [hc]; unfold theta; push_cast; field_simp; ring
  rw [e1, e2] at htel
  have e3 : ((-(3 * π / 2) : ℝ) : ℂ) = -((3 * π / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e3, exp_sub_exp_neg] at htel
  have hs : Real.sin (3 * π / 2) = -1 := by
    have : 3 * π / 2 = π / 2 + π := by ring
    rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [hs] at htel
  have hI : (2 * Complex.I) ≠ 0 := by simp
  have : (∑ k ∈ range (2 * N + 1), chr N ((k : ℝ) - N)) * (Real.sin c : ℂ) * (2 * Complex.I) =
      -1 * (2 * Complex.I) := by
    calc _ = (∑ i ∈ range (2 * N + 1), chr N (↑i - ↑N)) * (2 * Complex.I * ↑(Real.sin c)) := by
          ring
      _ = _ := by rw [htel]; push_cast; ring
  exact mul_right_cancel₀ hI this

/-- The mean of the character over `B_N` is `-a_N`. -/
lemma char_mean (N : ℕ) (hN : 1 ≤ N) :
    ∑ y ∈ SN N, (((1 : ℝ) / (2 * N + 1) : ℝ) : ℂ) * chr N y = -(aN N : ℂ) := by
  unfold SN
  rw [sum_image (fun a _ b _ h => by simpa using h), ← mul_sum]
  have hs := char_sum N
  have hsin := sin_theta_half_pos N hN
  have hsin' : (Real.sin (theta N / 2) : ℂ) ≠ 0 := by exact_mod_cast hsin.ne'
  have hM : ((2 * N + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0:ℝ) < 2 * N + 1).ne'
  unfold aN
  have e : (∑ k ∈ range (2 * N + 1), chr N ((k : ℝ) - N)) = -1 / (Real.sin (theta N / 2) : ℂ) := by
    rw [eq_div_iff hsin', hs]
  rw [e]
  push_cast
  field_simp

lemma aN_ge (N : ℕ) (hN : 1 ≤ N) : (1 : ℝ) / 5 ≤ aN N := by
  unfold aN
  have hsin := sin_theta_half_pos N hN
  have hle := Real.sin_le (theta_half_pos N).le
  have hM : (0:ℝ) < 2 * N + 1 := by positivity
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have : (2 * N + 1 : ℝ) * (theta N / 2) = 3 * π / 2 := by
    unfold theta; field_simp
  have hpi := Real.pi_lt_d2
  nlinarith [mul_le_mul_of_nonneg_left hle hM.le]

/-! ## 5. The entropy-increment argument -/

section Entropy

variable {d : ℕ}

/-- Points of `ℝ^d`. -/
abbrev Pt (d : ℕ) := Fin d → ℝ

/-- Ordered triples of points. -/
abbrev Tri (d : ℕ) := Pt d × Pt d × Pt d

/-- The cell of a labelling. -/
def cell (Ω : Finset (Tri d)) (Z : Tri d → List Bool) (z : List Bool) : Finset (Tri d) :=
  Ω.filter (fun ω => Z ω = z)

/-- The covariance `b` for coordinate `j` and the ordered pair `e` in a cell. -/
def covj (N : ℕ) (C : Finset (Tri d)) (j : Fin d) (e : Fin 3 × Fin 3) : ℝ :=
  ‖covar C (fun ω => chr N (proj e.1 ω j)) (fun ω => (starRingEnd ℂ) (chr N (proj e.2 ω j)))‖

lemma edges_nonempty : edges.Nonempty := ⟨(0, 1), by decide⟩

/-- `b_j(z)`: the largest of the three covariances. -/
def bj (N : ℕ) (C : Finset (Tri d)) (j : Fin d) : ℝ := edges.sup' edges_nonempty (covj N C j)

/-- A labelling is good when no coordinate has average covariance above `a/4 = 1/20`. -/
def good (N : ℕ) (Ω : Finset (Tri d)) (Z : Tri d → List Bool) : Prop :=
  ∀ j : Fin d, ∑ z ∈ Ω.image Z, ((cell Ω Z z).card : ℝ) * bj N (cell Ω Z z) j ≤ Ω.card / 20

lemma sum_card_cell (Ω : Finset (Tri d)) (Z : Tri d → List Bool) :
    ∑ z ∈ Ω.image Z, ((cell Ω Z z).card : ℝ) = Ω.card :=
  sum_cntv Ω Z (Ω.image Z) (fun _ hω => mem_image_of_mem Z hω)

lemma cell_nonempty {Ω : Finset (Tri d)} {Z : Tri d → List Bool} {z : List Bool}
    (hz : z ∈ Ω.image Z) : (cell Ω Z z).Nonempty := by
  obtain ⟨ω, hω, rfl⟩ := mem_image.mp hz
  exact ⟨ω, mem_filter.mpr ⟨hω, rfl⟩⟩

/-- Cauchy–Schwarz for a weighted average of cells. -/
lemma cs_cells (Ω : Finset (Tri d)) (Z : Tri d → List Bool)
    (x : List Bool → ℝ) :
    (∑ z ∈ Ω.image Z, ((cell Ω Z z).card : ℝ) * x z) ^ 2 / Ω.card ≤
      ∑ z ∈ Ω.image Z, ((cell Ω Z z).card : ℝ) * x z ^ 2 := by
  have hpos : ∀ z ∈ Ω.image Z, (0:ℝ) < (cell Ω Z z).card := fun z hz => by
    exact_mod_cast card_pos.mpr (cell_nonempty hz)
  have h := sq_sum_div_le_sum_sq_div (Ω.image Z) (fun z => ((cell Ω Z z).card : ℝ) * x z) hpos
  rw [sum_card_cell] at h
  refine h.trans (le_of_eq (sum_congr rfl fun z hz => ?_))
  have := (hpos z hz).ne'
  field_simp

/-- **One step of the increment** (Section 2.1): if some coordinate has large average
covariance, revealing one bit per cell lowers `Φ` by at least `|Ω| a²/128` with `a = 1/5`. -/
lemma step (N : ℕ) (Ω : Finset (Tri d)) (hΩ : Ω.Nonempty) (Z : Tri d → List Bool) (j : Fin d)
    (hj : (Ω.card : ℝ) / 20 < ∑ z ∈ Ω.image Z, ((cell Ω Z z).card : ℝ) * bj N (cell Ω Z z) j) :
    ∃ Z' : Tri d → List Bool, (Ω.image Z').card ≤ 2 * (Ω.image Z).card ∧
      Phi Ω Z' ≤ Phi Ω Z - Ω.card / 3200 := by
  have H : ∀ z : List Bool, ∃ e ∈ edges, ∃ β' : Pt d → Bool,
      bj N (cell Ω Z z) j = covj N (cell Ω Z z) j e ∧
      ((cell Ω Z z).card : ℝ) * covj N (cell Ω Z z) j e ^ 2 ≤
        8 * mi (cell Ω Z z) (fun ω => β' (proj e.1 ω)) (proj e.2) := by
    intro z
    obtain ⟨e, he, hbe⟩ := exists_mem_eq_sup' edges_nonempty (covj N (cell Ω Z z) j)
    obtain ⟨β', hβ'⟩ := bit_exists (cell Ω Z z) e.1 e.2 (fun x => chr N (x j))
      (fun x => (starRingEnd ℂ) (chr N (x j))) (fun x => (norm_chr N _).le)
      (fun x => by rw [Complex.norm_conj]; exact (norm_chr N _).le)
    exact ⟨e, he, β', hbe, hβ'⟩
  choose E hE β hbE hβ using H
  let g : List Bool → Tri d → Bool := fun z ω => β z (proj (E z).1 ω)
  refine ⟨fun ω => g (Z ω) ω :: Z ω, card_image_refine Ω Z g, ?_⟩
  have hne : ∀ z, (E z).1 ≠ (E z).2 := by
    intro z
    have := hE z
    simp only [edges, mem_insert, mem_singleton] at this
    rcases this with h | h | h <;> rw [h] <;> decide
  have hdrop : ∀ z, ((cell Ω Z z).card : ℝ) * bj N (cell Ω Z z) j ^ 2 / 8 ≤
      tc (cell Ω Z z) - Phi (cell Ω Z z) (g z) := by
    intro z
    have h1 := drop_ge (cell Ω Z z) (β z) (hne z)
    have h2 := hβ z
    rw [hbE z]
    linarith
  rw [Phi_refine, Phi_eq_sum Ω Z (Ω.image Z) (fun ω hω => mem_image_of_mem Z hω)]
  have hcs := cs_cells Ω Z (fun z => bj N (cell Ω Z z) j)
  have hn : (0:ℝ) < Ω.card := by exact_mod_cast card_pos.mpr hΩ
  have hsq : ((Ω.card : ℝ) / 20) ^ 2 ≤
      (∑ z ∈ Ω.image Z, ((cell Ω Z z).card : ℝ) * bj N (cell Ω Z z) j) ^ 2 := by
    have : (0:ℝ) ≤ (Ω.card : ℝ) / 20 := by positivity
    exact pow_le_pow_left₀ this hj.le 2
  have hsum : ∑ z ∈ Ω.image Z, ((cell Ω Z z).card : ℝ) * bj N (cell Ω Z z) j ^ 2 / 8 ≤
      ∑ z ∈ Ω.image Z, (tc (cell Ω Z z) - Phi (cell Ω Z z) (g z)) :=
    sum_le_sum fun z _ => hdrop z
  rw [sum_sub_distrib, ← Finset.sum_div] at hsum
  have h400 : (Ω.card : ℝ) / 400 ≤
      ∑ z ∈ Ω.image Z, ((cell Ω Z z).card : ℝ) * bj N (cell Ω Z z) j ^ 2 := by
    have : ((Ω.card : ℝ) / 20) ^ 2 / Ω.card = Ω.card / 400 := by field_simp; ring
    rw [← this]
    exact (div_le_div_of_nonneg_right hsq hn.le).trans hcs
  unfold cell at h400 hsum
  linarith

lemma card_image_const (Ω : Finset (Tri d)) :
    (Ω.image (fun _ => ([] : List Bool))).card ≤ 2 ^ 0 := by
  rw [pow_zero]
  refine card_le_one.mpr fun a ha b hb => ?_
  obtain ⟨_, _, rfl⟩ := mem_image.mp ha
  obtain ⟨_, _, rfl⟩ := mem_image.mp hb
  rfl

/-- The increment iteration. -/
lemma iterate (N : ℕ) (Ω : Finset (Tri d)) (hΩ : Ω.Nonempty) : ∀ k : ℕ,
    (∃ Z : Tri d → List Bool, ∃ i : ℕ, (Ω.image Z).card ≤ 2 ^ i ∧
      Phi Ω Z ≤ Phi Ω (fun _ => ([] : List Bool)) - i * (Ω.card / 3200) ∧ good N Ω Z) ∨
    ∃ Z : Tri d → List Bool, (Ω.image Z).card ≤ 2 ^ k ∧
      Phi Ω Z ≤ Phi Ω (fun _ => ([] : List Bool)) - k * (Ω.card / 3200)
  | 0 => Or.inr ⟨fun _ => [], card_image_const Ω, by simp⟩
  | k + 1 => by
    rcases iterate N Ω hΩ k with h | ⟨Z, hc, hp⟩
    · exact Or.inl h
    · by_cases hg : good N Ω Z
      · exact Or.inl ⟨Z, k, hc, hp, hg⟩
      · unfold good at hg
        push Not at hg
        obtain ⟨j, hj⟩ := hg
        obtain ⟨Z', hc', hp'⟩ := step N Ω hΩ Z j hj
        refine Or.inr ⟨Z', ?_, ?_⟩
        · rw [pow_succ]; omega
        · push_cast; linarith

lemma exists_good (N : ℕ) (Ω : Finset (Tri d)) (hΩ : Ω.Nonempty) :
    ∃ Z : Tri d → List Bool, ∃ i : ℕ, (Ω.image Z).card ≤ 2 ^ i ∧ good N Ω Z ∧
      (i : ℝ) * (Ω.card / 3200) ≤ Phi Ω (fun _ => ([] : List Bool)) := by
  have hT : (0:ℝ) < Ω.card / 3200 := by
    have : (0:ℝ) < Ω.card := by exact_mod_cast card_pos.mpr hΩ
    positivity
  set P0 := Phi Ω (fun _ => ([] : List Bool))
  rcases iterate N Ω hΩ (⌈P0 / (Ω.card / 3200)⌉₊ + 1) with ⟨Z, i, hc, hp, hg⟩ | ⟨Z, hc, hp⟩
  · exact ⟨Z, i, hc, hg, by linarith [Phi_nonneg Ω Z]⟩
  · exfalso
    have h0 := Phi_nonneg Ω Z
    have h1 := Nat.le_ceil (P0 / (Ω.card / 3200))
    have h2 : P0 / (Ω.card / 3200) * (Ω.card / 3200) = P0 := by field_simp
    push_cast at hp
    nlinarith

lemma Phi0_le (Ω : Finset (Tri d)) (A : Finset (Pt d)) (hΩA : ∀ ω ∈ Ω, ∀ ℓ, proj ℓ ω ∈ A) :
    Phi Ω (fun _ => ([] : List Bool)) ≤
      Ω.card * (3 * Real.log A.card - Real.log Ω.card) := by
  have e0 : ∀ ω, cnt Ω (fun _ => ([] : List Bool)) ω = Ω.card := fun ω => by
    unfold cnt cntv; simp
  have e1 : ∀ ω ℓ, cnt Ω (fun ω => (([] : List Bool), proj ℓ ω)) ω = cnt Ω (proj ℓ) ω :=
    fun ω ℓ => by
      unfold cnt cntv
      exact congrArg card (filter_congr fun x _ => by simp)
  have hE : ∀ ℓ, ∑ ω ∈ Ω, (Real.log Ω.card - Real.log (cnt Ω (proj ℓ) ω)) ≤
      Ω.card * Real.log A.card := fun ℓ => ent_le Ω (proj ℓ) A (fun ω hω => hΩA ω hω ℓ)
  have e : Phi Ω (fun _ => ([] : List Bool)) =
      ∑ ℓ : Fin 3, ∑ ω ∈ Ω, (Real.log Ω.card - Real.log (cnt Ω (proj ℓ) ω)) -
        Ω.card * Real.log Ω.card := by
    unfold Phi
    simp only [e0, e1]
    rw [sum_comm]
    have : (Ω.card:ℝ) * Real.log Ω.card = ∑ ω ∈ Ω, Real.log Ω.card := by
      rw [sum_const, nsmul_eq_mul]
    rw [this, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    simp only [Fin.sum_univ_three]; ring
  rw [e, Fin.sum_univ_three]
  have := hE 0; have := hE 1; have := hE 2
  nlinarith

lemma mean_conj {ι : Type*} (C : Finset ι) (g : ι → ℂ) :
    mean C (fun ω => (starRingEnd ℂ) (g ω)) = (starRingEnd ℂ) (mean C g) := by
  unfold mean
  rw [map_div₀, map_sum, map_natCast]

/-- `|C|` times the relative entropy of the law of the `j`-th coordinate of the difference
along `e` from the uniform law on `B_N`. -/
def Dce (N : ℕ) (C : Finset (Tri d)) (e : Fin 3 × Fin 3) (j : Fin d) : ℝ :=
  ∑ ω ∈ C, (Real.log (cnt C (fun ω => proj e.1 ω j - proj e.2 ω j) ω) - Real.log C.card
    + Real.log (2 * N + 1))

lemma pinsker_Dce (N : ℕ) (hN : 1 ≤ N) (C : Finset (Tri d)) (hC : C.Nonempty)
    (e : Fin 3 × Fin 3) (j : Fin d) (hY : ∀ ω ∈ C, proj e.1 ω j - proj e.2 ω j ∈ SN N) :
    (C.card : ℝ) * ‖mean C (fun ω => chr N (proj e.1 ω j - proj e.2 ω j)) + aN N‖ ^ 2 ≤
      2 * Dce N C e j := by
  have hM : (0:ℝ) < 2 * N + 1 := by positivity
  have hr1 : ∑ y ∈ SN N, ((1:ℝ) / (2 * N + 1)) = 1 := by
    rw [sum_const, SN_card, nsmul_eq_mul]; push_cast; field_simp
  have hP := pinsker_pt C hC (fun ω => proj e.1 ω j - proj e.2 ω j) (SN N) hY
    (fun _ => (1:ℝ) / (2 * N + 1)) (fun _ _ => by positivity) hr1 (chr N)
    (fun y _ => (norm_chr N y).le)
  rw [char_mean N hN, sub_neg_eq_add] at hP
  refine hP.trans (le_of_eq ?_)
  unfold Dce
  congr 1
  refine sum_congr rfl fun ω _ => ?_
  rw [Real.log_div one_ne_zero hM.ne', Real.log_one]
  ring

lemma Dce_nonneg (N : ℕ) (hN : 1 ≤ N) (C : Finset (Tri d)) (e : Fin 3 × Fin 3) (j : Fin d)
    (hY : ∀ ω ∈ C, proj e.1 ω j - proj e.2 ω j ∈ SN N) : 0 ≤ Dce N C e j := by
  rcases C.eq_empty_or_nonempty with hC | hC
  · subst hC; simp [Dce]
  have := pinsker_Dce N hN C hC e j hY
  have h0 : (0:ℝ) ≤ (C.card : ℝ) *
      ‖mean C (fun ω => chr N (proj e.1 ω j - proj e.2 ω j)) + aN N‖ ^ 2 := by positivity
  linarith

/-- **Charging one cell** (Section 2.2): the phase obstruction and Pinsker's inequality. -/
lemma cell_charge (N : ℕ) (hN : 1 ≤ N) (C : Finset (Tri d)) (hC : C.Nonempty) (j : Fin d)
    (hY : ∀ e ∈ edges, ∀ ω ∈ C, proj e.1 ω j - proj e.2 ω j ∈ SN N) :
    (C.card : ℝ) * (max (1 / 10 - bj N C j) 0) ^ 2 ≤ 2 * ∑ e ∈ edges, Dce N C e j := by
  have ha := aN_ge N hN
  have ha0 : 0 < aN N := by linarith
  obtain ⟨e, he, hph⟩ := phase (fun s => mean C (fun ω => chr N (proj s ω j))) ha0
  have hmean : mean C (fun ω => chr N (proj e.1 ω j - proj e.2 ω j)) =
      covar C (fun ω => chr N (proj e.1 ω j)) (fun ω => (starRingEnd ℂ) (chr N (proj e.2 ω j)))
      + mean C (fun ω => chr N (proj e.1 ω j)) *
        (starRingEnd ℂ) (mean C (fun ω => chr N (proj e.2 ω j))) := by
    unfold covar
    rw [mean_conj]
    simp only [chr_sub]
    ring
  have hb : covj N C j e ≤ bj N C j := le_sup' (covj N C j) he
  have hlow : 1 / 10 - bj N C j ≤
      ‖mean C (fun ω => chr N (proj e.1 ω j - proj e.2 ω j)) + aN N‖ := by
    rw [hmean]
    have := norm_sub_norm_le (mean C (fun ω => chr N (proj e.1 ω j)) *
        (starRingEnd ℂ) (mean C (fun ω => chr N (proj e.2 ω j))) + aN N)
      (-covar C (fun ω => chr N (proj e.1 ω j))
        (fun ω => (starRingEnd ℂ) (chr N (proj e.2 ω j))))
    rw [norm_neg] at this
    have e2 : mean C (fun ω => chr N (proj e.1 ω j)) *
        (starRingEnd ℂ) (mean C (fun ω => chr N (proj e.2 ω j))) + aN N -
        -covar C (fun ω => chr N (proj e.1 ω j))
          (fun ω => (starRingEnd ℂ) (chr N (proj e.2 ω j))) =
        covar C (fun ω => chr N (proj e.1 ω j))
          (fun ω => (starRingEnd ℂ) (chr N (proj e.2 ω j))) +
        mean C (fun ω => chr N (proj e.1 ω j)) *
          (starRingEnd ℂ) (mean C (fun ω => chr N (proj e.2 ω j))) + aN N := by ring
    rw [e2] at this
    unfold covj at hb
    linarith
  have hmax : (max (1 / 10 - bj N C j) 0) ^ 2 ≤
      ‖mean C (fun ω => chr N (proj e.1 ω j - proj e.2 ω j)) + aN N‖ ^ 2 := by
    apply pow_le_pow_left₀ (le_max_right _ _)
    exact max_le hlow (norm_nonneg _)
  have hP := pinsker_Dce N hN C hC e j (hY e he)
  have hsum : Dce N C e j ≤ ∑ e ∈ edges, Dce N C e j :=
    single_le_sum (fun e' he' => Dce_nonneg N hN C e' j (hY e' he')) he
  have hn : (0:ℝ) ≤ C.card := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hmax hn]

lemma j_charge (N : ℕ) (hN : 1 ≤ N) (Ω : Finset (Tri d)) (hΩ : Ω.Nonempty)
    (Z : Tri d → List Bool) (hg : good N Ω Z)
    (hY : ∀ e ∈ edges, ∀ ω ∈ Ω, ∀ j, proj e.1 ω j - proj e.2 ω j ∈ SN N) (j : Fin d) :
    (Ω.card : ℝ) / 800 ≤ ∑ z ∈ Ω.image Z, ∑ e ∈ edges, Dce N (cell Ω Z z) e j := by
  set x : List Bool → ℝ := fun z => max (1 / 10 - bj N (cell Ω Z z) j) 0
  have hT : (0:ℝ) < Ω.card := by exact_mod_cast card_pos.mpr hΩ
  have h1 : (Ω.card : ℝ) / 20 ≤ ∑ z ∈ Ω.image Z, ((cell Ω Z z).card : ℝ) * x z := by
    calc (Ω.card : ℝ) / 20 ≤ (∑ z ∈ Ω.image Z, ((cell Ω Z z).card : ℝ)) * (1 / 10) -
          ∑ z ∈ Ω.image Z, ((cell Ω Z z).card : ℝ) * bj N (cell Ω Z z) j := by
          rw [sum_card_cell]; have := hg j; linarith
      _ = ∑ z ∈ Ω.image Z, ((cell Ω Z z).card : ℝ) * (1 / 10 - bj N (cell Ω Z z) j) := by
          rw [sum_mul, ← sum_sub_distrib]
          refine sum_congr rfl fun z _ => ?_
          ring
      _ ≤ _ := sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
  have h2 := cs_cells Ω Z x
  have h3 : ∑ z ∈ Ω.image Z, ((cell Ω Z z).card : ℝ) * x z ^ 2 ≤
      ∑ z ∈ Ω.image Z, 2 * ∑ e ∈ edges, Dce N (cell Ω Z z) e j :=
    sum_le_sum fun z hz => cell_charge N hN (cell Ω Z z) (cell_nonempty hz) j
      (fun e he ω hω => hY e he ω (mem_filter.mp hω).1 j)
  rw [← mul_sum] at h3
  have h4 : ((Ω.card : ℝ) / 20) ^ 2 ≤ (∑ z ∈ Ω.image Z, ((cell Ω Z z).card : ℝ) * x z) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h5 : ((Ω.card : ℝ) / 20) ^ 2 / Ω.card = Ω.card / 400 := by field_simp; ring
  have h6 := (div_le_div_of_nonneg_right h4 hT.le).trans h2
  rw [h5] at h6
  linarith

lemma edge_upper (N : ℕ) (Ω : Finset (Tri d)) (Z : Tri d → List Bool) (A : Finset (Pt d))
    (e : Fin 3 × Fin 3)
    (hcnt : ∀ ω ∈ Ω, cnt Ω (fun ω => proj e.1 ω - proj e.2 ω) ω ≤ A.card) :
    ∑ z ∈ Ω.image Z, ∑ j : Fin d, Dce N (cell Ω Z z) e j ≤
      Ω.card * (Real.log A.card + d * Real.log (2 * N + 1)) - Ω.card * Real.log Ω.card +
        Ω.card * Real.log (Ω.image Z).card := by
  have hcell : ∀ z, ∑ j : Fin d, Dce N (cell Ω Z z) e j ≤
      ((cell Ω Z z).card : ℝ) * (Real.log A.card + d * Real.log (2 * N + 1)) -
        (cell Ω Z z).card * Real.log (cell Ω Z z).card := by
    intro z
    set C := cell Ω Z z with hCdef
    have hsub := subadd C (fun ω => proj e.1 ω - proj e.2 ω)
    have hle : ∀ ω ∈ C, Real.log (cnt C (fun ω => proj e.1 ω - proj e.2 ω) ω) ≤
        Real.log A.card := by
      intro ω hω
      have hωΩ : ω ∈ Ω := (mem_filter.mp hω).1
      apply Real.log_le_log (cnt_pos_real hω)
      have : cnt C (fun ω => proj e.1 ω - proj e.2 ω) ω ≤
          cnt Ω (fun ω => proj e.1 ω - proj e.2 ω) ω :=
        card_le_card (filter_subset_filter _ (filter_subset _ _))
      exact_mod_cast this.trans (hcnt ω hωΩ)
    unfold Dce
    rw [sum_comm]
    have e1 : ∀ ω, ∑ j : Fin d, (Real.log (cnt C (fun ω => proj e.1 ω j - proj e.2 ω j) ω)
        - Real.log C.card + Real.log (2 * N + 1)) =
        (∑ j : Fin d, Real.log (cnt C (fun ω => (proj e.1 ω - proj e.2 ω) j) ω)
          - Real.log (cnt C (fun ω => proj e.1 ω - proj e.2 ω) ω) - ((d:ℝ) - 1) *
            Real.log C.card) +
        (Real.log (cnt C (fun ω => proj e.1 ω - proj e.2 ω) ω) - Real.log C.card +
          d * Real.log (2 * N + 1)) := by
      intro ω
      simp only [Pi.sub_apply, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [sum_congr rfl (fun ω _ => e1 ω), sum_add_distrib]
    have h2 : ∑ ω ∈ C, (Real.log (cnt C (fun ω => proj e.1 ω - proj e.2 ω) ω) -
        Real.log C.card + d * Real.log (2 * N + 1)) ≤
        ∑ ω ∈ C, (Real.log A.card - Real.log C.card + d * Real.log (2 * N + 1)) :=
      sum_le_sum fun ω hω => by linarith [hle ω hω]
    have h3 : ∑ ω ∈ C, (Real.log A.card - Real.log C.card + d * Real.log (2 * N + 1)) =
        (C.card : ℝ) * (Real.log A.card + d * Real.log (2 * N + 1)) -
          C.card * Real.log C.card := by
      rw [sum_const, nsmul_eq_mul]; ring
    linarith
  have hsumz := sum_le_sum fun z (_ : z ∈ Ω.image Z) => hcell z
  have hent := ent_le Ω Z (Ω.image Z) (fun ω hω => mem_image_of_mem Z hω)
  have hconv : ∑ ω ∈ Ω, Real.log (cnt Ω Z ω) =
      ∑ z ∈ Ω.image Z, ((cell Ω Z z).card : ℝ) * Real.log (cell Ω Z z).card :=
    (sum_cntv_mul Ω Z (Ω.image Z) (fun ω hω => mem_image_of_mem Z hω)
      (fun z => Real.log (cntv Ω Z z))).symm
  rw [sum_sub_distrib, ← sum_mul, sum_card_cell, ← hconv] at hsumz
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hent
  linarith

/-- **The entropy theorem** (Section 2 with the bounds of Section 3): a set `Ω` of triangles
whose three cyclic differences take values in `B_N^d`, each difference value being attained
by at most `|A|` triangles, satisfies `|Ω| ≤ |A|^3 exp(-d/7682400)`. -/
theorem triangle_bound (N : ℕ) (hN : 1 ≤ N) (A : Finset (Pt d)) (Ω : Finset (Tri d))
    (hΩ : Ω.Nonempty) (hΩA : ∀ ω ∈ Ω, ∀ ℓ, proj ℓ ω ∈ A)
    (hY : ∀ e ∈ edges, ∀ ω ∈ Ω, ∀ j, proj e.1 ω j - proj e.2 ω j ∈ SN N)
    (hcnt : ∀ e ∈ edges, ∀ ω ∈ Ω, cnt Ω (fun ω => proj e.1 ω - proj e.2 ω) ω ≤ A.card)
    (hQ : ((2 * N + 1 : ℝ)) ^ d ≤ (A.card : ℝ) ^ 2) :
    (Ω.card : ℝ) ≤ (A.card : ℝ) ^ 3 * Real.exp (-(d : ℝ) / 7682400) := by
  obtain ⟨Z, i, hK, hg, hi⟩ := exists_good N Ω hΩ
  have hT : (0:ℝ) < Ω.card := by exact_mod_cast card_pos.mpr hΩ
  obtain ⟨ω0, hω0⟩ := hΩ
  have hm : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ⟨_, hΩA ω0 hω0 0⟩
  set L := 3 * Real.log A.card - Real.log Ω.card with hL
  have hP0 := Phi0_le Ω A hΩA
  have hiL : (i : ℝ) ≤ 3200 * L := by
    have := hi.trans hP0
    rw [← hL] at this
    nlinarith
  -- lower bound
  have hlow : (d : ℝ) * (Ω.card / 800) ≤
      ∑ e ∈ edges, ∑ z ∈ Ω.image Z, ∑ j : Fin d, Dce N (cell Ω Z z) e j := by
    have := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin d))) =>
      j_charge N hN Ω ⟨ω0, hω0⟩ Z hg hY j
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    refine this.trans (le_of_eq ?_)
    calc ∑ j : Fin d, ∑ z ∈ Ω.image Z, ∑ e ∈ edges, Dce N (cell Ω Z z) e j
        = ∑ j : Fin d, ∑ e ∈ edges, ∑ z ∈ Ω.image Z, Dce N (cell Ω Z z) e j :=
          sum_congr rfl fun j _ => sum_comm
      _ = ∑ e ∈ edges, ∑ j : Fin d, ∑ z ∈ Ω.image Z, Dce N (cell Ω Z z) e j := sum_comm
      _ = _ := sum_congr rfl fun e _ => sum_comm
  -- upper bound
  have hup : ∑ e ∈ edges, ∑ z ∈ Ω.image Z, ∑ j : Fin d, Dce N (cell Ω Z z) e j ≤
      3 * (Ω.card * (Real.log A.card + d * Real.log (2 * N + 1)) - Ω.card * Real.log Ω.card +
        Ω.card * Real.log (Ω.image Z).card) := by
    have := sum_le_sum fun (e : Fin 3 × Fin 3) (he : e ∈ edges) => edge_upper N Ω Z A e (hcnt e he)
    rw [sum_const, edges_card, nsmul_eq_mul] at this
    simpa using this
  have hdM : (d : ℝ) * Real.log (2 * N + 1) ≤ 2 * Real.log A.card := by
    rw [← Real.log_pow, show (2:ℝ) * Real.log A.card = Real.log ((A.card : ℝ) ^ 2) by
      rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by positivity) hQ
  have hKpos : (0:ℝ) < (Ω.image Z).card := by
    exact_mod_cast card_pos.mpr ⟨Z ω0, mem_image_of_mem Z hω0⟩
  have hKle : Real.log (Ω.image Z).card ≤ i := by
    have h1 : Real.log (Ω.image Z).card ≤ Real.log ((2:ℝ) ^ i) :=
      Real.log_le_log hKpos (by exact_mod_cast hK)
    rw [Real.log_pow] at h1
    have h2 := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num)
    have h3 : (0:ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith
  have key : (d : ℝ) / 800 ≤ 3 * (L + 3200 * L) := by
    have h := hlow.trans hup
    have h' : (d : ℝ) * (Ω.card / 800) ≤ Ω.card * (3 * (L + i)) := by
      rw [hL]; nlinarith
    have h'' : (d : ℝ) / 800 ≤ 3 * (L + i) := by
      by_contra hc
      push Not at hc
      nlinarith
    linarith
  have hfinal : -(d : ℝ) / 7682400 + Real.log Ω.card ≤ 3 * Real.log A.card := by
    rw [hL] at key; linarith
  calc (Ω.card : ℝ) = Real.exp (Real.log Ω.card) := (Real.exp_log hT).symm
    _ ≤ Real.exp (3 * Real.log A.card + -(d : ℝ) / 7682400) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = (A.card : ℝ) ^ 3 * Real.exp (-(d : ℝ) / 7682400) := by
        rw [Real.exp_add, show (3:ℝ) * Real.log A.card = Real.log ((A.card : ℝ) ^ 3) by
          rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]

end Entropy

/-! ## 6. One edge for each difference, and the main theorem (Section 3) -/

section Main

variable {d : ℕ}

/-- An integer vector viewed in `ℝ^d`. -/
def castv (v : Fin d → ℤ) : Pt d := fun j => (v j : ℝ)

lemma castv_injective : Function.Injective (castv (d := d)) := fun v w h => funext fun j => by
  have := congrFun h j
  simpa [castv] using this

lemma castv_neg (v : Fin d → ℤ) : castv (-v) = -castv v := funext fun j => by simp [castv]

/-- The box `B_N^d = {-N, …, N}^d` of integer vectors. -/
def boxZ (d N : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-(N : ℤ)) N)

lemma mem_boxZ {N : ℕ} {v : Fin d → ℤ} : v ∈ boxZ d N ↔ ∀ j, |v j| ≤ N := by
  simp [boxZ, Fintype.mem_piFinset, abs_le]

lemma boxZ_card (d N : ℕ) : (boxZ d N).card = (2 * N + 1) ^ d := by
  rw [boxZ, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

lemma neg_mem_boxZ {N : ℕ} {v : Fin d → ℤ} (hv : v ∈ boxZ d N) : -v ∈ boxZ d N := by
  rw [mem_boxZ] at *
  intro j
  simpa using hv j

lemma castv_mem_SN {N : ℕ} {v : Fin d → ℤ} (hv : v ∈ boxZ d N) (j : Fin d) :
    castv v j ∈ SN N := by
  rw [mem_boxZ] at hv
  have h := hv j
  rw [abs_le] at h
  unfold SN castv
  rw [mem_image]
  refine ⟨(v j + N).toNat, ?_, ?_⟩
  · rw [mem_range]; omega
  · have h1 : ((v j + N).toNat : ℤ) = v j + N := Int.toNat_of_nonneg (by omega)
    have h2 : (((v j + N).toNat : ℕ) : ℝ) = ((v j + N : ℤ) : ℝ) := by exact_mod_cast h1
    rw [h2]; push_cast; ring

/-- A symmetric choice of one ordered pair of marks for each difference in `B_N^d`. -/
structure IsRep (A : Finset (Pt d)) (N : ℕ) (E : Finset (Pt d × Pt d)) : Prop where
  sub : ∀ p ∈ E, p.1 ∈ A ∧ p.2 ∈ A
  card : E.card = (boxZ d N).card
  symm : ∀ p ∈ E, p.swap ∈ E
  inj : ∀ p ∈ E, ∀ q ∈ E, p.1 - p.2 = q.1 - q.2 → p = q
  diff : ∀ p ∈ E, ∃ v ∈ boxZ d N, p.1 - p.2 = castv v
  loop : ∃ x, (x, x) ∈ E

lemma exists_rep (N : ℕ) (A : Finset (Pt d))
    (hA : ∀ v ∈ boxZ d N, ∃ x ∈ A, ∃ y ∈ A, x - y = castv v) : ∃ E, IsRep A N E := by
  classical
  have hA' : ∀ v ∈ boxZ d N, ∃ p : Pt d × Pt d, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 - p.2 = castv v := by
    intro v hv
    obtain ⟨x, hx, y, hy, h⟩ := hA v hv
    exact ⟨(x, y), hx, hy, h⟩
  choose! c hc using hA'
  let R : (Fin d → ℤ) → (Fin d → ℤ) → Prop := fun a b => Encodable.encode a < Encodable.encode b
  let c' : (Fin d → ℤ) → Pt d × Pt d := fun v => if R (-v) v then c v else (c (-v)).swap
  have hdiff : ∀ v ∈ boxZ d N, (c' v).1 - (c' v).2 = castv v := by
    intro v hv
    simp only [c']
    split_ifs
    · exact (hc v hv).2.2
    · simp only [Prod.fst_swap, Prod.snd_swap]
      have := (hc (-v) (neg_mem_boxZ hv)).2.2
      rw [castv_neg] at this
      rw [← neg_sub, this, neg_neg]
  have hmem : ∀ v ∈ boxZ d N, (c' v).1 ∈ A ∧ (c' v).2 ∈ A := by
    intro v hv
    simp only [c']
    split_ifs
    · exact ⟨(hc v hv).1, (hc v hv).2.1⟩
    · exact ⟨(hc (-v) (neg_mem_boxZ hv)).2.1, (hc (-v) (neg_mem_boxZ hv)).1⟩
  have hloop : ∀ v ∈ boxZ d N, v = -v → (c' v).swap = c' v := by
    intro v hv hvv
    have h0 : castv v = 0 := by
      have h1 : castv v = -castv v := by rw [← castv_neg, ← hvv]
      have : (2:ℝ) • castv v = 0 := by rw [two_smul]; nth_rw 1 [h1]; rw [neg_add_cancel]
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    have h2 := hdiff v hv
    rw [h0, sub_eq_zero] at h2
    exact Prod.ext h2.symm h2
  have hswap : ∀ v ∈ boxZ d N, (c' v).swap = c' (-v) ∨ (c' v).swap = c' v := by
    intro v hv
    by_cases h1 : R (-v) v
    · left
      have h2 : ¬ R v (-v) := fun h => lt_asymm h h1
      simp only [c', neg_neg, h1, h2, ite_true, ite_false]
    · by_cases h2 : v = -v
      · exact Or.inr (hloop v hv h2)
      · left
        have h3 : R v (-v) := by
          have hne : Encodable.encode v ≠ Encodable.encode (-v) :=
            fun h => h2 (Encodable.encode_injective h)
          simp only [R] at h1 ⊢
          omega
        simp only [c', neg_neg, h1, h3, ite_true, ite_false, Prod.swap_swap]
  refine ⟨(boxZ d N).image c', ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    exact hmem v hv
  · apply card_image_of_injOn
    intro v hv w hw h
    have h1 := hdiff v hv
    rw [show c' v = c' w from h, hdiff w hw] at h1
    exact castv_injective h1.symm
  · intro p hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    rcases hswap v hv with h | h
    · rw [h]; exact mem_image_of_mem c' (neg_mem_boxZ hv)
    · rw [h]; exact mem_image_of_mem c' hv
  · intro p hp q hq h
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hq
    rw [hdiff v hv, hdiff w hw] at h
    rw [castv_injective h]
  · intro p hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    exact ⟨v, hv, hdiff v hv⟩
  · have h0 : (0 : Fin d → ℤ) ∈ boxZ d N := by rw [mem_boxZ]; intro j; simp
    refine ⟨(c' 0).1, ?_⟩
    have := hloop 0 h0 (by simp)
    have e : ((c' 0).1, (c' 0).1) = c' 0 := Prod.ext rfl (by
      have := congrArg Prod.fst this
      simp only [Prod.fst_swap] at this
      exact this.symm)
    rw [e]
    exact mem_image_of_mem c' h0

/-- The triangles of the relation `E` on `A`, as ordered triples. -/
def triangles (A : Finset (Pt d)) (E : Finset (Pt d × Pt d)) : Finset (Tri d) :=
  (A ×ˢ A ×ˢ A).filter (fun ω => (ω.1, ω.2.1) ∈ E ∧ (ω.2.1, ω.2.2) ∈ E ∧ (ω.2.2, ω.1) ∈ E)

lemma triangles_edge {A : Finset (Pt d)} {E : Finset (Pt d × Pt d)} {ω : Tri d}
    (hω : ω ∈ triangles A E) {e : Fin 3 × Fin 3} (he : e ∈ edges) :
    (proj e.1 ω, proj e.2 ω) ∈ E := by
  obtain ⟨_, h1, h2, h3⟩ := mem_filter.mp hω
  simp only [edges, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3

lemma cnt_le_of {Ω : Finset (Tri d)} {A : Finset (Pt d)} (F : Tri d → Pt d) (t : Tri d → Pt d)
    (ht : ∀ ω ∈ Ω, t ω ∈ A)
    (hinj : ∀ ω' ∈ Ω, ∀ ω'' ∈ Ω, F ω' = F ω'' → t ω' = t ω'' → ω' = ω'') (ω : Tri d) :
    cnt Ω F ω ≤ A.card := by
  unfold cnt cntv
  refine card_le_card_of_injOn t (fun x hx => ht x (mem_filter.mp hx).1) ?_
  intro x hx y hy h
  have hx' := mem_filter.mp hx
  have hy' := mem_filter.mp hy
  exact hinj x hx'.1 y hy'.1 (by rw [hx'.2, hy'.2]) h

lemma triangles_cnt {A : Finset (Pt d)} {N : ℕ} {E : Finset (Pt d × Pt d)} (hE : IsRep A N E)
    {e : Fin 3 × Fin 3} (he : e ∈ edges) (ω : Tri d) :
    cnt (triangles A E) (fun ω => proj e.1 ω - proj e.2 ω) ω ≤ A.card := by
  have hA : ∀ ω ∈ triangles A E, ω.1 ∈ A ∧ ω.2.1 ∈ A ∧ ω.2.2 ∈ A := fun ω hω => by
    have := (mem_filter.mp hω).1
    simp only [mem_product] at this
    exact this
  have hE' : ∀ ω ∈ triangles A E, (ω.1, ω.2.1) ∈ E ∧ (ω.2.1, ω.2.2) ∈ E ∧ (ω.2.2, ω.1) ∈ E :=
    fun ω hω => (mem_filter.mp hω).2
  simp only [edges, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · refine cnt_le_of _ (fun ω => ω.2.2) (fun ω hω => (hA ω hω).2.2) ?_ ω
    intro x hx y hy h1 h2
    have := hE.inj _ (hE' x hx).1 _ (hE' y hy).1 h1
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.1 (Prod.ext this.2 h2)
  · refine cnt_le_of _ (fun ω => ω.1) (fun ω hω => (hA ω hω).1) ?_ ω
    intro x hx y hy h1 h2
    have := hE.inj _ (hE' x hx).2.1 _ (hE' y hy).2.1 h1
    simp only [Prod.mk.injEq] at this
    exact Prod.ext h2 (Prod.ext this.1 this.2)
  · refine cnt_le_of _ (fun ω => ω.2.1) (fun ω hω => (hA ω hω).2.1) ?_ ω
    intro x hx y hy h1 h2
    have := hE.inj _ (hE' x hx).2.2 _ (hE' y hy).2.2 h1
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.2 (Prod.ext h2 this.1)

/-- **Triangle counting** (Section 3): `p ≥ β(2β-1)` in the form
`|triangles| ≥ 2|E|²/|A| - |E||A|`. -/
lemma tri_lower {A : Finset (Pt d)} {N : ℕ} {E : Finset (Pt d × Pt d)} (hE : IsRep A N E)
    (hA : A.Nonempty) :
    2 * (E.card : ℝ) ^ 2 / A.card - E.card * A.card ≤ (triangles A E).card := by
  classical
  have hm : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  let nbr : Pt d → Finset (Pt d) := fun x => A.filter (fun z => (x, z) ∈ E)
  let deg : Pt d → ℝ := fun x => (cntv E Prod.fst x : ℝ)
  have hnbr : ∀ x, ((nbr x).card : ℝ) = deg x := by
    intro x
    simp only [deg, cntv]
    have e : E.filter (fun p => p.1 = x) = (nbr x).image (fun z => (x, z)) := by
      ext p
      simp only [mem_filter, mem_image, nbr]
      constructor
      · rintro ⟨hp, rfl⟩
        exact ⟨p.2, ⟨(hE.sub p hp).2, hp⟩, rfl⟩
      · rintro ⟨z, ⟨_, hz⟩, rfl⟩
        exact ⟨hz, rfl⟩
    rw [e, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
  have hfib : ((triangles A E).card : ℝ) = ∑ p ∈ E, ((nbr p.2 ∩ nbr p.1).card : ℝ) := by
    have h := card_eq_sum_card_fiberwise (f := fun ω : Tri d => (ω.1, ω.2.1)) (s := triangles A E)
      (t := E) (fun ω hω => (mem_filter.mp hω).2.1)
    rw [h]
    push_cast
    refine sum_congr rfl fun p hp => ?_
    have e : (triangles A E).filter (fun ω => (ω.1, ω.2.1) = p) =
        (nbr p.2 ∩ nbr p.1).image (fun z => (p.1, p.2, z)) := by
      ext ⟨w1, w2, w3⟩
      obtain ⟨p1, p2⟩ := p
      simp only [triangles, nbr, mem_filter, mem_product, mem_inter, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨h1, h2, h3⟩, e12, e23, e31⟩, rfl, rfl⟩
        exact ⟨w3, ⟨⟨h3, e23⟩, ⟨h3, hE.symm _ e31⟩⟩, rfl, rfl, rfl⟩
      · rintro ⟨z, ⟨⟨hz, h2z⟩, ⟨_, h1z⟩⟩, rfl, rfl, rfl⟩
        exact ⟨⟨⟨(hE.sub _ hp).1, (hE.sub _ hp).2, hz⟩, hp, h2z, hE.symm _ h1z⟩, rfl, rfl⟩
    rw [e, card_image_of_injective _ (fun a b h => by
      simp only [Prod.mk.injEq] at h; exact h.2.2)]
  have hint : ∀ p ∈ E, deg p.1 + deg p.2 - A.card ≤ ((nbr p.2 ∩ nbr p.1).card : ℝ) := by
    intro p _
    have h1 := card_union_add_card_inter (nbr p.2) (nbr p.1)
    have h2 : (nbr p.2 ∪ nbr p.1).card ≤ A.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have h1' : ((nbr p.2 ∪ nbr p.1).card : ℝ) + (nbr p.2 ∩ nbr p.1).card =
        (nbr p.2).card + (nbr p.1).card := by exact_mod_cast h1
    have h2' : ((nbr p.2 ∪ nbr p.1).card : ℝ) ≤ A.card := by exact_mod_cast h2
    rw [hnbr, hnbr] at h1'
    linarith
  have hsum1 : ∑ p ∈ E, deg p.1 = ∑ x ∈ A, deg x * deg x :=
    (sum_cntv_mul E Prod.fst A (fun p hp => (hE.sub p hp).1) deg).symm
  have hsum2 : ∑ p ∈ E, deg p.2 = ∑ p ∈ E, deg p.1 :=
    sum_nbij' Prod.swap Prod.swap hE.symm hE.symm (fun p _ => Prod.swap_swap p)
      (fun p _ => Prod.swap_swap p) (fun p _ => rfl)
  have hQ : ∑ x ∈ A, deg x = E.card := sum_cntv E Prod.fst A (fun p hp => (hE.sub p hp).1)
  have hcs := sq_sum_le_card_mul_sum_sq (s := A) (f := deg)
  rw [hQ] at hcs
  have hlow : ∑ p ∈ E, (deg p.1 + deg p.2 - A.card) ≤ (triangles A E).card := by
    rw [hfib]; exact sum_le_sum hint
  rw [sum_sub_distrib, sum_add_distrib, hsum2, hsum1, sum_const, nsmul_eq_mul] at hlow
  have hsq : ∑ x ∈ A, deg x * deg x = ∑ x ∈ A, deg x ^ 2 := sum_congr rfl fun x _ => (sq _).symm
  rw [hsq] at hlow
  have : 2 * (E.card : ℝ) ^ 2 / A.card ≤ 2 * ∑ x ∈ A, deg x ^ 2 := by
    rw [div_le_iff₀ hm]; nlinarith
  linarith

/-- **Main theorem** (inequality (1) of the proof).  Let `N ≥ 1` and let `A` be a finite set of
points of `ℝ^d` whose difference set `A - A` contains every integer vector `v` with
`|v_j| ≤ N` for all `j`.  Then `|A|^2 ≥ (2N+1)^d / (1/2 + exp(-d/7682400))`. -/
theorem card_sq_lower_bound (d N : ℕ) (hN : 1 ≤ N) (A : Finset (Fin d → ℝ))
    (hA : ∀ v : Fin d → ℤ, (∀ j, |v j| ≤ N) →
      ∃ x ∈ A, ∃ y ∈ A, x - y = fun j => (v j : ℝ)) :
    ((2 * N + 1 : ℝ)) ^ d / (1 / 2 + Real.exp (-(d : ℝ) / 7682400)) ≤ (A.card : ℝ) ^ 2 := by
  classical
  obtain ⟨E, hE⟩ := exists_rep N A (fun v hv => hA v (mem_boxZ.mp hv))
  set Ω := triangles A E
  obtain ⟨x0, hx0⟩ := hE.loop
  have hx0A : x0 ∈ A := (hE.sub _ hx0).1
  have hΩ : Ω.Nonempty := ⟨(x0, x0, x0), mem_filter.mpr ⟨by
    simp only [mem_product]; exact ⟨hx0A, hx0A, hx0A⟩, hx0, hx0, hx0⟩⟩
  have hΩA : ∀ ω ∈ Ω, ∀ ℓ, proj ℓ ω ∈ A := by
    intro ω hω ℓ
    have := (mem_filter.mp hω).1
    simp only [mem_product] at this
    fin_cases ℓ
    · exact this.1
    · exact this.2.1
    · exact this.2.2
  have hY : ∀ e ∈ edges, ∀ ω ∈ Ω, ∀ j, proj e.1 ω j - proj e.2 ω j ∈ SN N := by
    intro e he ω hω j
    obtain ⟨v, hv, hpv⟩ := hE.diff _ (triangles_edge hω he)
    have := congrFun hpv j
    simp only [Pi.sub_apply] at this
    rw [this]
    exact castv_mem_SN hv j
  have hcnt : ∀ e ∈ edges, ∀ ω ∈ Ω, cnt Ω (fun ω => proj e.1 ω - proj e.2 ω) ω ≤ A.card :=
    fun e he ω _ => triangles_cnt hE he ω
  have hQ' : (E.card : ℝ) = (2 * N + 1 : ℝ) ^ d := by
    rw [hE.card, boxZ_card]; push_cast; ring
  have hEA : E.card ≤ A.card * A.card := by
    have : E ⊆ A ×ˢ A := fun p hp => mem_product.mpr (hE.sub p hp)
    simpa [card_product] using card_le_card this
  have hQ : ((2 * N + 1 : ℝ)) ^ d ≤ (A.card : ℝ) ^ 2 := by
    rw [← hQ', sq]; exact_mod_cast hEA
  have hup := triangle_bound N hN A Ω hΩ hΩA hY hcnt hQ
  have hlow := tri_lower hE ⟨x0, hx0A⟩
  rw [hQ'] at hlow
  set ε := Real.exp (-(d : ℝ) / 7682400) with hε
  have hεpos : 0 < ε := Real.exp_pos _
  have hm : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ⟨x0, hx0A⟩
  set m : ℝ := (A.card : ℝ)
  set Q : ℝ := (2 * N + 1 : ℝ) ^ d
  have h1 : 2 * Q ^ 2 / m - Q * m ≤ m ^ 3 * ε := hlow.trans hup
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = Q / m ^ 2 := ⟨_, rfl⟩
  have hm2 : (0:ℝ) < m ^ 2 := pow_pos hm 2
  have hQβ : Q = β * m ^ 2 := by rw [hβ]; field_simp
  have h2 : 2 * β ^ 2 - β ≤ ε := by
    rw [hQβ] at h1
    have e : 2 * (β * m ^ 2) ^ 2 / m - β * m ^ 2 * m = m ^ 3 * (2 * β ^ 2 - β) := by
      field_simp
    rw [e] at h1
    have hm3 : (0:ℝ) < m ^ 3 := pow_pos hm 3
    nlinarith
  have h3 : β ≤ 1 / 2 + ε := by
    by_contra hc
    push Not at hc
    nlinarith
  rw [div_le_iff₀ (by linarith), hQβ]
  nlinarith

end Main


/-! ## 7. Rulers in the integer box and the coefficient `c_d` -/

section Rulers

/-- `A ⊆ {0,…,N}^d` is a `d`-dimensional ruler of side `N`: its difference set contains the
whole box `B_N^d = {-N,…,N}^d`. -/
def IsRuler (d N : ℕ) (A : Finset (Fin d → ℤ)) : Prop :=
  (∀ a ∈ A, ∀ j, 0 ≤ a j ∧ a j ≤ N) ∧
    ∀ v : Fin d → ℤ, (∀ j, |v j| ≤ N) → ∃ x ∈ A, ∃ y ∈ A, x - y = v

/-- The full box is a ruler. -/
lemma fullbox_isRuler (d N : ℕ) :
    IsRuler d N (Fintype.piFinset (fun _ : Fin d => Finset.Icc (0 : ℤ) N)) := by
  constructor
  · intro a ha j
    have := Fintype.mem_piFinset.mp ha j
    exact mem_Icc.mp this
  · intro v hv
    refine ⟨fun j => max (v j) 0, ?_, fun j => max (-v j) 0, ?_, ?_⟩
    · refine Fintype.mem_piFinset.mpr fun j => mem_Icc.mpr ⟨le_max_right _ _, ?_⟩
      have := abs_le.mp (hv j); exact max_le this.2 (by omega)
    · refine Fintype.mem_piFinset.mpr fun j => mem_Icc.mpr ⟨le_max_right _ _, ?_⟩
      have := abs_le.mp (hv j); exact max_le (by omega) (by omega)
    · funext j
      simp only [Pi.sub_apply]
      rcases le_total 0 (v j) with h | h
      · rw [max_eq_left h, max_eq_right (by omega)]; ring
      · rw [max_eq_right h, max_eq_left (by omega)]; ring

/-- `F_d(N)`: the minimum size of a ruler in `{0,…,N}^d`. -/
noncomputable def F (d N : ℕ) : ℕ := sInf {k | ∃ A : Finset (Fin d → ℤ), IsRuler d N A ∧ A.card = k}

lemma F_le {d N : ℕ} {A : Finset (Fin d → ℤ)} (hA : IsRuler d N A) : F d N ≤ A.card :=
  Nat.sInf_le ⟨A, hA, rfl⟩

lemma F_spec (d N : ℕ) : ∃ A : Finset (Fin d → ℤ), IsRuler d N A ∧ A.card = F d N := by
  have hne : ({k | ∃ A : Finset (Fin d → ℤ), IsRuler d N A ∧ A.card = k} : Set ℕ).Nonempty :=
    ⟨_, _, fullbox_isRuler d N, rfl⟩
  exact Nat.sInf_mem hne

/-- **Main theorem, integer version.**  If `A ⊆ ℤ^d` is finite and `A - A ⊇ B_N^d` with
`N ≥ 1`, then `|A|^2 ≥ (2N+1)^d / (1/2 + exp(-d/7682400))`. -/
theorem card_sq_lower_bound_int (d N : ℕ) (hN : 1 ≤ N) (A : Finset (Fin d → ℤ))
    (hA : ∀ v : Fin d → ℤ, (∀ j, |v j| ≤ N) → ∃ x ∈ A, ∃ y ∈ A, x - y = v) :
    ((2 * N + 1 : ℝ)) ^ d / (1 / 2 + Real.exp (-(d : ℝ) / 7682400)) ≤ (A.card : ℝ) ^ 2 := by
  classical
  have hinj : Function.Injective (castv (d := d)) := castv_injective
  have h := card_sq_lower_bound d N hN (A.image castv) (fun v hv => by
    obtain ⟨x, hx, y, hy, hxy⟩ := hA v hv
    refine ⟨castv x, mem_image_of_mem _ hx, castv y, mem_image_of_mem _ hy, ?_⟩
    funext j
    simp [castv, ← hxy])
  rwa [card_image_of_injective _ hinj] at h

/-- The lower bound for `F_d(N)`. -/
lemma F_lower (d N : ℕ) (hN : 1 ≤ N) :
    ((2 * N + 1 : ℝ)) ^ d / (1 / 2 + Real.exp (-(d : ℝ) / 7682400)) ≤ (F d N : ℝ) ^ 2 := by
  obtain ⟨A, hA, hc⟩ := F_spec d N
  rw [← hc]
  exact card_sq_lower_bound_int d N hN A hA.2

/-! ### The face-corner construction (Section 4) -/

/-- The grid `{0, h, 2h, …, ⌊N/h⌋h} ∪ {N}`. -/
def Pg (N h : ℕ) : Finset ℕ := (range (N / h + 1)).image (· * h) ∪ {N}

lemma Pg_card (N h : ℕ) : (Pg N h).card ≤ N / h + 2 := by
  unfold Pg
  calc _ ≤ ((range (N / h + 1)).image (· * h)).card + ({N} : Finset ℕ).card := card_union_le _ _
    _ ≤ (N / h + 1) + 1 := by
        rw [card_singleton]
        exact Nat.add_le_add_right ((card_image_le).trans (card_range _).le) 1

lemma Pg_le {N h p : ℕ} (hp : p ∈ Pg N h) : p ≤ N := by
  unfold Pg at hp
  rcases mem_union.mp hp with h1 | h1
  · obtain ⟨k, hk, rfl⟩ := mem_image.mp h1
    have := mem_range.mp hk
    calc k * h ≤ (N / h) * h := Nat.mul_le_mul_right _ (by omega)
      _ ≤ N := Nat.div_mul_le_self N h
  · rw [mem_singleton.mp h1]

lemma grid_ceil {N h s : ℕ} (hh : 0 < h) (hs : s ≤ N) : ∃ p ∈ Pg N h, s ≤ p ∧ p < s + h := by
  set k := (s + h - 1) / h
  have hdm := Nat.div_add_mod (s + h - 1) h
  have hmod := Nat.mod_lt (s + h - 1) hh
  rw [← show k = (s + h - 1) / h from rfl] at hdm
  have hkh : k * h = h * k := Nat.mul_comm _ _
  by_cases hk : k * h ≤ N
  · refine ⟨k * h, mem_union_left _ (mem_image.mpr ⟨k, mem_range.mpr ?_, rfl⟩), ?_, ?_⟩
    · have := (Nat.le_div_iff_mul_le hh).mpr hk; omega
    · generalize h * k = M at hdm hkh; omega
    · generalize h * k = M at hdm hkh; omega
  · refine ⟨N, mem_union_right _ (mem_singleton_self _), hs, ?_⟩
    generalize h * k = M at hdm hkh; omega

lemma grid_floor {N h s : ℕ} (hh : 0 < h) (hs : s ≤ N) : ∃ p ∈ Pg N h, p ≤ s ∧ s < p + h := by
  refine ⟨(s / h) * h, mem_union_left _ (mem_image.mpr ⟨s / h, mem_range.mpr ?_, rfl⟩),
    Nat.div_mul_le_self s h, ?_⟩
  · have := Nat.div_le_div_right (c := h) hs; omega
  · have hdm := Nat.div_add_mod s h
    have hmod := Nat.mod_lt s hh
    have : s / h * h = h * (s / h) := Nat.mul_comm _ _
    generalize h * (s / h) = M at hdm this; omega

/-- The endpoint blocks `L × (L ∪ R)^(d-1)`. -/
def blk (n N h : ℕ) : Finset (Fin (n + 1) → ℕ) :=
  Fintype.piFinset (fun j => if j = 0 then range h else range h ∪ Ioc (N - h) N)

/-- The face-corner ruler `(L × (L ∪ R)^(d-1)) ∪ P^d` in dimension `d = n + 1`. -/
def con (n N h : ℕ) : Finset (Fin (n + 1) → ℤ) :=
  (blk n N h ∪ Fintype.piFinset (fun _ => Pg N h)).image (fun a j => (a j : ℤ))

lemma con_cover {n N h : ℕ} (hh : 1 ≤ h) (hhN : h ≤ N) (w : Fin (n + 1) → ℤ)
    (hw : ∀ j, |w j| ≤ N) (hw0 : 0 ≤ w 0) :
    ∃ x ∈ con n N h, ∃ y ∈ con n N h, x - y = w := by
  have H : ∀ j, ∃ pq : ℕ × ℕ, pq.1 ∈ Pg N h ∧
      pq.2 ∈ (if j = 0 then range h else range h ∪ Ioc (N - h) N) ∧
      (pq.1 : ℤ) - pq.2 = w j := by
    intro j
    have hj := abs_le.mp (hw j)
    by_cases hpos : 0 ≤ w j
    · obtain ⟨p, hp, h1, h2⟩ := grid_ceil (N := N) (s := (w j).toNat) hh (by omega)
      refine ⟨(p, p - (w j).toNat), hp, ?_, ?_⟩
      · have hq : p - (w j).toNat ∈ range h := mem_range.mpr (by omega)
        split_ifs
        · exact hq
        · exact mem_union_left _ hq
      · simp only
        have : ((w j).toNat : ℤ) = w j := Int.toNat_of_nonneg hpos
        push_cast [Nat.cast_sub h1]
        omega
    · have hj0 : j ≠ 0 := by rintro rfl; exact hpos hw0
      obtain ⟨p, hp, h1, h2⟩ := grid_floor (N := N) (s := N - (-w j).toNat) hh (by omega)
      refine ⟨(p, p + (-w j).toNat), hp, ?_, ?_⟩
      · simp only [hj0, ite_false]
        exact mem_union_right _ (mem_Ioc.mpr ⟨by omega, by omega⟩)
      · simp only
        have : ((-w j).toNat : ℤ) = -w j := Int.toNat_of_nonneg (by omega)
        push_cast
        omega
  choose pq hp hq hpq using H
  refine ⟨fun j => ((pq j).1 : ℤ), mem_image.mpr ⟨fun j => (pq j).1, mem_union_right _
    (Fintype.mem_piFinset.mpr fun j => hp j), rfl⟩,
    fun j => ((pq j).2 : ℤ), mem_image.mpr ⟨fun j => (pq j).2, mem_union_left _
    (Fintype.mem_piFinset.mpr fun j => hq j), rfl⟩, ?_⟩
  funext j
  exact hpq j

lemma con_isRuler {n N h : ℕ} (hh : 1 ≤ h) (hhN : h ≤ N) : IsRuler (n + 1) N (con n N h) := by
  constructor
  · intro a ha j
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    refine ⟨by positivity, ?_⟩
    simp only
    have : b j ≤ N := by
      rcases mem_union.mp hb with h1 | h1
      · have := Fintype.mem_piFinset.mp h1 j
        split_ifs at this
        · have := mem_range.mp this; omega
        · rcases mem_union.mp this with h2 | h2
          · have := mem_range.mp h2; omega
          · exact (mem_Ioc.mp h2).2
      · exact Pg_le (Fintype.mem_piFinset.mp h1 j)
    exact_mod_cast this
  · intro v hv
    by_cases h0 : 0 ≤ v 0
    · exact con_cover hh hhN v hv h0
    · obtain ⟨x, hx, y, hy, hxy⟩ := con_cover (n := n) hh hhN (-v)
        (fun j => by rw [Pi.neg_apply, abs_neg]; exact hv j) (by simp only [Pi.neg_apply]; omega)
      exact ⟨y, hy, x, hx, by rw [← neg_sub, hxy, neg_neg]⟩

lemma con_card (n N h : ℕ) :
    ((con n N h).card : ℝ) ≤ 2 ^ n * (h : ℝ) ^ (n + 1) + ((N / h : ℕ) + 2 : ℝ) ^ (n + 1) := by
  have h1 : (con n N h).card ≤ (blk n N h).card + (Pg N h).card ^ (n + 1) := by
    unfold con
    refine card_image_le.trans ((card_union_le _ _).trans ?_)
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  have h2 : (blk n N h).card ≤ h * (2 * h) ^ n := by
    unfold blk
    rw [Fintype.card_piFinset, Fin.prod_univ_succ]
    simp only [ite_true, Fin.succ_ne_zero, ite_false, card_range]
    refine Nat.mul_le_mul_left _ ?_
    calc ∏ i : Fin n, (range h ∪ Ioc (N - h) N).card ≤ ∏ _i : Fin n, (2 * h) :=
          prod_le_prod fun i _ => (card_union_le _ _).trans (by
            rw [card_range, Nat.card_Ioc]; omega)
      _ = (2 * h) ^ n := by rw [prod_const, card_univ, Fintype.card_fin]
  have h3 : (Pg N h).card ^ (n + 1) ≤ (N / h + 2) ^ (n + 1) := Nat.pow_le_pow_left (Pg_card N h) _
  have h4 : ((con n N h).card : ℝ) ≤ (h * (2 * h) ^ n : ℕ) + ((N / h + 2) ^ (n + 1) : ℕ) := by
    exact_mod_cast h1.trans (Nat.add_le_add h2 h3)
  refine h4.trans (le_of_eq ?_)
  push_cast
  ring

end Rulers

/-! ### Asymptotics and Eriksson's Conjecture 4.3 -/

section Asymptotics

open Filter Topology

lemma F_zero_le (N : ℕ) : F 0 N ≤ 1 := by
  have := F_le (fullbox_isRuler 0 N)
  simpa [Fintype.card_piFinset] using this

/-- The upper bound (2): for every `δ > 0`, eventually `F_d(N) ≤ (2^((d+1)/2) + δ) N^(d/2)`. -/
theorem F_upper (d : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (F d N : ℝ) / Real.sqrt N ^ d ≤ Real.sqrt 2 ^ (d + 1) + δ := by
  rcases d with _ | n
  · refine Eventually.of_forall fun N => ?_
    have h1 : (F 0 N : ℝ) ≤ 1 := by exact_mod_cast F_zero_le N
    have h2 : (1:ℝ) ≤ Real.sqrt 2 := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    simp only [pow_zero, div_one, zero_add, pow_one]
    linarith
  · set a : ℝ := Real.sqrt 2 ^ n with ha
    have hs2 : (1:ℝ) ≤ Real.sqrt 2 := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    have ha1 : 1 ≤ a := one_le_pow₀ hs2
    have ha0 : 0 < a := by linarith
    set κ : ℝ := a ^ (-(1:ℝ) / (n + 1)) with hκ
    have hκ0 : 0 < κ := Real.rpow_pos_of_pos ha0 _
    have hκ1 : κ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    have hκpow : κ ^ (n + 1) = a⁻¹ := by
      rw [hκ, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le]
      have : -(1:ℝ) / (n + 1) * ((n + 1 : ℕ) : ℝ) = -1 := by push_cast; field_simp
      rw [this, Real.rpow_neg_one]
    have h2a : (2:ℝ) ^ n = a ^ 2 := by
      rw [ha, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    let G : ℝ → ℝ := fun t => 2 ^ n * (κ + t) ^ (n + 1) + (κ⁻¹ + 2 * t) ^ (n + 1)
    have hG0 : G 0 = Real.sqrt 2 ^ (n + 1 + 1) := by
      have h22 : Real.sqrt 2 ^ (n + 1 + 1) = 2 * a := by
        rw [ha, pow_succ, pow_succ, mul_assoc, Real.mul_self_sqrt (by norm_num)]; ring
      show 2 ^ n * (κ + 0) ^ (n + 1) + (κ⁻¹ + 2 * 0) ^ (n + 1) = _
      rw [add_zero, mul_zero, add_zero, inv_pow, hκpow, inv_inv, h2a, h22]
      field_simp
      ring
    have hGc : Continuous G := by fun_prop
    have hlim : Tendsto (fun N : ℕ => (Real.sqrt N)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hGlim : Tendsto (fun N : ℕ => G (Real.sqrt N)⁻¹) atTop (𝓝 (G 0)) :=
      (hGc.tendsto 0).comp hlim
    have hev := (tendsto_order.1 hGlim).2 _ (lt_add_of_pos_right (G 0) hδ)
    filter_upwards [hev, eventually_ge_atTop 4] with N hN hN4
    rw [← hG0]
    refine le_trans ?_ hN.le
    have hN4' : (4:ℝ) ≤ N := by exact_mod_cast hN4
    set r := Real.sqrt N with hr
    have hr2 : (2:ℝ) ≤ r := by
      rw [hr, show (2:ℝ) = Real.sqrt 4 by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hN4'
    have hr0 : 0 < r := by linarith
    have hrN : r * r = N := Real.mul_self_sqrt (by positivity)
    set h := ⌈κ * r⌉₊ with hh
    have hkr : 0 < κ * r := mul_pos hκ0 hr0
    have hh1 : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hkr).ne'
    have hhN : h ≤ N := by
      rw [hh, Nat.ceil_le]
      nlinarith
    have hcard := con_card n N h
    have hF : (F (n + 1) N : ℝ) ≤ (con n N h).card := by
      exact_mod_cast F_le (con_isRuler (n := n) hh1 hhN)
    have hhup : (h : ℝ) ≤ κ * r + 1 := (Nat.ceil_lt_add_one hkr.le).le
    have hhlow : κ * r ≤ (h : ℝ) := Nat.le_ceil _
    have hhpos : (0:ℝ) < h := by exact_mod_cast hh1
    have hdiv : ((N / h : ℕ) : ℝ) ≤ r / κ := by
      refine Nat.cast_div_le.trans ?_
      rw [div_le_div_iff₀ hhpos hκ0, ← hrN]
      nlinarith
    have hb1 : (h : ℝ) ^ (n + 1) ≤ (κ * r + 1) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) hhup _
    have hb2 : (((N / h : ℕ) : ℝ) + 2) ^ (n + 1) ≤ (r / κ + 2) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hFle : (F (n + 1) N : ℝ) ≤ 2 ^ n * (κ * r + 1) ^ (n + 1) + (r / κ + 2) ^ (n + 1) := by
      have : (0:ℝ) ≤ 2 ^ n := by positivity
      nlinarith
    have hrpow : (0:ℝ) < r ^ (n + 1) := by positivity
    rw [div_le_iff₀ hrpow]
    refine hFle.trans (le_of_eq ?_)
    simp only [G]
    have e1 : κ * r + 1 = r * (κ + r⁻¹) := by field_simp
    have e2 : r / κ + 2 = r * (κ⁻¹ + 2 * r⁻¹) := by field_simp
    rw [e1, e2, mul_pow, mul_pow]
    ring

lemma one_sub_le_sqrt_div (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    2 * (1 - ε) ^ 2 ≤ 2 / (1 + 2 * ε) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg (mul_nonneg h0 h0) (by linarith : (0:ℝ) ≤ 3 - 2 * ε)]

/-- The lower bound for the normalised coefficient, valid for every `N ≥ 1`. -/
theorem F_lower_normalised (d N : ℕ) (hN : 1 ≤ N) :
    Real.sqrt 2 ^ d * (Real.sqrt 2 * (1 - Real.exp (-(d : ℝ) / 7682400))) ≤
      (F d N : ℝ) / Real.sqrt N ^ d := by
  set ε := Real.exp (-(d : ℝ) / 7682400) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := by
    rw [hε, Real.exp_le_one_iff]
    have : (0:ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by linarith)
  have hlow := F_lower d N hN
  rw [le_div_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ (two_ne_zero) (Nat.cast_nonneg _)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsN2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by linarith)
  have e : (Real.sqrt 2 ^ d * (Real.sqrt 2 * (1 - ε)) * Real.sqrt N ^ d) ^ 2 =
      (2 * (N : ℝ)) ^ d * (2 * (1 - ε) ^ 2) := by
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm d 2, pow_mul, pow_mul, hs2,
      hsN2, mul_pow]
    ring
  rw [e]
  have h1 : (2 * (N : ℝ)) ^ d ≤ (2 * N + 1) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) _
  have h2 := one_sub_le_sqrt_div ε hε0.le hε1
  have h3 : (2 * (N : ℝ) + 1) ^ d / (1 / 2 + ε) = (2 * N + 1) ^ d * (2 / (1 + 2 * ε)) := by
    field_simp
  rw [h3] at hlow
  calc (2 * (N : ℝ)) ^ d * (2 * (1 - ε) ^ 2) ≤ (2 * N + 1) ^ d * (2 / (1 + 2 * ε)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ ≤ _ := hlow

/-- The sharper lower bound in (3): `√2^d · √2/√(1+2ε) ≤ F_d(N)/N^(d/2)` for every `N ≥ 1`,
where `ε = exp(-d/7682400)`. -/
theorem F_lower_normalised_sharp (d N : ℕ) (hN : 1 ≤ N) :
    Real.sqrt 2 ^ d * (Real.sqrt 2 / Real.sqrt (1 + 2 * Real.exp (-(d : ℝ) / 7682400))) ≤
      (F d N : ℝ) / Real.sqrt N ^ d := by
  set ε := Real.exp (-(d : ℝ) / 7682400) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by linarith)
  have hq : 0 < Real.sqrt (1 + 2 * ε) := Real.sqrt_pos.mpr (by linarith)
  have hlow := F_lower d N hN
  rw [le_div_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ (two_ne_zero) (Nat.cast_nonneg _)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsN2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by linarith)
  have hq2 : Real.sqrt (1 + 2 * ε) ^ 2 = 1 + 2 * ε := Real.sq_sqrt (by linarith)
  have e : (Real.sqrt 2 ^ d * (Real.sqrt 2 / Real.sqrt (1 + 2 * ε)) * Real.sqrt N ^ d) ^ 2 =
      (2 * (N : ℝ)) ^ d * (2 / (1 + 2 * ε)) := by
    rw [mul_pow, mul_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm d 2, pow_mul, pow_mul, hs2,
      hsN2, hq2, mul_pow]
    ring
  rw [e]
  have h1 : (2 * (N : ℝ)) ^ d ≤ (2 * N + 1) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) _
  have h3 : (2 * (N : ℝ) + 1) ^ d / (1 / 2 + ε) = (2 * N + 1) ^ d * (2 / (1 + 2 * ε)) := by
    field_simp
  rw [h3] at hlow
  calc (2 * (N : ℝ)) ^ d * (2 / (1 + 2 * ε)) ≤ (2 * N + 1) ^ d * (2 / (1 + 2 * ε)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ _ := hlow

/-- **Eriksson's Conjecture 4.3, with the explicit rate.**  Suppose that for every dimension `d`
the limit `c_d = lim_{N→∞} F_d(N) / N^(d/2)` exists (as asserted in Eriksson's paper; the
repository proof's Section 5 gives an argument via the prime number theorem, which is not
formalized here and is therefore taken as the hypothesis `hc`).  Then
`0 ≤ √2 - c_d/2^(d/2) ≤ √2 exp(-d/7682400)` for every `d`, and `c_d / 2^(d/2) → √2`. -/
theorem eriksson_conjecture_4_3_of_limits_exist (c : ℕ → ℝ)
    (hc : ∀ d : ℕ, Tendsto (fun N : ℕ => (F d N : ℝ) / Real.sqrt N ^ d) atTop (𝓝 (c d))) :
    (∀ d : ℕ, 0 ≤ Real.sqrt 2 - c d / Real.sqrt 2 ^ d ∧
      Real.sqrt 2 - c d / Real.sqrt 2 ^ d ≤ Real.sqrt 2 * Real.exp (-(d : ℝ) / 7682400)) ∧
    Tendsto (fun d : ℕ => c d / Real.sqrt 2 ^ d) atTop (𝓝 (Real.sqrt 2)) := by
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hup : ∀ d, c d / Real.sqrt 2 ^ d ≤ Real.sqrt 2 := by
    intro d
    have hpow : 0 < Real.sqrt 2 ^ d := pow_pos hs0 d
    rw [div_le_iff₀ hpow]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have := le_of_tendsto (hc d) (F_upper d δ hδ)
    rw [pow_succ] at this
    linarith [mul_comm (Real.sqrt 2) (Real.sqrt 2 ^ d)]
  have hlow : ∀ d : ℕ, Real.sqrt 2 * (1 - Real.exp (-(d : ℝ) / 7682400)) ≤ c d / Real.sqrt 2 ^ d := by
    intro d
    have hpow : 0 < Real.sqrt 2 ^ d := pow_pos hs0 d
    rw [le_div_iff₀ hpow]
    have := ge_of_tendsto (hc d) ((eventually_ge_atTop 1).mono fun N hN =>
      F_lower_normalised d N hN)
    linarith
  refine ⟨fun d => ⟨by linarith [hup d], by linarith [hlow d]⟩, ?_⟩
  have hexp : Tendsto (fun d : ℕ => Real.exp (-(d : ℝ) / 7682400)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have : Tendsto (fun d : ℕ => (d : ℝ) / 7682400) atTop atTop :=
      Tendsto.atTop_div_const (by norm_num) tendsto_natCast_atTop_atTop
    convert tendsto_neg_atTop_atBot.comp this using 1
    funext d
    simp [neg_div]
  have hlowlim : Tendsto (fun d : ℕ => Real.sqrt 2 * (1 - Real.exp (-(d : ℝ) / 7682400)))
      atTop (𝓝 (Real.sqrt 2)) := by
    have := (tendsto_const_nhds (x := (1:ℝ))).sub hexp
    simpa using (tendsto_const_nhds (x := Real.sqrt 2)).mul this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlowlim tendsto_const_nhds hlow hup

/-- Conditional on the existence of `c_d`, the sharper lower half of (3):
`√2/√(1+2ε) ≤ c_d/2^(d/2)`. -/
theorem c_lower_sharp_of_limits_exist (c : ℕ → ℝ)
    (hc : ∀ d : ℕ, Tendsto (fun N : ℕ => (F d N : ℝ) / Real.sqrt N ^ d) atTop (𝓝 (c d)))
    (d : ℕ) :
    Real.sqrt 2 / Real.sqrt (1 + 2 * Real.exp (-(d : ℝ) / 7682400)) ≤
      c d / Real.sqrt 2 ^ d := by
  have hpow : 0 < Real.sqrt 2 ^ d := pow_pos (Real.sqrt_pos.mpr (by norm_num)) d
  rw [le_div_iff₀ hpow, mul_comm]
  exact ge_of_tendsto (hc d) ((eventually_ge_atTop 1).mono fun N hN =>
    F_lower_normalised_sharp d N hN)

end Asymptotics

end ErikssonHighDimensionalRulers
