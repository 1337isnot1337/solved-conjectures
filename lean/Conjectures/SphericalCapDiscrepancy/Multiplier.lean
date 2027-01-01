import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The multipliers that remove a band of coefficients

`h y = (1 + y₊⁴)^{-1/2}` and the multipliers `ρ(z) = h((|z - c| - ℓ)/w)` and their
one-sided versions, with the derivative and growth bounds used for them.
-/

namespace SphericalCapDiscrepancy

open Real

/-- The positive part. -/
noncomputable def pp (y : ℝ) : ℝ := max y 0

lemma pp_nonneg (y : ℝ) : 0 ≤ pp y := le_max_right _ _

lemma hasDerivAt_pp_pow (k : ℕ) (y : ℝ) :
    HasDerivAt (fun y => pp y ^ (k + 2)) ((k + 2) * pp y ^ (k + 1)) y := by
  rcases lt_trichotomy y 0 with h | h | h
  · have e : (fun y => pp y ^ (k + 2)) =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with z hz
      have hz' : z < 0 := hz
      simp [pp, max_eq_right hz'.le]
    have : pp y = 0 := max_eq_right h.le
    rw [this, zero_pow (by omega), mul_zero]
    exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq e
  · subst h
    have h0 : pp 0 = 0 := max_self _
    rw [h0, zero_pow (by omega), mul_zero, hasDerivAt_iff_isLittleO]
    simp only [h0, zero_pow (show k + 2 ≠ 0 by omega), sub_zero, smul_zero]
    have h1 : (fun x : ℝ => x ^ (k + 2)) =o[nhds 0] fun x => x := by
      simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (show 1 < k + 2 by omega)
    refine (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x => ?_)).trans_isLittleO
        h1
    rw [one_mul, norm_pow, norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    rw [Real.norm_of_nonneg (pp_nonneg x), Real.norm_eq_abs]
    exact max_le (le_abs_self x) (abs_nonneg x)
  · have e : (fun y => pp y ^ (k + 2)) =ᶠ[nhds y] fun z => z ^ (k + 2) := by
      filter_upwards [Ioi_mem_nhds h] with z hz
      have hz' : 0 < z := hz
      simp [pp, max_eq_left hz'.le]
    have : pp y = y := max_eq_left h.le
    rw [this]
    have d := (hasDerivAt_pow (k + 2) y).congr_of_eventuallyEq e
    simpa using d

/-- The profile `(1 + y₊⁴)^{-1/2}`. -/
noncomputable def hp (y : ℝ) : ℝ := (√(1 + pp y ^ 4))⁻¹

/-- Its first derivative. -/
noncomputable def hp1 (y : ℝ) : ℝ := -2 * pp y ^ 3 * hp y ^ 3

/-- Its second derivative. -/
noncomputable def hp2 (y : ℝ) : ℝ := -6 * pp y ^ 2 * hp y ^ 3 + 12 * pp y ^ 6 * hp y ^ 5

lemma one_add_pp_pos (y : ℝ) : 0 < 1 + pp y ^ 4 := by
  have := pow_nonneg (pp_nonneg y) 4
  linarith

lemma hp_pos (y : ℝ) : 0 < hp y := inv_pos.2 (sqrt_pos.2 (one_add_pp_pos y))

lemma hp_sq (y : ℝ) : hp y ^ 2 * (1 + pp y ^ 4) = 1 := by
  unfold hp
  rw [inv_pow, sq_sqrt (one_add_pp_pos y).le, inv_mul_cancel₀ (one_add_pp_pos y).ne']

lemma hp_le_one (y : ℝ) : hp y ≤ 1 := by
  unfold hp
  refine inv_le_one_of_one_le₀ (one_le_sqrt.2 ?_)
  have := pow_nonneg (pp_nonneg y) 4
  linarith

lemma sq_mul_hp_le (y : ℝ) : pp y ^ 2 * hp y ≤ 1 := by
  have h1 : (pp y ^ 2 * hp y) ^ 2 ≤ 1 := by
    have := hp_sq y
    nlinarith [sq_nonneg (hp y)]
  have h0 : 0 ≤ pp y ^ 2 * hp y := mul_nonneg (sq_nonneg _) (hp_pos y).le
  nlinarith

lemma hasDerivAt_hp (y : ℝ) : HasDerivAt hp (hp1 y) y := by
  have h1 : HasDerivAt (fun y => 1 + pp y ^ 4) (4 * pp y ^ 3) y := by
    refine ((hasDerivAt_pp_pow 2 y).const_add 1).congr_deriv ?_
    norm_num
  have h2 := (h1.sqrt (one_add_pp_pos y).ne').inv (sqrt_pos.2 (one_add_pp_pos y)).ne'
  refine h2.congr_deriv ?_
  unfold hp1 hp
  have : √(1 + pp y ^ 4) ≠ 0 := (sqrt_pos.2 (one_add_pp_pos y)).ne'
  field_simp
  ring

lemma hasDerivAt_hp1 (y : ℝ) : HasDerivAt hp1 (hp2 y) y := by
  have h1 := (hasDerivAt_pp_pow 1 y).const_mul (-2)
  have h2 := (hasDerivAt_hp y).pow 3
  refine (h1.mul h2).congr_deriv ?_
  unfold hp2 hp1
  simp only [Pi.pow_apply]
  push_cast
  ring

lemma abs_hp1_le (y : ℝ) : |hp1 y| ≤ 2 * hp y := by
  have h0 := pp_nonneg y
  have h := hp_pos y
  have h1 : pp y ^ 3 * hp y ^ 2 ≤ 1 := by
    have a := sq_mul_hp_le y
    have b := hp_sq y
    have c : (pp y ^ 3 * hp y ^ 2) ^ 2 ≤ 1 := by
      have e : (pp y ^ 3 * hp y ^ 2) ^ 2 = (pp y ^ 2 * hp y) * (hp y ^ 2 * pp y ^ 4) * hp y := by
        ring
      rw [e]
      have d : hp y ^ 2 * pp y ^ 4 ≤ 1 := by nlinarith [sq_nonneg (hp y)]
      have b := (mul_le_of_le_one_left (by positivity) a).trans d
      exact (mul_le_of_le_one_left h.le b).trans (hp_le_one y)
    have : 0 ≤ pp y ^ 3 * hp y ^ 2 := by positivity
    nlinarith
  unfold hp1
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h0 3), abs_of_nonneg (pow_nonneg h.le 3)]
  norm_num
  have e : 2 * pp y ^ 3 * hp y ^ 3 = 2 * (pp y ^ 3 * hp y ^ 2) * hp y := by ring
  rw [e]
  have := mul_le_mul_of_nonneg_right h1 h.le
  linarith

lemma abs_hp2_le (y : ℝ) : |hp2 y| ≤ 18 * hp y ^ 2 := by
  have h0 := pp_nonneg y
  have h := hp_pos y
  have a := sq_mul_hp_le y
  have a0 : 0 ≤ pp y ^ 2 * hp y := by positivity
  have e : hp2 y = -6 * (pp y ^ 2 * hp y) * hp y ^ 2
      + 12 * (pp y ^ 2 * hp y) ^ 3 * hp y ^ 2 := by
    unfold hp2; ring
  have b : (pp y ^ 2 * hp y) ^ 3 ≤ 1 := pow_le_one₀ a0 a
  have b0 : 0 ≤ (pp y ^ 2 * hp y) ^ 3 := pow_nonneg a0 3
  have c := mul_le_mul_of_nonneg_right a (sq_nonneg (hp y))
  have d := mul_le_mul_of_nonneg_right b (sq_nonneg (hp y))
  have c0 := mul_nonneg a0 (sq_nonneg (hp y))
  have d0 := mul_nonneg b0 (sq_nonneg (hp y))
  rw [e, abs_le]
  constructor <;> nlinarith

lemma hp_ge (y : ℝ) : ((1 + pp y) ^ 2)⁻¹ ≤ hp y := by
  have h0 := pp_nonneg y
  unfold hp
  refine inv_anti₀ (sqrt_pos.2 (one_add_pp_pos y)) ?_
  rw [sqrt_le_left (by positivity)]
  nlinarith [pow_nonneg h0 2, pow_nonneg h0 3]

lemma hp_le (y : ℝ) : hp y ≤ 3 * ((1 + pp y) ^ 2)⁻¹ := by
  have h0 := pp_nonneg y
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h1 : (hp y * (1 + pp y) ^ 2) ^ 2 ≤ 3 ^ 2 := by
    have a := hp_sq y
    have b : (1 + pp y) ^ 4 ≤ 8 * (1 + pp y ^ 4) := by
      nlinarith [sq_nonneg (pp y - 1), sq_nonneg (pp y ^ 2 - 1), sq_nonneg (pp y + 1),
        mul_nonneg h0 (sq_nonneg (pp y - 1))]
    have c := mul_le_mul_of_nonneg_left b (sq_nonneg (hp y))
    nlinarith
  have h2 : 0 ≤ hp y * (1 + pp y) ^ 2 := mul_nonneg (hp_pos y).le (sq_nonneg _)
  nlinarith

lemma continuous_hp : Continuous hp :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_hp y).continuousAt

lemma continuous_hp2 : Continuous hp2 := by
  unfold hp2 pp
  have := continuous_hp
  fun_prop

lemma hp_of_nonpos {y : ℝ} (h : y ≤ 0) : hp y = 1 := by
  simp [hp, pp, max_eq_right h]

lemma hp1_of_nonpos {y : ℝ} (h : y ≤ 0) : hp1 y = 0 := by
  simp [hp1, pp, max_eq_right h]

lemma hp2_of_nonpos {y : ℝ} (h : y ≤ 0) : hp2 y = 0 := by
  simp [hp2, pp, max_eq_right h]

lemma hp_five_le : hp 5 ≤ 1 / 2 := by
  have h := hp_le 5
  have : pp 5 = 5 := by norm_num [pp]
  rw [this] at h
  norm_num at h
  linarith

lemma hp_antitone : Antitone hp := by
  intro a b hab
  unfold hp
  refine inv_anti₀ (sqrt_pos.2 (one_add_pp_pos a)) (sqrt_le_sqrt ?_)
  have := pow_le_pow_left₀ (pp_nonneg a) (max_le_max_right 0 hab) 4
  unfold pp at this ⊢
  linarith

/-- The growth bound: `h` at a `δ`-close argument is at least a fixed multiple. -/
lemma hp_growth {x y δ : ℝ} (hδ : 0 ≤ δ) (h : y ≤ x + δ) : hp x ≤ 3 * hp y * (1 + δ) ^ 2 := by
  have hx := pp_nonneg x
  have hy := pp_nonneg y
  have h1 : 1 + pp y ≤ (1 + pp x) * (1 + δ) := by
    have : pp y ≤ pp x + δ := by
      refine max_le (h.trans ?_) (by positivity)
      exact add_le_add (le_max_left _ _) le_rfl
    nlinarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : ((1 + pp x) ^ 2)⁻¹ ≤ ((1 + pp y) ^ 2)⁻¹ * (1 + δ) ^ 2 := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity), inv_mul_eq_div,
      div_le_iff₀ (by positivity)]
    calc (1 + pp y) ^ 2 ≤ ((1 + pp x) * (1 + δ)) ^ 2 := h2
      _ = (1 + δ) ^ 2 * (1 + pp x) ^ 2 := by ring
  calc hp x ≤ 3 * ((1 + pp x) ^ 2)⁻¹ := hp_le x
    _ ≤ 3 * (((1 + pp y) ^ 2)⁻¹ * (1 + δ) ^ 2) := by linarith
    _ ≤ 3 * (hp y * (1 + δ) ^ 2) := by
        have := mul_le_mul_of_nonneg_right (hp_ge y) (sq_nonneg (1 + δ))
        linarith
    _ = 3 * hp y * (1 + δ) ^ 2 := by ring

/-! ## The multipliers -/

/-- A multiplier profile of width `w`, as in estimate (10). -/
structure Mult (w : ℝ) where
  ρ : ℝ → ℝ
  ρ₁ : ℝ → ℝ
  ρ₂ : ℝ → ℝ
  der1 : ∀ z, HasDerivAt ρ (ρ₁ z) z
  der2 : ∀ z, HasDerivAt ρ₁ (ρ₂ z) z
  cont2 : Continuous ρ₂
  pos : ∀ z, 0 < ρ z
  le_one : ∀ z, ρ z ≤ 1
  bound1 : ∀ z, |ρ₁ z| ≤ 2 * ρ z / w
  bound2 : ∀ z, |ρ₂ z| ≤ 18 * ρ z ^ 2 / w ^ 2
  growth : ∀ z j, ρ z ≤ 3 * ρ j * (1 + |z - j| / w) ^ 2

variable {w : ℝ}

/-- The one-sided multiplier `h((ε (z - c) - ℓ)/w)` with `ε = ±1`. -/
noncomputable def oneSided (hw : 0 < w) (ε c ℓ : ℝ) (hε : |ε| = 1) : Mult w where
  ρ z := hp ((ε * (z - c) - ℓ) / w)
  ρ₁ z := hp1 ((ε * (z - c) - ℓ) / w) * (ε / w)
  ρ₂ z := hp2 ((ε * (z - c) - ℓ) / w) * (ε / w) * (ε / w)
  der1 z := by
    have d : HasDerivAt (fun z => (ε * (z - c) - ℓ) / w) (ε / w) z := by
      simpa using ((((hasDerivAt_id z).sub_const c).const_mul ε).sub_const ℓ).div_const w
    exact (hasDerivAt_hp _).comp z d
  der2 z := by
    have d : HasDerivAt (fun z => (ε * (z - c) - ℓ) / w) (ε / w) z := by
      simpa using ((((hasDerivAt_id z).sub_const c).const_mul ε).sub_const ℓ).div_const w
    exact ((hasDerivAt_hp1 _).comp z d).mul_const (ε / w)
  cont2 := by
    have := continuous_hp2
    fun_prop
  pos z := hp_pos _
  le_one z := hp_le_one _
  bound1 z := by
    rw [abs_mul, abs_div, hε, abs_of_pos hw, mul_one_div]
    exact div_le_div_of_nonneg_right (abs_hp1_le _) hw.le
  bound2 z := by
    rw [abs_mul, abs_mul, abs_div, hε, abs_of_pos hw, mul_assoc,
      show (1 / w) * (1 / w) = 1 / w ^ 2 by ring, mul_one_div]
    exact div_le_div_of_nonneg_right (abs_hp2_le _) (sq_nonneg w)
  growth z j := by
    refine hp_growth (by positivity) ?_
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hw.le
    have h : ε * (j - c) - ε * (z - c) ≤ |z - j| := by
      rw [← mul_sub, abs_sub_comm]
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul, hε, one_mul]
      exact le_of_eq (by ring_nf)
    linarith

/-- The two-sided multiplier `h((|z - c| - ℓ)/w)`, as `ρ₊ + ρ₋ - 1`. -/
noncomputable def twoSided (hw : 0 < w) (c ℓ : ℝ) (hℓ : 0 ≤ ℓ) : Mult w :=
  let P := oneSided hw 1 c ℓ abs_one
  let M := oneSided hw (-1) c ℓ (by simp)
  have side : ∀ z, (M.ρ z = 1 ∧ M.ρ₁ z = 0 ∧ M.ρ₂ z = 0 ∧ c ≤ z) ∨
      (P.ρ z = 1 ∧ P.ρ₁ z = 0 ∧ P.ρ₂ z = 0 ∧ z ≤ c) := by
    intro z
    rcases le_total c z with h | h
    · have a : (-1 * (z - c) - ℓ) / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
      refine Or.inl ⟨hp_of_nonpos a, ?_, ?_, h⟩
      · simp only [M, oneSided, hp1_of_nonpos a, zero_mul]
      · simp only [M, oneSided, hp2_of_nonpos a, zero_mul]
    · have a : (1 * (z - c) - ℓ) / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
      refine Or.inr ⟨hp_of_nonpos a, ?_, ?_, h⟩
      · simp only [P, oneSided, hp1_of_nonpos a, zero_mul]
      · simp only [P, oneSided, hp2_of_nonpos a, zero_mul]
  have val : ∀ z, P.ρ z + M.ρ z - 1 = hp ((|z - c| - ℓ) / w) := by
    intro z
    rcases side z with ⟨e, -, -, h⟩ | ⟨e, -, -, h⟩
    · rw [e, abs_of_nonneg (sub_nonneg.2 h)]
      simp only [P, oneSided, one_mul]
      ring
    · rw [e, abs_of_nonpos (sub_nonpos.2 h)]
      simp only [M, oneSided, neg_one_mul]
      ring
  { ρ := fun z => P.ρ z + M.ρ z - 1
    ρ₁ := fun z => P.ρ₁ z + M.ρ₁ z
    ρ₂ := fun z => P.ρ₂ z + M.ρ₂ z
    der1 := fun z => ((P.der1 z).add (M.der1 z)).sub_const 1
    der2 := fun z => (P.der2 z).add (M.der2 z)
    cont2 := P.cont2.add M.cont2
    pos := fun z => by rw [val]; exact hp_pos _
    le_one := fun z => by rw [val]; exact hp_le_one _
    bound1 := fun z => by
      rcases side z with ⟨e, e1, -, -⟩ | ⟨e, e1, -, -⟩
      · simpa [e, e1] using P.bound1 z
      · simpa [e, e1] using M.bound1 z
    bound2 := fun z => by
      rcases side z with ⟨e, -, e2, -⟩ | ⟨e, -, e2, -⟩
      · simpa [e, e2] using P.bound2 z
      · simpa [e, e2] using M.bound2 z
    growth := fun z j => by
      rw [val, val]
      refine hp_growth (by positivity) ?_
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hw.le
      have := abs_sub_abs_le_abs_sub (j - c) (z - c)
      rw [show j - c - (z - c) = j - z by ring, abs_sub_comm j z] at this
      linarith }

lemma twoSided_ρ (hw : 0 < w) (c ℓ : ℝ) (hℓ : 0 ≤ ℓ) (z : ℝ) :
    (twoSided hw c ℓ hℓ).ρ z = hp ((|z - c| - ℓ) / w) := by
  rcases le_total c z with h | h
  · have a : (-1 * (z - c) - ℓ) / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
    simp only [twoSided, oneSided, hp_of_nonpos a, abs_of_nonneg (sub_nonneg.2 h), one_mul]
    ring
  · have a : (1 * (z - c) - ℓ) / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
    simp only [twoSided, oneSided, hp_of_nonpos a, abs_of_nonpos (sub_nonpos.2 h), neg_one_mul]
    ring

/-- The two one-sided multipliers `1 - ρ` add up to the two-sided one. -/
lemma twoSided_split (hw : 0 < w) (c ℓ : ℝ) (hℓ : 0 ≤ ℓ) (z : ℝ) :
    1 - (twoSided hw c ℓ hℓ).ρ z = (1 - (oneSided hw 1 c ℓ abs_one).ρ z)
      + (1 - (oneSided hw (-1) c ℓ (by simp)).ρ z) := by
  simp only [twoSided]
  ring

end SphericalCapDiscrepancy
