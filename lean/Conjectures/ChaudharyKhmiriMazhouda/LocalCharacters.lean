import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.Group.Units

/-!
# Local components of the twisted character

At a prime `p` the character sends `p` to `χ(p) p^(-8i)` for `p ≠ 3` and to `3^(-8i)` for `p = 3`.
It is trivial on the units of `ℤ_p` for `p ≠ 3`, and it is the quadratic character modulo three on
the units of `ℤ_3`. At infinity it is `x ↦ sign(x) |x|^(8i)`.
-/

namespace ChaudharyKhmiriMazhouda

/-- The value of the quadratic character at the prime `p`, with value one at `p = 3`. -/
noncomputable def signAt (p : ℕ) : Circle := if p % 3 = 2 then -1 else 1

lemma signAt_mul_self (p : ℕ) : signAt p * signAt p = 1 := by
  unfold signAt; split_ifs <;> simp

/-- The value of the local character at the uniformizer `p`. -/
noncomputable def weight (p : ℕ) : Circle := signAt p * Circle.exp (-(8 * Real.log p))

/-- The quadratic character modulo three on residues modulo `p`, trivial for `p ≠ 3`. -/
noncomputable def residueSign (p : ℕ) (y : ZMod p) : Circle := if p = 3 ∧ y.val = 2 then -1 else 1

lemma residueSign_mul (p : ℕ) {y z : ZMod p} (hy : y ≠ 0) (hz : z ≠ 0) :
    residueSign p (y * z) = residueSign p y * residueSign p z := by
  by_cases hp : p = 3
  · subst hp
    have h : ∀ y z : ZMod 3, y ≠ 0 → z ≠ 0 →
        ((y * z).val = 2 ↔ ¬(y.val = 2 ↔ z.val = 2)) := by decide
    have := h y z hy hz
    unfold residueSign
    by_cases h1 : y.val = 2 <;> by_cases h2 : z.val = 2 <;> simp_all
  · simp [residueSign, hp]

lemma residueSign_of_ne {p : ℕ} (hp : p ≠ 3) (y : ZMod p) : residueSign p y = 1 := by
  simp [residueSign, hp]

lemma residueSign_one (p : ℕ) : residueSign p 1 = 1 := by
  unfold residueSign
  rw [ite_eq_right]
  rintro ⟨rfl, h⟩
  revert h; decide

section

variable (p : ℕ) [hp : Fact p.Prime]

/-- The unit part `x p^(-v(x))` of a nonzero `p`-adic number. -/
noncomputable def unitPart (x : ℚ_[p]ˣ) : ℤ_[p] :=
  ⟨(x : ℚ_[p]) * (p : ℚ_[p]) ^ (-(x : ℚ_[p]).valuation), by
    change ‖(x : ℚ_[p]) * (p : ℚ_[p]) ^ (-(x : ℚ_[p]).valuation)‖ ≤ 1
    rw [norm_mul, Padic.norm_eq_zpow_neg_valuation x.ne_zero, Padic.norm_p_zpow, neg_neg,
      ← zpow_add₀ (by exact_mod_cast hp.out.ne_zero)]
    simp⟩

lemma unitPart_mul (x y : ℚ_[p]ˣ) : unitPart p (x * y) = unitPart p x * unitPart p y := by
  apply Subtype.ext
  rw [PadicInt.coe_mul]
  simp only [unitPart, Units.val_mul]
  rw [Padic.valuation_mul x.ne_zero y.ne_zero, neg_add,
    zpow_add₀ (by exact_mod_cast hp.out.ne_zero)]
  ring

lemma unitPart_one : unitPart p 1 = 1 := by
  apply Subtype.ext; simp [unitPart]

lemma toZMod_unitPart_ne (x : ℚ_[p]ˣ) : PadicInt.toZMod (unitPart p x) ≠ 0 := by
  have h : unitPart p x * unitPart p x⁻¹ = 1 := by
    rw [← unitPart_mul, mul_inv_cancel, unitPart_one]
  intro h0
  have h1 := congrArg PadicInt.toZMod h
  rw [map_mul, h0, zero_mul, map_one] at h1
  exact zero_ne_one h1

/-- The local component at `p`. -/
noncomputable def localPart : ℚ_[p]ˣ →* Circle where
  toFun x := weight p ^ (x : ℚ_[p]).valuation * residueSign p (PadicInt.toZMod (unitPart p x))
  map_one' := by simp [unitPart_one, residueSign_one]
  map_mul' x y := by
    rw [Units.val_mul, Padic.valuation_mul x.ne_zero y.ne_zero, zpow_add, unitPart_mul, map_mul,
      residueSign_mul p (toZMod_unitPart_ne p x) (toZMod_unitPart_ne p y)]
    exact mul_mul_mul_comm _ _ _ _

variable {p}

lemma valuation_eq_zero {x : ℚ_[p]ˣ} (hx : ‖(x : ℚ_[p])‖ = 1) : (x : ℚ_[p]).valuation = 0 := by
  rw [Padic.norm_eq_zpow_neg_valuation x.ne_zero,
    zpow_eq_one_iff_right₀ (by positivity) (by exact_mod_cast hp.out.ne_one)] at hx
  omega

lemma localPart_of_norm {x : ℚ_[p]ˣ} (hx : ‖(x : ℚ_[p])‖ = 1) :
    localPart p x = residueSign p (PadicInt.toZMod ⟨(x : ℚ_[p]), hx.le⟩) := by
  have h : unitPart p x = ⟨(x : ℚ_[p]), hx.le⟩ := by
    apply Subtype.ext; simp [unitPart, valuation_eq_zero hx]
  change weight p ^ (x : ℚ_[p]).valuation * _ = _
  rw [valuation_eq_zero hx, zpow_zero, one_mul, h]

/-- The local character is unramified away from three. -/
lemma localPart_unit (h3 : p ≠ 3) {x : ℚ_[p]ˣ} (hx : ‖(x : ℚ_[p])‖ = 1) : localPart p x = 1 := by
  rw [localPart_of_norm hx, residueSign_of_ne h3]

lemma toZMod_eq_one {e : ℤ_[p]} (he : ‖(e : ℚ_[p]) - 1‖ < 1) : PadicInt.toZMod e = 1 := by
  have h3 : e - 1 ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    exact he
  rwa [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h3

/-- The local character is trivial on `1 + pℤ_p`. -/
lemma localPart_near {x : ℚ_[p]ˣ} (hx : ‖(x : ℚ_[p]) - 1‖ < 1) : localPart p x = 1 := by
  have h1 : ‖(x : ℚ_[p])‖ = 1 := by
    have := Padic.add_eq_max_of_ne (p := p) (q := (x : ℚ_[p]) - 1) (r := 1)
      (by rw [norm_one]; exact hx.ne)
    rw [sub_add_cancel, norm_one, max_eq_right hx.le] at this
    exact this
  rw [localPart_of_norm h1]
  rw [toZMod_eq_one (e := ⟨(x : ℚ_[p]), h1.le⟩) hx, residueSign_one]

/-- The value at the uniformizer. -/
lemma localPart_p : localPart p (Units.mk0 (p : ℚ_[p]) (by exact_mod_cast hp.out.ne_zero)) =
    weight p := by
  have h : unitPart p (Units.mk0 (p : ℚ_[p]) (by exact_mod_cast hp.out.ne_zero)) = 1 := by
    apply Subtype.ext
    have h0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    simp [unitPart, h0]
  change weight p ^ (p : ℚ_[p]).valuation * _ = _
  rw [h, map_one, residueSign_one, Padic.valuation_p, zpow_one, mul_one]

end

/-- On an integer prime to three, the component at three is the quadratic character. -/
lemma localPart_three_int [Fact (Nat.Prime 3)] {n : ℤ} {x : ℚ_[3]ˣ} (hx : (x : ℚ_[3]) = n)
    (hn : ¬(3 : ℤ) ∣ n) : localPart 3 x = if n % 3 = 2 then -1 else 1 := by
  have h1 : ‖(x : ℚ_[3])‖ = 1 := by
    rw [hx]
    refine le_antisymm (Padic.norm_int_le_one n) (not_lt.1 fun h => hn ?_)
    exact_mod_cast (Padic.norm_intCast_lt_one_iff).1 h
  rw [localPart_of_norm h1]
  have h2 : (⟨(x : ℚ_[3]), h1.le⟩ : ℤ_[3]) = (n : ℤ_[3]) := by
    apply Subtype.ext; rw [PadicInt.coe_intCast]; exact hx
  rw [h2, map_intCast, residueSign]
  have h3 : ((n : ZMod 3).val = 2) ↔ n % 3 = 2 := by
    have := ZMod.val_intCast (n := 3) n
    push_cast at this; omega
  simp only [h3, true_and]

/-- The component at infinity, `sign(x) |x|^(8i)`. -/
noncomputable def realPart : ℝˣ →* Circle where
  toFun x := (if (x : ℝ) < 0 then -1 else 1) * Circle.exp (8 * Real.log |(x : ℝ)|)
  map_one' := by simp
  map_mul' x y := by
    rw [Units.val_mul, abs_mul, Real.log_mul (abs_ne_zero.2 x.ne_zero) (abs_ne_zero.2 y.ne_zero),
      mul_add, Circle.exp_add, mul_mul_mul_comm]
    congr 1
    rcases lt_or_gt_of_ne x.ne_zero with hx | hx <;> rcases lt_or_gt_of_ne y.ne_zero with hy | hy
    · simp [hx, hy, (mul_pos_of_neg_of_neg hx hy).not_gt]
    · simp [hx, hy.not_gt, mul_neg_of_neg_of_pos hx hy]
    · simp [hx.not_gt, hy, mul_neg_of_pos_of_neg hx hy]
    · simp [hx.not_gt, hy.not_gt, (mul_pos hx hy).not_gt]

lemma realPart_apply (x : ℝˣ) : realPart x =
    (if (x : ℝ) < 0 then -1 else 1) * Circle.exp (8 * Real.log |(x : ℝ)|) := rfl

lemma continuous_realPart : Continuous realPart := by
  refine continuous_of_continuousAt_one _ ?_
  have h1 : ∀ᶠ x : ℝˣ in nhds 1, (0 : ℝ) < x :=
    (Units.continuous_val.continuousAt (x := (1 : ℝˣ))).eventually_const_lt (by simp)
  have h2 : ContinuousAt (fun x : ℝˣ => Circle.exp (8 * Real.log |(x : ℝ)|)) 1 := by
    refine Circle.exp.continuous.continuousAt.comp (ContinuousAt.mul continuousAt_const ?_)
    exact ((continuous_abs.comp Units.continuous_val).continuousAt).log (by simp)
  refine h2.congr (h1.mono fun x hx => ?_)
  simp only [realPart_apply, ite_eq_right hx.not_gt, one_mul]

end ChaudharyKhmiriMazhouda
