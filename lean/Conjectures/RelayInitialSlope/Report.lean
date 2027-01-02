import Conjectures.RelayInitialSlope.Slope
import Conjectures.RelayInitialSlope.Binary

/-!
# Estimates for a binary report under a rare change of the input law

The input law is `(1 - α) P₀ + α P₁` and the report is a binary function of the relay block.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RelayInitialSlope

variable {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]

/-- The probability of a positive report given the input. -/
noncomputable def acc (V : 𝒳 → 𝒵 → ℝ) (J : 𝒵 → Bool) (x : 𝒳) : ℝ := ∑ z, if J z then V x z else 0

/-- The probability of a positive report together with the output `y`. -/
noncomputable def hit (P : 𝒳 → ℝ) (W : 𝒳 → 𝒴 → ℝ) (V : 𝒳 → 𝒵 → ℝ) (J : 𝒵 → Bool) (y : 𝒴) : ℝ :=
  ∑ x, P x * (W x y * acc V J x)

/-- The mixture of two laws. -/
def mix (α : ℝ) (P₀ P₁ : 𝒳 → ℝ) (x : 𝒳) : ℝ := (1 - α) * P₀ x + α * P₁ x

variable {W : 𝒳 → 𝒴 → ℝ} {V : 𝒳 → 𝒵 → ℝ} {P P₀ P₁ : 𝒳 → ℝ} {α : ℝ}

lemma mix_isLaw (h0 : 0 ≤ α) (h1 : α ≤ 1) (hP₀ : IsLaw P₀) (hP₁ : IsLaw P₁) :
    IsLaw (mix α P₀ P₁) where
  nonneg x := add_nonneg (mul_nonneg (by linarith) (hP₀.nonneg x)) (mul_nonneg h0 (hP₁.nonneg x))
  sum_one := by
    simp only [mix, sum_add_distrib, ← mul_sum, hP₀.sum_one, hP₁.sum_one]; ring

lemma out_mix (W : 𝒳 → 𝒴 → ℝ) (y : 𝒴) :
    out (mix α P₀ P₁) W y = (1 - α) * out P₀ W y + α * out P₁ W y := by
  simp only [out, mix, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma hit_mix (W : 𝒳 → 𝒴 → ℝ) (V : 𝒳 → 𝒵 → ℝ) (J : 𝒵 → Bool) (y : 𝒴) :
    hit (mix α P₀ P₁) W V J y = (1 - α) * hit P₀ W V J y + α * hit P₁ W V J y := by
  simp only [hit, mix, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma h2_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ h2 p :=
  div_nonneg (Real.binEntropy_nonneg h0 h1) (Real.log_pos (by norm_num)).le

lemma h2_le_one (p : ℝ) : h2 p ≤ 1 := by
  unfold h2
  rw [div_le_one (Real.log_pos (by norm_num))]
  exact Real.binEntropy_le_log_two

lemma cost_term {L S U M : ℝ} (h0 : 0 ≤ L) (h1 : L ≤ S) (h2 : L ≤ U) (h3 : S ≤ M) :
    L * Real.log (M / U) - (S - L) ≤ S * Real.log (M / S) := by
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    have hS : 0 ≤ S := by linarith
    have : 0 ≤ S * Real.log (M / S) := by
      rcases hS.eq_or_lt with h5 | h5
      · simp [← h5]
      · exact mul_nonneg hS (Real.log_nonneg (by rw [le_div_iff₀ h5]; linarith))
    linarith
  · have hS : 0 < S := by linarith
    have hU : 0 < U := by linarith
    have hM : 0 < M := by linarith
    have a1 : L * Real.log (M / S) ≤ S * Real.log (M / S) :=
      mul_le_mul_of_nonneg_right h1 (Real.log_nonneg (by rw [le_div_iff₀ hS]; linarith))
    have a2 := Real.one_sub_inv_le_log_of_pos (div_pos h hS)
    have a3 : Real.log (L / S) ≤ Real.log (U / S) :=
      Real.log_le_log (div_pos h hS) (div_le_div_of_nonneg_right h2 hS.le)
    have a4 : Real.log (M / S) = Real.log (M / U) + Real.log (U / S) := by
      rw [Real.log_div hM.ne' hS.ne', Real.log_div hM.ne' hU.ne', Real.log_div hU.ne' hS.ne']; ring
    have a5 : L * (1 - (L / S)⁻¹) = L - S := by field_simp
    have a6 := mul_le_mul_of_nonneg_left (a2.trans a3) h.le
    have a7 : L * Real.log (M / S) = L * Real.log (M / U) + L * Real.log (U / S) := by rw [a4]; ring
    linarith

section
variable (hV : IsChannel V) (J : 𝒵 → Bool)
include hV

lemma acc_nonneg (x : 𝒳) : 0 ≤ acc V J x :=
  sum_nonneg fun z _ => by split_ifs; exacts [(hV x).nonneg z, le_rfl]

lemma acc_le_one (x : 𝒳) : acc V J x ≤ 1 := by
  rw [← (hV x).sum_one]
  exact sum_le_sum fun z _ => by split_ifs; exacts [le_rfl, (hV x).nonneg z]

lemma hit_nonneg (hP : IsLaw P) (hW : IsChannel W) (y : 𝒴) : 0 ≤ hit P W V J y :=
  sum_nonneg fun x _ => mul_nonneg (hP.nonneg x) (mul_nonneg ((hW x).nonneg y) (acc_nonneg hV J x))

lemma hit_le_out (hP : IsLaw P) (hW : IsChannel W) (y : 𝒴) : hit P W V J y ≤ out P W y :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right ((hW x).nonneg y) (acc_le_one hV J x)) (hP.nonneg x)

lemma sum_hit (hW : IsChannel W) : ∑ y, hit P W V J y = ∑ x, P x * acc V J x := by
  unfold hit
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum, ← sum_mul, (hW x).sum_one, one_mul]

/-- The conditional entropy of the report given the input. -/
lemma reportNoise_eq (hP : IsLaw P) (hW : IsChannel W) :
    reportNoise P W V J = ∑ x, P x * h2 (acc V J x) := by
  have hp := triLaw_isLaw hP hW hV
  let c : 𝒳 → Bool → ℝ := fun x j => if j then acc V J x else 1 - acc V J x
  have hacc : ∀ x j, ∑ z, (if J z = j then V x z else 0) = c x j := fun x j => by
    cases j
    · simp only [c, Bool.false_eq_true, ite_false, acc]
      rw [← (hV x).sum_one, ← sum_sub_distrib]
      exact sum_congr rfl fun z _ => by cases J z <;> simp
    · simp only [c, ite_true, acc]
  have h1 : reportNoise P W V J =
      -∑ ω, triLaw P W V ω * Real.logb 2 (c ω.1 (J ω.2.2)) := by
    refine Hc_eq_cross hp (fun ω : 𝒳 × 𝒴 × 𝒵 => c ω.1 (J ω.2.2)) fun ω _ => ?_
    have e : mass (triLaw P W V) Prod.fst ω = P ω.1 := by
      rw [mass_eq_push, push_tri_fst hW hV]
    rw [e, ← hacc]
    unfold mass
    rw [Fintype.sum_prod_type, sum_eq_single ω.1]
    · simp only [Fintype.sum_prod_type, triLaw]
      have hy : ∀ y, ∑ z, (if ((fun ω : 𝒳 × 𝒴 × 𝒵 => J ω.2.2) ⋈ Prod.fst) (ω.1, y, z) =
          ((fun ω : 𝒳 × 𝒴 × 𝒵 => J ω.2.2) ⋈ Prod.fst) ω then P ω.1 * (W ω.1 y * V ω.1 z) else 0) =
          P ω.1 * (W ω.1 y * ∑ z, if J z = J ω.2.2 then V ω.1 z else 0) := fun y => by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun z _ => ?_
        by_cases h3 : J z = J ω.2.2 <;> simp [pr, h3]
      rw [sum_congr rfl fun y _ => hy y, ← mul_sum, ← sum_mul, (hW _).sum_one, one_mul]
    · intro x _ hx
      refine sum_eq_zero fun v _ => ite_eq_right fun h => hx ?_
      exact (Prod.ext_iff.1 h).2
    · simp
  rw [h1, ← sum_neg_distrib]
  simp only [triLaw, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  have hy : ∀ y, ∑ z, -(P x * (W x y * V x z) * Real.logb 2 (c x (J z))) =
      W x y * (P x * ∑ z, -(V x z * Real.logb 2 (c x (J z)))) := fun y => by
    rw [mul_sum, mul_sum]; exact sum_congr rfl fun z _ => by ring
  rw [sum_congr rfl fun y _ => hy y, ← sum_mul, (hW x).sum_one, one_mul]
  congr 1
  have h3 : ∑ z, -(V x z * Real.logb 2 (c x (J z))) =
      -(acc V J x * Real.logb 2 (c x true)) - (1 - acc V J x) * Real.logb 2 (c x false) := by
    have e1 := hacc x true
    have e2 := hacc x false
    change _ = acc V J x at e1
    change _ = 1 - acc V J x at e2
    rw [← e2, ← e1, sum_mul, sum_mul, ← sum_neg_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun z _ => by cases J z <;> simp
  rw [h3]
  unfold h2 Real.logb
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [c, Real.negMulLog, ite_true, Bool.false_eq_true, ite_false]; ring

/-- The conditional entropy of the report given the output, one positive term for each output. -/
lemma reportCost_ge (hP : IsLaw P) (hW : IsChannel W) :
    ∑ y, hit P W V J y * Real.logb 2 (out P W y / hit P W V J y) ≤ reportCost P W V J := by
  have hp := triLaw_isLaw hP hW hV
  let j : 𝒳 × 𝒴 × 𝒵 → Bool := fun ω => J ω.2.2
  let y : 𝒳 × 𝒴 × 𝒵 → 𝒴 := fun ω => ω.2.1
  have e1 : ∀ y₀, push (triLaw P W V) y y₀ = out P W y₀ := fun y₀ => by
    unfold push out
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, sum_eq_single y₀]
    · simp only [y, ite_true, triLaw, ← mul_sum, (hV x).sum_one, mul_one]
    · intro b _ hb; simp [y, hb]
    · simp
  have e2 : ∀ y₀, push (triLaw P W V) (j ⋈ y) (true, y₀) = hit P W V J y₀ := fun y₀ => by
    unfold push hit
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, sum_eq_single y₀]
    · rw [acc, mul_sum, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      by_cases h : J z <;> simp [pr, j, y, h, triLaw]
    · intro b _ hb; simp [pr, y, hb]
    · simp
  have h1 : reportCost P W V J = -∑ v, push (triLaw P W V) (j ⋈ y) v *
      Real.logb 2 (push (triLaw P W V) (j ⋈ y) v / push (triLaw P W V) y v.2) := by
    rw [sum_push (triLaw P W V) (j ⋈ y) fun v => Real.logb 2 (push (triLaw P W V) (j ⋈ y) v /
      push (triLaw P W V) y v.2)]
    exact Hc_eq hp j y
  rw [h1, ← sum_neg_distrib, Fintype.sum_prod_type, Fintype.sum_bool]
  have h2 : ∀ b y₀, 0 ≤ -(push (triLaw P W V) (j ⋈ y) (b, y₀) *
      Real.logb 2 (push (triLaw P W V) (j ⋈ y) (b, y₀) / push (triLaw P W V) y y₀)) := by
    intro b y₀
    have n1 := (push_isLaw hp (j ⋈ y)).nonneg (b, y₀)
    have n2 := (push_isLaw hp y).nonneg y₀
    rw [← mul_neg]
    refine mul_nonneg n1 (neg_nonneg.2 (Real.logb_nonpos (by norm_num) (div_nonneg n1 n2)
      (div_le_one_of_le₀ ?_ n2)))
    unfold push
    refine sum_le_sum fun ω _ => ?_
    by_cases h3 : y ω = y₀
    · simp only [pr_apply, h3, Prod.mk.injEq, and_true, ite_true]
      split_ifs; exacts [le_rfl, hp.nonneg ω]
    · simp [pr, h3]
  refine le_add_of_le_of_nonneg (sum_le_sum fun y₀ _ => le_of_eq ?_) (sum_nonneg fun y₀ _ => h2 _ _)
  rw [e1, e2, ← mul_neg, ← Real.logb_inv, inv_div]

/-- **The cost of the report**, written as in (10). On the outputs in `A` the alternative is not yet
visible, by a margin of `κ` bits. -/
lemma reportCost_mix_ge (hP₀ : IsLaw P₀) (hP₁ : IsLaw P₁) (hW : IsChannel W) (h0 : 0 < α) (h1 : α < 1)
    {A : 𝒴 → Prop} {κ : ℝ}
    (hA : ∀ y, A y → 0 < out P₁ W y → α * out P₁ W y * 2 ^ κ ≤ out P₀ W y) :
    α * κ * (∑ y, if A y then hit P₁ W V J y else 0) + α * Real.logb 2 (1 - α) -
      (∑ x, P₀ x * acc V J x) / Real.log 2 ≤ reportCost (mix α P₀ P₁) W V J := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine le_trans ?_ (reportCost_ge hV J (mix_isLaw h0.le h1.le hP₀ hP₁) hW)
  have c1 : 0 < 1 - α := by linarith
  have cl : Real.logb 2 (1 - α) ≤ 0 := Real.logb_nonpos (by norm_num) c1.le (by linarith)
  have key : ∀ y, α * κ * (if A y then hit P₁ W V J y else 0) +
      α * hit P₁ W V J y * Real.logb 2 (1 - α) - hit P₀ W V J y / Real.log 2 ≤
      hit (mix α P₀ P₁) W V J y * Real.logb 2 (out (mix α P₀ P₁) W y / hit (mix α P₀ P₁) W V J y) := by
    intro y
    have a1 := hit_nonneg hV J hP₁ hW y
    have a2 := hit_nonneg hV J hP₀ hW y
    have a3 := hit_le_out hV J hP₁ hW y
    have a4 := hit_le_out hV J hP₀ hW y
    have a5 := hit_le_out hV J (mix_isLaw h0.le h1.le hP₀ hP₁) hW y
    have t := cost_term (L := α * hit P₁ W V J y) (S := hit (mix α P₀ P₁) W V J y)
      (U := α * out P₁ W y) (M := out (mix α P₀ P₁) W y) (by positivity)
      (by rw [hit_mix]; nlinarith) (by nlinarith) a5
    have t2 : (α * hit P₁ W V J y * Real.log (out (mix α P₀ P₁) W y / (α * out P₁ W y)) -
        (hit (mix α P₀ P₁) W V J y - α * hit P₁ W V J y)) / Real.log 2 ≤
        hit (mix α P₀ P₁) W V J y *
          Real.logb 2 (out (mix α P₀ P₁) W y / hit (mix α P₀ P₁) W V J y) := by
      unfold Real.logb
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right t l2.le
    refine le_trans ?_ t2
    have e : (α * hit P₁ W V J y * Real.log (out (mix α P₀ P₁) W y / (α * out P₁ W y)) -
        (hit (mix α P₀ P₁) W V J y - α * hit P₁ W V J y)) / Real.log 2 =
        α * hit P₁ W V J y * Real.logb 2 (out (mix α P₀ P₁) W y / (α * out P₁ W y)) -
        (1 - α) * hit P₀ W V J y / Real.log 2 := by
      rw [hit_mix]; unfold Real.logb; ring
    rw [e]
    have a6 : (1 - α) * hit P₀ W V J y / Real.log 2 ≤ hit P₀ W V J y / Real.log 2 :=
      div_le_div_of_nonneg_right (by nlinarith) l2.le
    refine sub_le_sub ?_ a6
    by_cases hz : hit P₁ W V J y = 0
    · simp [hz]
    have b1 : 0 < hit P₁ W V J y := a1.lt_of_ne (Ne.symm hz)
    have b2 : 0 < out P₁ W y := b1.trans_le a3
    have b3 : 0 < α * out P₁ W y := by positivity
    have b4 : 0 ≤ out P₀ W y := a2.trans a4
    split_ifs with hAy
    · have h3 := hA y hAy b2
      have h4 : κ + Real.logb 2 (1 - α) ≤ Real.logb 2 (out (mix α P₀ P₁) W y / (α * out P₁ W y)) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (div_pos (by
          rw [out_mix]; nlinarith) b3), Real.rpow_add (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) c1, le_div_iff₀ b3, out_mix]
        nlinarith
      have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ α * hit P₁ W V J y by positivity)
      linarith
    · have h4 : 0 ≤ Real.logb 2 (out (mix α P₀ P₁) W y / (α * out P₁ W y)) :=
        Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ b3, out_mix]; nlinarith)
      have h5 : 0 ≤ α * hit P₁ W V J y := by positivity
      have h6 := mul_nonneg h5 h4
      have h7 := mul_nonneg h5 (neg_nonneg.2 cl)
      linarith
  refine le_trans ?_ (sum_le_sum fun y _ => key y)
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum, ← sum_div, sum_hit hV J hW,
    sum_hit hV J hW]
  have h5 : ∑ x, P₁ x * acc V J x ≤ 1 := by
    rw [← hP₁.sum_one]
    exact sum_le_sum fun x _ => mul_le_of_le_one_right (hP₁.nonneg x) (acc_le_one hV J x)
  have h6 := mul_le_mul_of_nonneg_left h5 h0.le
  nlinarith [mul_nonneg (sub_nonneg.2 h6) (neg_nonneg.2 cl)]

/-- The entropy of the report given the input under the mixture. -/
lemma reportNoise_mix_le (hP₀ : IsLaw P₀) (hP₁ : IsLaw P₁) (hW : IsChannel W) (h0 : 0 ≤ α)
    (h1 : α ≤ 1) : reportNoise (mix α P₀ P₁) W V J ≤ ∑ x, P₀ x * h2 (acc V J x) + α := by
  rw [reportNoise_eq hV J (mix_isLaw h0 h1 hP₀ hP₁) hW]
  have hn := fun x => h2_nonneg (acc_nonneg hV J x) (acc_le_one hV J x)
  have e : ∑ x, P₀ x * h2 (acc V J x) + α = ∑ x, (P₀ x * h2 (acc V J x) + α * P₁ x) := by
    rw [sum_add_distrib, ← mul_sum, hP₁.sum_one, mul_one]
  rw [e]
  refine sum_le_sum fun x _ => ?_
  have a1 := mul_nonneg (hP₀.nonneg x) (hn x)
  have a2 := mul_le_of_le_one_right (mul_nonneg h0 (hP₁.nonneg x)) (h2_le_one (acc V J x))
  unfold mix
  nlinarith

end

/-- **The loss of the mixture**, as in (9). -/
lemma dv_mix_le_alt {q₀ q₁ : 𝒴 → ℝ} (h0 : IsLaw q₀) (h1 : IsLaw q₁) {t : ℝ} (ht : 0 < t) {S : 𝒴 → ℝ}
    (hS : ∀ y, q₁ y ≠ 0 → q₁ y = q₀ y * 2 ^ S y) :
    dv (fun y => (1 - 2 ^ (-t)) * q₀ y + 2 ^ (-t) * q₁ y) q₀ ≤
      2 ^ (-t) * ∑ y, q₁ y * (1 + max (S y - t) 0) := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set α : ℝ := 2 ^ (-t) with hα
  have α0 : 0 < α := by positivity
  have α1 : α < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hm : ∑ y, ((1 - α) * q₀ y + α * q₁ y) = 1 := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, h0.sum_one, h1.sum_one]; ring
  have key : ∀ y, ((1 - α) * q₀ y + α * q₁ y) * Real.logb 2 (((1 - α) * q₀ y + α * q₁ y) / q₀ y) ≤
      (1 - α) * (((1 - α) * q₀ y + α * q₁ y - q₀ y) / Real.log 2) +
        α * (q₁ y * (1 + max (S y - t) 0)) := by
    intro y
    have n0 := h0.nonneg y
    have n1 := h1.nonneg y
    rcases n0.eq_or_lt with h | h
    · have : q₁ y = 0 := by
        by_contra hne
        have := hS y hne
        rw [← h, zero_mul] at this; exact hne this
      simp [← h, this]
    set r := ((1 - α) * q₀ y + α * q₁ y) / q₀ y with hr
    have e1 : (1 - α) * q₀ y + α * q₁ y = q₀ y * r := by rw [hr]; field_simp
    have e2 : ((1 - α) * q₀ y + α * q₁ y) * Real.logb 2 r =
        (1 - α) * (q₀ y * Real.logb 2 r) + α * (q₁ y * Real.logb 2 r) := by ring
    rw [e2]
    have r0 : 0 ≤ r := div_nonneg (by nlinarith) h.le
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith)) (mul_le_mul_of_nonneg_left ?_ α0.le)
    · rw [e1, show q₀ y * r - q₀ y = q₀ y * (r - 1) by ring, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ n0
      rcases r0.eq_or_lt with h3 | h3
      · have h4 : (1 - α) * q₀ y + α * q₁ y = 0 := by rw [e1, ← h3, mul_zero]
        have h5 : 0 < (1 - α) * q₀ y := mul_pos (by linarith) h
        have h6 := mul_nonneg α0.le n1
        linarith
      · exact logb_le_sub_one h3
    · by_cases hq : q₁ y = 0
      · simp [hq]
      refine mul_le_mul_of_nonneg_left ?_ n1
      have hS' := hS y hq
      have e3 : r = 1 - α + 2 ^ (S y - t) := by
        rw [hr, hS', sub_eq_add_neg (S y), Real.rpow_add (by norm_num), ← hα]; field_simp
      have h3 : r ≤ 2 ^ (1 + max (S y - t) 0) := by
        rw [e3, Real.rpow_add (by norm_num), Real.rpow_one]
        have a1 : (2 : ℝ) ^ (S y - t) ≤ 2 ^ max (S y - t) 0 :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_left _ _)
        have a2 : (1 : ℝ) ≤ 2 ^ max (S y - t) 0 := Real.one_le_rpow (by norm_num) (le_max_right _ _)
        linarith
      have h4 : 0 < r := by rw [e3]; have : (0 : ℝ) < 2 ^ (S y - t) := by positivity
                            linarith
      rwa [Real.logb_le_iff_le_rpow (by norm_num) h4]
  unfold dv
  refine (sum_le_sum fun y _ => key y).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, sum_sub_distrib, hm, h0.sum_one]
  simp

end RelayInitialSlope
