import Conjectures.RelayInitialSlope.Reference

/-!
# Two analytic estimates

A linear map controls another one on a polyhedral cone when its zeros there are zeros of the other
map. Relative entropies satisfy a weak triangle inequality.
-/

open Finset
open scoped Classical

namespace RelayInitialSlope

/-- On the cone of nonnegative vectors supported on `S`, the sum of the absolute values of finitely
many linear forms controls that of others, as soon as a common zero of the first ones in the cone is a
zero of the others. -/
theorem cone_bound {X I J : Type*} [Fintype X] [Fintype I] [Fintype J] (A : I → X → ℝ)
    (B : J → X → ℝ) (S : Finset X)
    (h : ∀ l : X → ℝ, (∀ x, 0 ≤ l x) → (∀ x ∉ S, l x = 0) → (∀ i, ∑ x, A i x * l x = 0) →
      ∀ j, ∑ x, B j x * l x = 0) :
    ∃ C, 0 ≤ C ∧ ∀ l : X → ℝ, (∀ x, 0 ≤ l x) → (∀ x ∉ S, l x = 0) →
      ∑ j, |∑ x, B j x * l x| ≤ C * ∑ i, |∑ x, A i x * l x| := by
  induction S using Finset.strongInduction with
  | H S ih =>
  let a : (X → ℝ) → ℝ := fun l => ∑ i, |∑ x, A i x * l x|
  let b : (X → ℝ) → ℝ := fun l => ∑ j, |∑ x, B j x * l x|
  have a0 : ∀ l, 0 ≤ a l := fun l => sum_nonneg fun _ _ => abs_nonneg _
  have ca : Continuous a := by fun_prop
  have cb : Continuous b := by fun_prop
  let D : Set (X → ℝ) := {l | IsLaw l} ∩ ⋂ x ∈ Sᶜ, {l | l x = 0}
  have cD : IsCompact D := isCompact_laws.inter_right (isClosed_biInter fun x _ =>
    isClosed_eq (continuous_apply x) continuous_const)
  have mD : ∀ l, l ∈ D ↔ IsLaw l ∧ ∀ x ∉ S, l x = 0 := fun l => by simp [D]
  by_cases hz : ∃ m ∈ D, a m = 0
  · -- a zero in the cone can be subtracted until a coordinate vanishes
    obtain ⟨m, hm, hm0⟩ := hz
    rw [mD] at hm
    have hA : ∀ i, ∑ x, A i x * m x = 0 := fun i =>
      abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 hm0 i (mem_univ i))
    have hB := h m hm.1.nonneg hm.2 hA
    choose! c c0 hcc using fun T (hT : T ⊂ S) => ih T hT fun l h1 h2 =>
      h l h1 fun x hx => h2 x fun hx' => hx (hT.1 hx')
    refine ⟨∑ T ∈ S.ssubsets, c T, sum_nonneg fun T hT => c0 T (mem_ssubsets.1 hT),
      fun l h1 h2 => ?_⟩
    have ne : (univ.filter fun x => 0 < m x).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hne
      have : ∑ x, m x ≤ 0 := sum_nonpos fun x hx => not_lt.1 (hne hx)
      rw [hm.1.sum_one] at this; linarith
    obtain ⟨x₀, hx₀, hmin⟩ := exists_min_image _ (fun x => l x / m x) ne
    have m0 : 0 < m x₀ := (mem_filter.1 hx₀).2
    set t := l x₀ / m x₀
    have hT : S.erase x₀ ⊂ S := erase_ssubset (by
      by_contra hx; exact m0.ne' (hm.2 x₀ hx))
    have k := hcc _ hT (fun x => l x - t * m x) (fun x => ?_) fun x hx => ?_
    · have e1 : ∀ i, ∑ x, A i x * (l x - t * m x) = ∑ x, A i x * l x := fun i => by
        have : ∀ x, A i x * (l x - t * m x) = A i x * l x - t * (A i x * m x) := fun x => by ring
        simp only [this, sum_sub_distrib, ← mul_sum, hA, mul_zero, sub_zero]
      have e2 : ∀ i, ∑ x, B i x * (l x - t * m x) = ∑ x, B i x * l x := fun i => by
        have : ∀ x, B i x * (l x - t * m x) = B i x * l x - t * (B i x * m x) := fun x => by ring
        simp only [this, sum_sub_distrib, ← mul_sum, hB, mul_zero, sub_zero]
      simp only [e1, e2] at k
      exact k.trans (mul_le_mul_of_nonneg_right (single_le_sum (f := c)
        (fun T hT => c0 T (mem_ssubsets.1 hT)) (mem_ssubsets.2 hT)) (a0 l))
    · rcases (hm.1.nonneg x).eq_or_lt with h3 | h3
      · rw [← h3]; simpa using h1 x
      · have := hmin x (by simp [h3])
        rw [le_div_iff₀ h3] at this
        linarith
    · by_cases h3 : x = x₀
      · subst h3; simp only [t]; field_simp; ring
      · have : x ∉ S := fun h4 => hx (mem_erase.2 ⟨h3, h4⟩)
        rw [h2 x this, hm.2 x this]; ring
  · push Not at hz
    -- otherwise compactness of the normalized cone suffices
    by_cases hne : D.Nonempty
    · obtain ⟨m, hm, hmin⟩ := cD.exists_isMinOn hne ca.continuousOn
      obtain ⟨m', hm', hmax⟩ := cD.exists_isMaxOn hne cb.continuousOn
      have am : 0 < a m := (a0 m).lt_of_ne (hz m hm).symm
      refine ⟨b m' / a m, div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) am.le, fun l h1 h2 => ?_⟩
      have s0 : 0 ≤ ∑ x, l x := sum_nonneg fun x _ => h1 x
      rcases s0.eq_or_lt with h3 | h3
      · have : ∀ x, l x = 0 := fun x =>
          (sum_eq_zero_iff_of_nonneg fun x _ => h1 x).1 h3.symm x (mem_univ x)
        simp [this]
      · set s := ∑ x, l x
        have hl : (fun x => l x / s) ∈ D := by
          rw [mD]
          exact ⟨⟨fun x => div_nonneg (h1 x) h3.le, by rw [← sum_div]; exact div_self h3.ne'⟩,
            fun x hx => by rw [h2 x hx, zero_div]⟩
        have k1 := isMinOn_iff.1 hmin _ hl
        have k2 := isMaxOn_iff.1 hmax _ hl
        have e1 : a (fun x => l x / s) = a l / s := by
          simp only [a, ← mul_div_assoc, ← sum_div, abs_div, abs_of_pos h3]
        have e2 : b (fun x => l x / s) = b l / s := by
          simp only [b, ← mul_div_assoc, ← sum_div, abs_div, abs_of_pos h3]
        rw [e1, le_div_iff₀ h3] at k1
        rw [e2, div_le_iff₀ h3] at k2
        change b l ≤ b m' / a m * a l
        rw [div_mul_eq_mul_div, le_div_iff₀ am]
        have b0 : 0 ≤ b m' := sum_nonneg fun _ _ => abs_nonneg _
        calc b l * a m ≤ b m' * s * a m := mul_le_mul_of_nonneg_right k2 am.le
          _ = b m' * (a m * s) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left k1 b0
    · refine ⟨0, le_rfl, fun l h1 h2 => ?_⟩
      have s0 : 0 ≤ ∑ x, l x := sum_nonneg fun x _ => h1 x
      rcases s0.eq_or_lt with h3 | h3
      · have : ∀ x, l x = 0 := fun x =>
          (sum_eq_zero_iff_of_nonneg fun x _ => h1 x).1 h3.symm x (mem_univ x)
        simp [this]
      · refine absurd ⟨fun x => l x / ∑ x, l x, (mD _).2 ⟨⟨fun x => div_nonneg (h1 x) h3.le, ?_⟩,
          fun x hx => by rw [h2 x hx, zero_div]⟩⟩ hne
        rw [← sum_div]; exact div_self h3.ne'

/-! ### Pointwise estimates in nats -/

/-- The function `t log t - t + 1`. -/
noncomputable def phi (t : ℝ) : ℝ := t * Real.log t - t + 1

/-- Its Bregman divergence. -/
noncomputable def breg (u w : ℝ) : ℝ := u * Real.log (u / w) - u + w

lemma breg_nonneg {u w : ℝ} (hu : 0 ≤ u) (hw : 0 < w) : 0 ≤ breg u w := by
  unfold breg
  rcases hu.eq_or_lt with rfl | hu
  · simp [hw.le]
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos hu hw)
    rw [inv_div] at h
    have h2 := mul_le_mul_of_nonneg_left h hu.le
    have h3 : u * (1 - w / u) = u - w := by field_simp
    linarith

/-- Fenchel duality for the Bregman divergence. -/
lemma mul_le_breg {u w s : ℝ} (hu : 0 ≤ u) (hw : 0 < w) :
    (u - w) * s ≤ breg u w + w * (Real.exp s - 1 - s) := by
  have h : 0 ≤ breg u (w * Real.exp s) := breg_nonneg hu (by positivity)
  unfold breg at *
  rcases hu.eq_or_lt with rfl | hu
  · simp only [zero_sub, zero_div, Real.log_zero, mul_zero] at h ⊢
    nlinarith
  · rw [Real.log_div hu.ne' (by positivity), Real.log_mul hw.ne' (by positivity), Real.log_exp] at h
    rw [Real.log_div hu.ne' hw.ne']
    nlinarith

lemma exp_sub_le {s E : ℝ} (hE : 1 ≤ E) (h : Real.exp s ≤ E) :
    Real.exp s - 1 - s ≤ s ^ 2 * E := by
  rcases le_total s 0 with h0 | h0
  · -- for nonpositive `s` the quadratic bound holds
    have h1 := Real.quadratic_le_exp_of_nonneg (neg_nonneg.2 h0)
    have h2 : Real.exp s ≤ 1 + s + s ^ 2 / 2 := by
      have h3 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
      have h4 : 0 < Real.exp s := Real.exp_pos s
      have h5 : 0 < 1 + s + s ^ 2 / 2 := by nlinarith [sq_nonneg (s + 1)]
      have h6 : 1 ≤ (1 + s + s ^ 2 / 2) * (1 + -s + (-s) ^ 2 / 2) := by nlinarith [sq_nonneg (s ^ 2)]
      have h7 : (1 + s + s ^ 2 / 2) * (1 + -s + (-s) ^ 2 / 2) ≤
        (1 + s + s ^ 2 / 2) * Real.exp (-s) := mul_le_mul_of_nonneg_left h1 h5.le
      have h8 : Real.exp s * Real.exp (-s) ≤ (1 + s + s ^ 2 / 2) * Real.exp (-s) := by
        rw [h3]; linarith
      exact le_of_mul_le_mul_right h8 (Real.exp_pos _)
    nlinarith [sq_nonneg s]
  · have h2 : 1 - s ^ 2 ≤ Real.exp (-s) * (1 + s) := by
      have h3 := Real.one_sub_le_exp_neg s
      nlinarith
    have h4 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
    have h5 : Real.exp s - 1 - s = Real.exp s * (1 - Real.exp (-s) * (1 + s)) := by
      rw [mul_sub, ← mul_assoc, h4]; ring
    rw [h5]
    calc Real.exp s * (1 - Real.exp (-s) * (1 + s)) ≤ Real.exp s * s ^ 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos s).le
      _ ≤ E * s ^ 2 := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring

lemma exp_mul_one_sub_le {l : ℝ} (h : 0 ≤ l) : Real.exp l * (1 - l) ≤ 1 - l ^ 2 / 2 := by
  let f : ℝ → ℝ := fun l => 1 - l ^ 2 / 2 - Real.exp l * (1 - l)
  have hd : ∀ t, HasDerivAt f (t * (Real.exp t - 1)) t := fun t => by
    have h1 := ((hasDerivAt_id t).pow 2).div_const 2 |>.const_sub 1
    have h2 := (Real.hasDerivAt_exp t).mul ((hasDerivAt_id t).const_sub 1)
    exact (h1.sub h2).congr_deriv (by simp; ring)
  have hm : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => by
      rw [(hd t).deriv]
      rw [interior_Ici] at ht
      exact mul_nonneg (le_of_lt ht) (sub_nonneg.2 (Real.one_le_exp (le_of_lt ht)))
  have := hm Set.self_mem_Ici h h
  simp only [f] at this
  norm_num at this
  linarith

lemma le_phi {w M : ℝ} (hw : 0 < w) (hM : 1 ≤ M) (h : w ≤ M) :
    w * Real.log w ^ 2 ≤ 2 * M * phi w := by
  set l := Real.log w with hl
  have e : Real.exp l = w := Real.exp_log hw
  have h0 : phi w = w * (Real.exp (-l) - 1 + l) := by
    have : w * Real.exp (-l) = 1 := by rw [← e, ← Real.exp_add]; simp
    unfold phi
    rw [← hl]; linear_combination -this
  rw [h0]
  have key : l ^ 2 ≤ 2 * M * (Real.exp (-l) - 1 + l) := by
    rcases le_total l 0 with h1 | h1
    · have h2 := Real.quadratic_le_exp_of_nonneg (neg_nonneg.2 h1)
      nlinarith [sq_nonneg l]
    · have h2 := Real.quadratic_le_exp_of_nonneg h1
      have h3 : 1 - l + l ^ 2 / 2 / M ≤ Real.exp (-l) := by
        have h4 : Real.exp l * Real.exp (-l) = 1 := by rw [← Real.exp_add]; simp
        have h5 : Real.exp l * (1 - l + l ^ 2 / 2 / M) ≤ 1 := by
          have h6 : Real.exp l * (l ^ 2 / 2 / M) ≤ l ^ 2 / 2 := by
            rw [e, mul_div_assoc', div_le_iff₀ (by linarith)]
            nlinarith [sq_nonneg l]
          have h7 := exp_mul_one_sub_le h1
          linarith
        nlinarith [Real.exp_pos l, Real.exp_pos (-l)]
      have h8 : l ^ 2 / 2 / M ≤ Real.exp (-l) - 1 + l := by linarith
      rw [div_le_iff₀ (by linarith)] at h8
      linarith
  nlinarith

end RelayInitialSlope
