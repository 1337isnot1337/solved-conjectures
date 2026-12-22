import Conjectures.GrinshpanPairDebt
import Conjectures.GrinshpanNear

/-!
# Closing the quadratic comparison

Use the disk shift with multiplier 3. At degree five, the pair (3,2)
already occurs among the pairs with a part equal to two. This case uses
the excess coefficient on that pair and needs no additional summand.
For larger degrees just one ordered pair with first part three suffices.
-/

namespace Grinshpan.Linear
open Finset PowerSeries Flow Flow.Radial Flow.Generating Flow.Milin
noncomputable section

variable {f : Series} {F : ℝ → Series} {G : ℕ → ℝ → Series} {d : ℕ → ℝ → ℂ}
  {z r : ℂ} {m : ℕ}

private theorem three (h : Approximates G d f) (hf : Major f koebe) (hr : ‖r‖ = 1)
    (he : r*coeff 2 f = (‖coeff 2 f‖:ℂ)) (hz : ‖z‖ = 1) (hm : 5 ≤ m) :
    debt f r z (m-3) ≤ pairLoss f r z 3 (m-3) + 2*((m:ℝ)-3)*delta f := by
  have hu : ‖z*part f r (m-3)‖ ≤ 1 := by
    rw [norm_mul,hz,one_mul]
    exact part_norm hf hr _
  have hh := shift_loss hu (part_norm hf hr 3) (by norm_num : (1:ℝ) < 3)
  have hd := third_loss h hr he
  rw [debt_eq _ _ _ (by omega),pair_eq _ _ _ (by decide) (by omega),
    Nat.cast_sub (by omega),Nat.cast_ofNat]
  have hn : (3:ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
  unfold delta
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hn),
    mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hn)]

private theorem paid (h : Approximates G d f) (hf : Major f koebe) (hr : ‖r‖ = 1)
    (he : r*coeff 2 f = (‖coeff 2 f‖:ℂ)) (hz : ‖z‖ = 1)
    (hm : 5 ≤ m) (ha : 13/8 ≤ ‖coeff 2 f‖) :
    13/4*debt f r z (m-1) + debt f r z (m-3) + ((m:ℝ)/4+3/2)*delta f ≤
      ‖coeff 2 f‖*pairs f r z m := by
  have ht := three h hf hr he hz hm
  have hx : (5:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ := debt_nonneg hf hr hz (m-1)
  have h₂ := debt_nonneg hf hr hz (m-2)
  have hd := delta_nonneg hf
  have hb : 0 ≤ 2*debt f r z (m-1) +
      2*(((m:ℝ)-2)*delta f + ‖coeff 2 f‖*debt f r z (m-2)) := by
    have : 0 ≤ (m:ℝ)-2 := by linarith
    positivity
  rcases hm.eq_or_lt with h₅|h₆
  · have hh := reserve hf h.normalized.2 hr he hz hm ∅ (by simp)
    rw [sum_empty,add_zero] at hh
    have hu := mul_le_mul ha hh hb (norm_nonneg _)
    subst m
    rw [show (5:ℕ)-3 = 2 by decide,pair_comm,pair_two he] at ht
    norm_num at ht hu ⊢
    norm_num at h₂
    linarith only [ht,hu,mul_nonneg (norm_nonneg (coeff 2 f)) h₂]
  have hh := reserve hf h.normalized.2 hr he hz hm {3} (by simp; omega)
  rw [sum_singleton] at hh
  have hp := pair_nonneg hf hr hz 3 (m-3)
  have hu := mul_le_mul ha hh (add_nonneg hb hp) (norm_nonneg _)
  linarith only [ht,hu,hp,mul_nonneg (norm_nonneg (coeff 2 f)) h₂,
    mul_nonneg (show 0 ≤ (m:ℝ)-2 by linarith) hd]

private theorem amount (hm : 5 ≤ m) :
    25/4*(m:ℝ)-23/2 ≤ coeff m (koebe^2) := by
  have hh := square_koebe (show 2 ≤ m by omega)
  have hx : (5:ℝ) ≤ m := by exact_mod_cast hm
  have hu := mul_nonneg (sq_nonneg ((m:ℝ)-5))
    (show 0 ≤ (m:ℝ)+10 by positivity)
  linarith only [hh,hx,hu]

theorem quadratic_near (h : DirectFlow F) (hm : 5 ≤ m)
    (ha : 13/8 ≤ ‖coeff 2 (F 0)‖) (ht : delta (F 0)*((m:ℝ)^2-1) ≤ 12) :
    Bound (F 0) 2 m := by
  obtain ⟨_,_,hh⟩ := h.approx 0 le_rfl
  obtain ⟨h₀,h₁⟩ := hh.normalized
  obtain ⟨r,hr,he⟩ := normalize (coeff 2 (F 0))
  have hf := direct_major h
  have hu : ∀ z : ℂ, ‖z‖ = 1 →
      1 * debt (F 0) r z m ≤ 1 * (coeff m (koebe^2) * delta (F 0) +
        ‖coeff 2 (F 0)‖ * pairs (F 0) r z m) := by
    intro z hz
    linarith only [quadratic_budget h hr he hz hm ht,paid hh hf hr he hz hm ha,
      mul_le_mul_of_nonneg_right (amount hm) (delta_nonneg hf)]
  rw [Bound,quadratic_coeff h₀ h₁ (by omega),real_two (by omega),koebe_first]
  simpa only [Complex.ofReal_one,one_mul,mul_one] using pair_test h₀ he hr hu

theorem quadratic (h : DirectFlow F) (hm : 2 ≤ m) : Bound (F 0) 2 m := by
  obtain ⟨⟨h₃,_⟩,h₄,_⟩ := small_bases h
  obtain ⟨h₀,h₁⟩ := h.normalized le_rfl
  have hs : m = 2 ∨ m = 3 ∨ m = 4 ∨ 5 ≤ m := by omega
  rcases hs with rfl|rfl|rfl|hl
  · exact two_diag h₀ h₁
  · exact h₃
  · exact h₄
  have hf := direct_major h
  rcases le_total 12 (delta (F 0)*((m:ℝ)^2-1)) with ht|ht
  · exact quadratic_far h₀ h₁ hf hm ht
  rcases le_total (13/8) ‖coeff 2 (F 0)‖ with ha|ha
  · exact quadratic_near h hl ha ht
  have hx : m = 5 := by
    by_contra hn
    have hu : (6:ℝ) ≤ m := by exact_mod_cast (by omega : 6 ≤ m)
    have hd : 3/8 ≤ delta (F 0) := by unfold delta; linarith only [ha]
    linarith only [ht,mul_le_mul hd (show 35 ≤ (m:ℝ)^2-1 by nlinarith)
      (by norm_num) (delta_nonneg hf)]
  subst m
  exact fifth h (by linarith only [ha])

end
end Grinshpan.Linear
