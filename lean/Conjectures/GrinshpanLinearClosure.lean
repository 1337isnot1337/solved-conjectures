import Conjectures.GrinshpanQuadraticClosure

/-!
# Closing the one-part inequality

The two third differences retain the shifts of sizes one and two.
To control the remaining shift use both ordered pairs of size four
with the disk comparison at 3. The interpolation parameter is 1/3
through m = 16 and 53/30 thereafter. These constants and the elementary
third-difference budget replace the finite check of (7).
-/

namespace Grinshpan.Linear
open Finset PowerSeries Flow Flow.Radial Flow.Generating Flow.Milin
noncomputable section

variable {f : Series} {F : ℝ → Series} {G : ℕ → ℝ → Series} {d : ℕ → ℝ → ℂ}
  {z r : ℂ} {m : ℕ} {t : ℝ}

private def scale (m : ℕ) := ((m:ℝ)+17) / (3*((m:ℝ)-1))

private theorem amount (hm : 11 ≤ m) :
    scale m * coeff m (koebe^2) = ((m:ℝ)+1)*(m+17)/18*m := by
  have hx : (11:ℝ) ≤ m := by exact_mod_cast hm
  rw [scale,div_mul_eq_mul_div,div_eq_iff (by linarith : 3*((m:ℝ)-1) ≠ 0)]
  linear_combination (((m:ℝ)+17)/6) * square_koebe (show 2 ≤ m by omega)

private theorem constants (hm : 11 ≤ m)
    (ht : delta f*((m:ℝ)+17)*(m+1) ≤ 36) :
    ∃ t : ℝ, 1/3 ≤ t ∧ 3*t ≤ 8*(scale m * ‖coeff 2 f‖) ∧
      31/10-t ≤ 2*(scale m * ‖coeff 2 f‖) ∧
      31/10*t-3 ≤ 2*(scale m * ‖coeff 2 f‖)*‖coeff 2 f‖ ∧
      (15/2*(1+t)+27/4*t)*m ≤ scale m * coeff m (koebe^2) := by
  have hx : (11:ℝ) ≤ m := by exact_mod_cast hm
  have hh : delta f*((m:ℝ)+17) ≤ 3 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (m:ℝ)+1)
    linarith
  have ha : 47/25 ≤ ‖coeff 2 f‖ := by
    by_contra! he
    have hu : 3/25 < delta f := by unfold delta; linarith
    linarith only [hh,mul_le_mul hu.le (show 28 ≤ (m:ℝ)+17 by linarith)
      (by norm_num) (by linarith)]
  have hp : 0 < 3*((m:ℝ)-1) := by linarith
  have hb : 2/3 ≤ scale m * ‖coeff 2 f‖ := by
    rw [scale,div_mul_eq_mul_div,le_div_iff₀ hp]
    unfold delta at hh
    linarith
  rw [amount hm]
  rcases le_or_gt (m:ℝ) 16 with hs|hs
  · have hc : 7/5 ≤ scale m * ‖coeff 2 f‖ := by
      rw [scale,div_mul_eq_mul_div,le_div_iff₀ hp]
      unfold delta at hh
      linarith
    refine ⟨1/3,le_rfl,by linarith,by linarith,?_,?_⟩
    · linarith only [mul_le_mul hb ha (by norm_num) (by linarith)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  · have hi : 16 < m := by exact_mod_cast hs
    have hl : (17:ℝ) ≤ m := by exact_mod_cast (show 17 ≤ m by omega)
    refine ⟨53/30,by norm_num,by linarith,by linarith,?_,?_⟩
    · linarith only [mul_le_mul hb ha (by norm_num) (by linarith)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith

private theorem fourth (h : Approximates G d f) (hf : Major f koebe) (hr : ‖r‖ = 1)
    (he : r*coeff 2 f = (‖coeff 2 f‖:ℂ)) (hz : ‖z‖ = 1) (hm : 11 ≤ m) :
    debt f r z (m-4) ≤ 3/4*pairLoss f r z 4 (m-4) + 27/4*(m:ℝ)*delta f := by
  have hu : ‖z*part f r (m-4)‖ ≤ 1 := by
    rw [norm_mul,hz,one_mul]
    exact part_norm hf hr _
  have hh := shift_loss hu (part_norm hf hr 4) (by norm_num : (1:ℝ) < 3)
  have hd : loss (part f r 4) ≤ 9/2*delta f := fourth_loss h hf hr he
  rw [debt_eq _ _ _ (by omega),pair_eq _ _ _ (by decide) (by omega),
    Nat.cast_sub (by omega),Nat.cast_ofNat]
  have hn : (4:ℝ) ≤ m := by exact_mod_cast (by omega : 4 ≤ m)
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hn),
    mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hn),delta_nonneg hf]

private theorem both (hf : Major f koebe) (h₁ : coeff 1 f = 1) (hr : ‖r‖ = 1)
    (he : r*coeff 2 f = (‖coeff 2 f‖:ℂ)) (hz : ‖z‖ = 1) (hm : 11 ≤ m) :
    2*debt f r z (m-1) + 2*‖coeff 2 f‖*debt f r z (m-2) + 2*pairLoss f r z 4 (m-4) ≤
      pairs f r z m := by
  have hh := reserve hf h₁ hr he hz (show 5 ≤ m by omega) {4,m-4}
    (by intro i hi; simp only [mem_insert,mem_singleton] at hi; omega)
  rw [sum_insert (by simp; omega : (4:ℕ) ∉ ({m-4} : Finset ℕ)),sum_singleton,
    show m-(m-4) = 4 by omega,pair_comm f r z (m-4)] at hh
  have hx : (11:ℝ) ≤ m := by exact_mod_cast hm
  linarith only [hh,mul_nonneg (show 0 ≤ (m:ℝ)-2 by linarith) (delta_nonneg hf)]


private theorem near_bound (h : DirectFlow F) (hm : 11 ≤ m)
    (ht : delta (F 0)*((m:ℝ)+17)*(m+1) ≤ 36)
    (hr : ‖r‖ = 1) (he : r*coeff 2 (F 0) = (‖coeff 2 (F 0)‖:ℂ)) (hz : ‖z‖ = 1) :
    debt (F 0) r z m ≤ scale m * (coeff m (koebe^2)*delta (F 0) +
      ‖coeff 2 (F 0)‖*pairs (F 0) r z m) := by
  obtain ⟨_,_,ha⟩ := h.approx 0 le_rfl
  have hf := direct_major h
  have hd := delta_nonneg hf
  have hs := linear_scale hd ht
  have hs' : Real.sqrt (delta (F 0))*((m-1:ℕ):ℝ) ≤ 6 :=
    (mul_le_mul_of_nonneg_left (show ((m-1:ℕ):ℝ) ≤ m by exact_mod_cast Nat.sub_le m 1)
      (Real.sqrt_nonneg _)).trans hs
  obtain ⟨t,ht₀,ht₄,ht₁,ht₂,htw⟩ := constants hm ht
  have ht' : 0 ≤ t := by linarith only [ht₀]
  have hk : 0 ≤ scale m*‖coeff 2 (F 0)‖ := by linarith only [ht₀,ht₄]
  have h1 := linear_budget h hr he hz (show 5 ≤ m by omega) hs
  have h2 := linear_budget h hr he hz (show 5 ≤ m-1 by omega) hs'
  rw [Nat.cast_sub (by omega),Nat.cast_one,show m-1-1 = m-2 by omega,
    show m-1-2 = m-3 by omega,show m-1-3 = m-4 by omega] at h2
  have h4 := fourth ha hf hr he hz hm
  have hb := both hf ha.normalized.2 hr he hz hm
  linarith only [h1,mul_le_mul_of_nonneg_left h2 ht',mul_le_mul_of_nonneg_left h4 ht',
    mul_le_mul_of_nonneg_left hb hk,
    mul_le_mul_of_nonneg_right ht₁ (debt_nonneg hf hr hz (m-1)),
    mul_le_mul_of_nonneg_right ht₂ (debt_nonneg hf hr hz (m-2)),
    mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 3*t by linarith only [ht₀])
      (debt_nonneg hf hr hz (m-3)),
    mul_le_mul_of_nonneg_right ht₄ (pair_nonneg hf hr hz 4 (m-4)),
    mul_le_mul_of_nonneg_right htw hd,hd,mul_nonneg ht' hd]

theorem single (h : DirectFlow F) (hm : 2 ≤ m) : Single (F 0) m := by
  obtain ⟨h₀,h₁⟩ := h.normalized le_rfl
  have hf := direct_major h
  rcases le_or_gt m 10 with hx|hx
  · exact single_of_two h₀ h₁ hf hm hx (quadratic h hm)
  rcases le_total 36 (delta (F 0)*((m:ℝ)+17)*(m+1)) with ht|ht
  · exact single_far hf hm ht
  obtain ⟨r,hr,he⟩ := normalize (coeff 2 (F 0))
  have hu : ∀ z : ℂ, ‖z‖ = 1 →
      3*((m:ℝ)-1) * debt (F 0) r z m ≤ ((m:ℝ)+17) * (coeff m (koebe^2) * delta (F 0) +
        ‖coeff 2 (F 0)‖ * pairs (F 0) r z m) := by
    intro z hz
    have hn : (2:ℝ) ≤ m := by exact_mod_cast hm
    have hh := near_bound h (by omega : 11 ≤ m) ht hr he hz
    rw [scale,div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < 3*((m:ℝ)-1))] at hh
    rw [mul_comm]
    exact hh
  have hh := pair_test h₀ he hr hu
  push_cast at hh
  rw [Single,koebe_first]
  convert hh using 3
  ring

theorem single_all (h : DirectFlow F) : Split (F 0) :=
  fun _ hm => single h hm

end
end Grinshpan.Linear
