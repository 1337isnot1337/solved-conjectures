import Conjectures.DeepIntersectingShadows.Transfer
import Conjectures.DeepIntersectingShadows.FullStar
import Conjectures.DeepIntersectingShadows.Large

/-!
# Theorem 4: two steps in the shadow
-/

open Finset

namespace DeepIntersectingShadows

/-- The bound `v` holds for the score with the premium `z` on the first `t + 2 i` coordinates. This
says that the maximum `Q i z` of the written proof is at most `v`. -/
def QLe (t r k i : ℕ) (z v : ℝ) : Prop := ∀ T, Adm t (range (t + 2 * i)) T → Shifted T →
  pr t (r + t) k (2 * r + 1 - 2 * i) (t + 2 * i - 1) z T ≤ v

/-- Inequality (14): the average edit at a central stage. -/
theorem qLe_average {t r k i : ℕ} (ht : 1 ≤ t) (hi : i + 1 ≤ r) {z v : ℝ}
    (hv : QLe t r k i 0 v) :
    QLe t r k (i + 1) z (v + max 0
      ((c t r k (i + 1) : ℝ) - c t r k i + (t + 2 * i + 1).choose (i + 1) * z)) := by
  intro T hT hs
  obtain ⟨T', h1, h2, h3⟩ := step_mid (k := k) ht hi hT hs
  obtain ⟨T'', h4, h5, h6⟩ := step_off (k := k) ht (by omega : i ≤ r) h1 h2
  have h7 := hv T'' h4 h5
  rw [pr, zero_mul, add_zero] at h7
  have hP : (0 : ℝ) < (t + 2 * i + 1).choose (i + 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have h8 : (#(mid t (t + 2 * i + 1) T) : ℝ) ≤ (t + 2 * i + 1).choose (i + 1) := by
    exact_mod_cast card_mid_le t i T
  have h3' : ((t + 2 * i + 1).choose (i + 1) : ℝ) * (W (r + t) k (2 * r + 1 - 2 * (i + 1)) T -
      W (r + t) k (2 * r - 2 * i) T') ≤
        #(mid t (t + 2 * i + 1) T) * (c t r k (i + 1) - c t r k i) := by exact_mod_cast h3
  have h6' : (W (r + t) k (2 * r - 2 * i) T' : ℝ) ≤ W (r + t) k (2 * r + 1 - 2 * i) T'' := by
    exact_mod_cast h6
  rw [pr, show t + 2 * (i + 1) - 1 = t + 2 * i + 1 by omega]
  set P : ℝ := ((t + 2 * i + 1).choose (i + 1) : ℝ)
  set d : ℝ := (#(mid t (t + 2 * i + 1) T) : ℝ)
  set σ : ℝ := (c t r k (i + 1) : ℝ) - c t r k i + P * z with hσ
  have hd : 0 ≤ d := by positivity
  have h9 : d * σ ≤ P * max 0 σ :=
    (mul_le_mul_of_nonneg_left (le_max_right 0 σ) hd).trans
      (mul_le_mul_of_nonneg_right h8 (le_max_left 0 σ))
  refine le_of_mul_le_mul_left ?_ hP
  have h10 := mul_le_mul_of_nonneg_left (h6'.trans h7) hP.le
  rw [hσ] at h9 ⊢
  linarith

/-- **The transfer lemma (15).** Put `h = r - i`, `U = cu h k + z` and `V = cu h k + df h k - z`. If
`i V ≤ (i + t - 1) U` and `U ≤ V`, the loss at stage `i` is passed to the premium at stage
`i - 1`. -/
theorem qLe_transfer {t r k i : ℕ} (ht : 1 ≤ t) (hi : 2 ≤ i) (hir : i ≤ r) {z v U V : ℝ}
    (hUd : U = cu (r - i) k + z) (hVd : V = cu (r - i) k + df (r - i) k - z)
    (hU : 0 < U) (hUV : U ≤ V) (hσ : V * i ≤ U * (i + (t - 1 : ℕ)))
    (hv : QLe t r k (i - 1)
      ((2 * i + (t - 1 : ℕ) - 1) * ((i + (t - 1 : ℕ)) * U - i * V) / (i * (i + (t - 1 : ℕ)))) v) :
    QLe t r k i z v := by
  intro T hT hs
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  obtain ⟨w1, w2⟩ := wt_central (t := t) (k := k) (i := j + 1) (r := r) hir
  have e1 : 2 * r + 1 - 2 * (j + 2) = 2 * (r - (j + 1 + 1)) + 1 := by omega
  have hU' : (wt (r + t) k (2 * (r - (j + 1 + 1)) + 1) (t + (j + 2)) : ℝ) + z = U := by
    rw [hUd, show t + (j + 2) = t + (j + 1) + 1 by ring, w1]
  have hV' : (wt (r + t) k (2 * (r - (j + 1 + 1)) + 1) (t + (j + 2) - 1) : ℝ) - z = V := by
    rw [hVd, show t + (j + 2) - 1 = t + (j + 1) by omega, w2]; push_cast; ring
  have h := transfer_aux (t := t) (i := j + 2) (q := t + 2 * j + 1) (a := r + t) (k := k)
    (N := 2 * (r - (j + 1 + 1)) + 1) (z := z) (v := v) ht hi (by omega) (by omega)
    (by rw [hU']; exact hU) (by rw [hU', hV']; exact hUV) (by rw [hU', hV']; exact hσ)
    (fun T' h1 h2 => by
      rw [hU', hV']
      have h3 := hv T' (by rwa [show t + 2 * (j + 2 - 1) = t + 2 * j + 1 + 1 by omega]) h2
      rwa [show 2 * r + 1 - 2 * (j + 2 - 1) = 2 * (r - (j + 1 + 1)) + 1 + 2 by omega,
        show t + 2 * (j + 2 - 1) - 1 = t + 2 * j + 1 by omega] at h3)
    (T₀ := T) (by rwa [show t + 2 * j + 1 + 3 = t + 2 * (j + 2) by ring]) hs
  rwa [e1, show t + 2 * (j + 2) - 1 = t + 2 * j + 1 + 2 by omega]

/-- The largest score is `Q r 0`. -/
lemma g_le_of_qLe {t r k : ℕ} (ht : 1 ≤ t) (hk : k ≤ r + 1) {v : ℝ} (h : QLe t r k r 0 v) :
    (g (2 * r + t + 1) r k : ℝ) ≤ v := by
  obtain ⟨T, hT, hW⟩ := (isGreatest_admissible (r := r) (k := k) ht hk).1
  rw [← W_full] at hW
  obtain ⟨F, h1, h2, h3, -⟩ := exists_shifted (fun _ => 0) (by simp) T hT
  have h4 : W (r + t) k 0 F = g (2 * r + t + 1) r k := by rw [← hW, W, W, h3]
  rw [← h4]
  obtain ⟨T', h5, h6, h7⟩ := step_off (k := k) (i := r) ht le_rfl
    (by rwa [show t + 2 * r + 1 = 2 * r + t + 1 by ring]) h2
  have h8 := h T' h5 h6
  rw [pr, zero_mul, add_zero] at h8
  rw [show 2 * r - 2 * r = 0 by omega] at h7
  exact le_trans (by exact_mod_cast h7) h8

lemma qLe_mono {t r k i : ℕ} {z z' v : ℝ} (hz : z ≤ z') (h : QLe t r k i z' v) :
    QLe t r k i z v := fun T hT hs => by
  refine le_trans ?_ (h T hT hs)
  rw [pr, pr]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hz (by positivity)) _

section two

/-- The central values for `k = 2`. -/
lemma two_values (h : ℕ) : cu h 2 = df h 1 ∧ ((h : ℤ) + 3) * df h 2 = 2 * h * df h 1 := by
  refine ⟨by rw [cu_succ, cu_one, zero_add], ?_⟩
  have h1 := df_mul h 1
  have h2 := df_mul h 2
  have h3 := ch_mul (2 * h + 1) ((h : ℤ) + 2)
  rw [show (h : ℤ) + 2 - 1 = h + 1 by ring] at h3
  push_cast at h1 h2 h3
  have h4 : ((h : ℤ) + 2) * ((h + 3) * df h 2) = (h + 2) * (2 * h * df h 1) := by
    linear_combination (h + 2 : ℤ) * h2 + 4 * h3 - 2 * h * h1
  exact mul_left_cancel₀ (by positivity : (h : ℤ) + 2 ≠ 0) h4

/-- The sign of the increments for `k = 2`. -/
lemma two_sign {t r i : ℕ} (ht : 1 ≤ t) (hi : i + 1 ≤ r) :
    (c t r 2 (i + 1) < c t r 2 i ↔
      ((t : ℤ) - 1) * (r - (i + 1) + 3) < 2 * (i + 1) * (r - (i + 1))) := by
  rw [(c_step_sign hi ht).2, (two_values _).1]
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [show i + 1 + h - (i + 1) = h by omega]
  have h1 := (two_values h).2
  have h2 := df_one_pos h
  have h3 : (0 : ℤ) < h + 3 := by positivity
  rw [← mul_lt_mul_iff_right₀ h3, Nat.cast_sub ht]
  have e : ((h : ℤ) + 3) * ((i + 1 : ℕ) * df h 2) = (2 * (i + 1) * h) * df h 1 := by
    push_cast; linear_combination ((i : ℤ) + 1) * h1
  rw [e, show ((h : ℤ) + 3) * ((t - (1 : ℕ)) * df h 1) = ((t - 1) * (h + 3)) * df h 1 by push_cast; ring,
    mul_lt_mul_iff_left₀ h2]
  push_cast
  rw [show (i : ℤ) + 1 + h - (i + 1) = h by ring]

/-- The first central values `u` and `v - u` for `k = 2`. -/
lemma two_first : (cu 0 2 = 1 ∧ df 0 2 = 0) ∧ (cu 1 2 = 2 ∧ df 1 2 = 1) ∧
    (cu 2 2 = 5 ∧ df 2 2 = 4) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (by decide : ch 1 1 - ch 1 2 = 1)
  · exact (by decide : ch 1 2 - ch 1 3 = 0)
  · exact (by decide : ch 3 2 - ch 3 3 = 2)
  · exact (by decide : ch 3 3 - ch 3 4 = 1)
  · exact (by decide : ch 5 3 - ch 5 4 = 5)
  · exact (by decide : ch 5 4 - ch 5 5 = 4)

/-- The premium passed to stage `r - 1`. -/
noncomputable def z₁ (T r : ℝ) : ℝ := T * (2 * r + T - 1) / (r * (r + T))

/-- The number that decides the sign of the loss at stage `r - 1`. -/
noncomputable def hh (T r : ℝ) : ℝ := 2 * T - r + 1 + (2 * r + T - 2) * z₁ T r

/-- The premium passed to stage `r - 2`. -/
noncomputable def z₂ (T r : ℝ) : ℝ := (2 * r + T - 3) / ((r - 1) * (r + T - 1)) * max 0 (hh T r)

lemma z₁_bound {T r : ℝ} (hT : 1 ≤ T) (hr : 4 * T ≤ r) : 0 ≤ z₁ T r ∧ 2 * z₁ T r ≤ 1 := by
  have hr0 : 0 < r := by linarith
  have h1 : 0 < r * (r + T) := by positivity
  refine ⟨div_nonneg (mul_nonneg (by linarith) (by linarith)) h1.le, ?_⟩
  rw [z₁, ← mul_div_assoc, div_le_one h1]
  nlinarith

/-- The first two stages pass at most the premium `z₂` to stage `r - 2`. -/
lemma two_stages {T r : ℕ} (hT : 1 ≤ T) (hr : 4 * T ≤ r) (hr3 : 3 ≤ r) {v : ℝ}
    (h : QLe (T + 1) r 2 (r - 2) (z₂ T r) v) (h0 : 0 ≤ z₂ T r) : QLe (T + 1) r 2 r 0 v := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, -⟩ := two_first
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hr' : (4 : ℝ) * T ≤ r := by exact_mod_cast hr
  have hr3' : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  obtain ⟨b1, b2⟩ := z₁_bound hT' hr'
  have hc1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
  refine qLe_transfer (U := 1) (V := 1) (by omega) (by omega) le_rfl (by simp [a1]) (by simp [a1, a2])
    one_pos le_rfl (by rw [one_mul, one_mul]; have : (0 : ℝ) ≤ (T + 1 - 1 : ℕ) := by positivity
                       linarith) ?_
  have e1 : (2 * (r : ℝ) + (T + 1 - 1 : ℕ) - 1) * ((r + (T + 1 - 1 : ℕ)) * 1 - r * 1) /
      (r * (r + (T + 1 - 1 : ℕ))) = z₁ T r := by
    rw [show T + 1 - 1 = T by omega, z₁]; congr 1; ring
  rw [e1]
  have hs : ((r - 1 : ℕ) + T : ℝ) * (2 + z₁ T r) - (r - 1 : ℕ) * (3 - z₁ T r) = hh T r := by
    rw [hc1, hh]; ring
  have hr1 : r - (r - 1) = 1 := by omega
  rcases le_or_gt 0 (hh T r) with hH | hH
  · refine qLe_transfer (U := 2 + z₁ T r) (V := 3 - z₁ T r) (by omega) (by omega) (by omega)
      (by rw [hr1, a3]; norm_num) (by rw [hr1, a3, a4]; norm_num) (by linarith) (by linarith)
      (by rw [show T + 1 - 1 = T by omega]; linarith) ?_
    rw [show T + 1 - 1 = T by omega, show r - 1 - 1 = r - 2 by omega, hs]
    have e2 : (2 * ((r - 1 : ℕ) : ℝ) + T - 1) * hh T r / ((r - 1 : ℕ) * ((r - 1 : ℕ) + T)) =
        z₂ T r := by
      rw [z₂, max_eq_right hH, hc1, div_mul_eq_mul_div]
      congr 1 <;> ring
    rw [e2]; exact h
  · have h1 := qLe_average (t := T + 1) (r := r) (k := 2) (i := r - 2) (z := z₁ T r) (by omega)
      (by omega) (qLe_mono h0 h)
    rw [show r - 2 + 1 = r - 1 by omega] at h1
    have h2 := c_step' (t := T + 1) (r := r) (k := 2) (i := r - 2) (by omega) (by omega)
    rw [show r - 2 + 1 = r - 1 by omega, hr1, a3, a4] at h2
    have h3 : ((T + 1 + 2 * (r - 2) + 1 : ℕ) : ℝ) * ((c (T + 1) r 2 (r - 1) : ℝ) - c (T + 1) r 2 (r - 2)) =
        (T + 1 + 2 * (r - 2) + 1).choose (r - 1) * (T * 2 - (r - 1 : ℕ) * 1) := by
      have : ((T + 1 - 1 : ℕ) : ℤ) = T := by omega
      rw [this] at h2
      exact_mod_cast h2
    set P : ℝ := ((T + 1 + 2 * (r - 2) + 1).choose (r - 1) : ℝ)
    have hP : 0 ≤ P := by positivity
    have hM : ((T + 1 + 2 * (r - 2) + 1 : ℕ) : ℝ) = 2 * r + T - 2 := by
      have : T + 1 + 2 * (r - 2) + 1 + 2 = 2 * r + T := by omega
      have : ((T + 1 + 2 * (r - 2) + 1 : ℕ) : ℝ) + 2 = 2 * r + T := by exact_mod_cast this
      linarith
    rw [hM] at h3
    have h4 : (c (T + 1) r 2 (r - 1) : ℝ) - c (T + 1) r 2 (r - 2) + P * z₁ T r ≤ 0 := by
      by_contra hc
      push Not at hc
      have h5 := mul_pos (by linarith : (0 : ℝ) < 2 * r + T - 2) hc
      have h6 : (2 * (r : ℝ) + T - 2) * ((c (T + 1) r 2 (r - 1) : ℝ) - c (T + 1) r 2 (r - 2) + P * z₁ T r) =
          P * hh T r := by
        rw [mul_add, h3, ← hs, hc1]; ring
      rw [h6] at h5
      have := mul_nonpos_of_nonneg_of_nonpos hP hH.le
      linarith
    rwa [max_eq_left h4, add_zero] at h1

lemma z₂_nonneg {T r : ℝ} (hT : 1 ≤ T) (hr : 4 * T ≤ r) : 0 ≤ z₂ T r :=
  mul_nonneg (div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))) (le_max_left _ _)

/-- The loss at stage `r - 2` is negative apart from one small case. -/
lemma J_neg {T r : ℕ} (hT : 1 ≤ T) (hr : 4 * T ≤ r) (hne : ¬ (T = 1 ∧ r = 4)) :
    5 * (T : ℝ) - 4 * r + 8 + (2 * r + T - 4) * z₂ T r < 0 := by
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hr' : (4 : ℝ) * T ≤ r := by exact_mod_cast hr
  rcases le_or_gt (hh T r) 0 with hH | hH
  · rw [z₂, max_eq_left hH, mul_zero, mul_zero, add_zero]
    have : 5 * T + 8 < 4 * r := by omega
    have : 5 * (T : ℝ) + 8 < 4 * r := by exact_mod_cast this
    linarith
  · rw [z₂, max_eq_right hH.le, hh, z₁]
    have p1 : (0 : ℝ) < r := by linarith
    have p2 : (0 : ℝ) < r - 1 := by linarith
    have p3 : (0 : ℝ) < r + T - 1 := by linarith
    have p4 : (0 : ℝ) < r + T := by linarith
    have hD : (0 : ℝ) < (r - 1) * (r + T - 1) * r * (r + T) := by positivity
    have e : (5 * (T : ℝ) - 4 * r + 8 + (2 * r + T - 4) * ((2 * r + T - 3) / ((r - 1) * (r + T - 1)) *
        (2 * T - r + 1 + (2 * r + T - 2) * (T * (2 * r + T - 1) / (r * (r + T)))))) =
        ((5 * T - 4 * r + 8) * (r - 1) * (r + T - 1) * r * (r + T) + (2 * r + T - 4) * (2 * r + T - 3) *
          ((2 * T - r + 1) * r * (r + T) + (2 * r + T - 2) * T * (2 * r + T - 1))) /
          ((r - 1) * (r + T - 1) * r * (r + T)) := by field_simp
    rw [e, div_neg_iff]
    right
    refine ⟨?_, hD⟩
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
    rcases s with _ | s
    · obtain ⟨u, rfl⟩ : ∃ u, T = u + 2 := ⟨T - 2, by omega⟩
      push_cast
      rw [← neg_pos]
      have : (0 : ℝ) < 1079 * u ^ 5 + 8760 * u ^ 4 + 27485 * u ^ 3 + 41040 * u ^ 2 + 28316 * u + 6720 := by
        positivity
      refine this.trans_eq ?_
      ring
    · obtain ⟨u, rfl⟩ : ∃ u, T = u + 1 := ⟨T - 1, by omega⟩
      push_cast
      rw [← neg_pos]
      have : (0 : ℝ) < 1079*u^5 + 4246*u^4*s + 7611*u^4 + 3246*u^3*s^2 + 19002*u^3*s + 18991*u^3 +
          1023*u^2*s^3 + 10428*u^2*s^2 + 31031*u^2*s + 21981*u^2 + 147*u*s^4 + 2151*u*s^3 +
          10995*u*s^2 + 21987*u*s + 12042*u + 8*s^5 + 153*s^4 + 1118*s^3 + 3807*s^2 + 5714*s + 2520 := by
        positivity
      refine this.trans_eq ?_
      ring

/-- Apart from one small case, the largest score is attained by a candidate with index at most
`r - 3`. -/
lemma g_le_early {T r : ℕ} (hT : 1 ≤ T) (hr : 4 * T ≤ r) (hr3 : 3 ≤ r) (hne : ¬ (T = 1 ∧ r = 4))
    {v : ℝ} (hv : QLe (T + 1) r 2 (r - 3) 0 v) :
    (g (2 * r + (T + 1) + 1) r 2 : ℝ) ≤ v := by
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hr' : (4 : ℝ) * T ≤ r := by exact_mod_cast hr
  have h0 := z₂_nonneg hT' hr'
  refine g_le_of_qLe (by omega) (by omega) (two_stages hT hr hr3 ?_ h0)
  obtain ⟨-, -, a5, a6⟩ := two_first
  have h1 := qLe_average (t := T + 1) (r := r) (k := 2) (i := r - 3) (z := z₂ T r) (by omega)
    (by omega) hv
  rw [show r - 3 + 1 = r - 2 by omega] at h1
  have h2 := c_step' (t := T + 1) (r := r) (k := 2) (i := r - 3) (by omega) (by omega)
  rw [show r - 3 + 1 = r - 2 by omega, show r - (r - 2) = 2 by omega, a5, a6] at h2
  have hc1 : ((r - 2 : ℕ) : ℝ) = r - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have h3 : ((T + 1 + 2 * (r - 3) + 1 : ℕ) : ℝ) * ((c (T + 1) r 2 (r - 2) : ℝ) - c (T + 1) r 2 (r - 3)) =
      (T + 1 + 2 * (r - 3) + 1).choose (r - 2) * (T * 5 - (r - 2 : ℕ) * 4) := by
    have : ((T + 1 - 1 : ℕ) : ℤ) = T := by omega
    rw [this] at h2
    exact_mod_cast h2
  set P : ℝ := ((T + 1 + 2 * (r - 3) + 1).choose (r - 2) : ℝ)
  have hP : 0 ≤ P := by positivity
  have hM : ((T + 1 + 2 * (r - 3) + 1 : ℕ) : ℝ) = 2 * r + T - 4 := by
    have : T + 1 + 2 * (r - 3) + 1 + 4 = 2 * r + T := by omega
    have : ((T + 1 + 2 * (r - 3) + 1 : ℕ) : ℝ) + 4 = 2 * r + T := by exact_mod_cast this
    linarith
  rw [hM] at h3
  have hJ := J_neg hT hr hne
  have h4 : (c (T + 1) r 2 (r - 2) : ℝ) - c (T + 1) r 2 (r - 3) + P * z₂ T r ≤ 0 := by
    by_contra hc
    push Not at hc
    have h5 := mul_pos (by linarith : (0 : ℝ) < 2 * r + T - 4) hc
    have h6 : (2 * (r : ℝ) + T - 4) * ((c (T + 1) r 2 (r - 2) : ℝ) - c (T + 1) r 2 (r - 3) + P * z₂ T r) =
        P * (5 * (T : ℝ) - 4 * r + 8 + (2 * r + T - 4) * z₂ T r) := by
      rw [mul_add, h3, hc1]; ring
    rw [h6] at h5
    have := mul_nonpos_of_nonneg_of_nonpos hP hJ.le
    linarith
  rwa [max_eq_left h4, add_zero] at h1

/-- The bound by increments for a sequence that increases up to `p` and decreases afterwards. -/
lemma qLe_of_unimodal {t r k m p : ℕ} (ht : 1 ≤ t) (hm : m ≤ r) (hp : p ≤ m)
    (h1 : ∀ j < p, c t r k j ≤ c t r k (j + 1))
    (h2 : ∀ j, p ≤ j → j < m → c t r k (j + 1) ≤ c t r k j) :
    QLe t r k m 0 (c t r k p) := by
  intro T hT hs
  rw [pr, zero_mul, add_zero, Int.cast_le]
  refine (W_le ht m hm T hT hs).trans_eq ?_
  have key : ∀ l ≤ m, c t r k 0 + ∑ j ∈ range l, max 0 (c t r k (j + 1) - c t r k j) =
      c t r k (min l p) := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      intro hl
      rw [sum_range_succ, ← add_assoc, ih (by omega)]
      rcases lt_or_ge l p with h | h
      · rw [min_eq_left h.le, min_eq_left (by omega), max_eq_right (sub_nonneg.2 (h1 l h))]; ring
      · rw [min_eq_right h, min_eq_right (by omega),
          max_eq_left (sub_nonpos.2 (h2 l h (by omega))), add_zero]
  rw [key m le_rfl, min_eq_right hp]

/-- For `k = 2` the largest score is a candidate score, apart from one small case. -/
lemma two_main {T r : ℕ} (hT : 1 ≤ T) (hr : 4 * T ≤ r) (hr3 : 3 ≤ r) (hne : ¬ (T = 1 ∧ r = 4)) :
    ∃ p ≤ r - 3, g (2 * r + (T + 1) + 1) r 2 = c (T + 1) r 2 p ∧
      ∀ j < p, c (T + 1) r 2 j ≤ c (T + 1) r 2 (j + 1) := by
  -- the increment at `r - 2` is negative
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hr' : (4 : ℝ) * T ≤ r := by exact_mod_cast hr
  have hlast : 5 * (T : ℤ) < 4 * (r - 2) := by
    have h1 := J_neg hT hr hne
    have h3 : (0 : ℝ) ≤ (2 * r + T - 4) * z₂ T r := by
      have h4 : (3 : ℝ) ≤ r := by exact_mod_cast hr3
      exact mul_nonneg (by linarith) (z₂_nonneg hT' hr')
    have : (5 : ℝ) * T < 4 * (r - 2) := by linarith
    exact_mod_cast this
  let Pr : ℕ → Prop := fun j => c (T + 1) r 2 (j + 1) < c (T + 1) r 2 j
  have hsign : ∀ j, j + 1 ≤ r → (Pr j ↔ (T : ℤ) * (r - (j + 1) + 3) < 2 * (j + 1) * (r - (j + 1))) :=
    fun j hj => by
      have := two_sign (t := T + 1) (r := r) (i := j) (by omega) hj
      push_cast at this
      rwa [show (T : ℤ) + 1 - 1 = T by ring] at this
  have hex : ∃ j, Pr j := ⟨r - 3, (hsign _ (by omega)).2 (by
    rw [show ((r - 3 : ℕ) : ℤ) = r - 3 by omega]; ring_nf; linarith)⟩
  refine ⟨Nat.find hex, ?_, ?_, fun j hj => not_lt.1 (Nat.find_min hex hj)⟩
  · refine Nat.find_min' hex ((hsign _ (by omega)).2 ?_)
    rw [show ((r - 3 : ℕ) : ℤ) = r - 3 by omega]; ring_nf; linarith
  · have hp3 : Nat.find hex ≤ r - 3 := Nat.find_min' hex ((hsign _ (by omega)).2 (by
      rw [show ((r - 3 : ℕ) : ℤ) = r - 3 by omega]; ring_nf; linarith))
    have hp := (hsign _ (by omega)).1 (Nat.find_spec hex)
    set p := Nat.find hex
    refine le_antisymm ?_ (c_le_g (by omega) (by omega) (by omega))
    have h1 := g_le_early hT hr hr3 hne (qLe_of_unimodal (t := T + 1) (by omega)
      (by omega : r - 3 ≤ r) hp3 (fun j hj => not_lt.1 (Nat.find_min hex hj)) (fun j h1 h2 => by
        refine ((hsign j (by omega)).2 ?_).le
        -- concavity
        obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h1
        obtain ⟨y, hy⟩ : ∃ y, p + x + y + 3 = r := ⟨r - (p + x) - 3, by omega⟩
        have hy' : (r : ℤ) = p + x + y + 3 := by exact_mod_cast hy.symm
        have hy0 : (0 : ℤ) ≤ y := by positivity
        rcases Nat.eq_zero_or_pos x with rfl | h'
        · simpa using hp
        have hx0 : (0 : ℤ) < x := by exact_mod_cast h'
        rw [hy'] at hp hlast ⊢
        push_cast
        refine lt_of_mul_lt_mul_left ?_ (by linarith : (0 : ℤ) ≤ x + y)
        have k1 := mul_le_mul_of_nonneg_left hp.le hy0
        have k2 := mul_lt_mul_of_pos_left hlast hx0
        have k3 : 0 ≤ (x : ℤ) * y * (x + y) := by positivity
        linarith))
    exact_mod_cast h1

/-- The case `t = 2`, `k = 2`, `r = 4`. -/
lemma two_four : g 11 4 2 = c 2 4 2 4 := by
  have hc0 : c 2 4 2 0 = 42 := by rw [c_zero]; decide
  have hc4 : c 2 4 2 4 = 45 := by rw [c_last (by omega) (by omega)]; decide
  refine le_antisymm ?_ (c_le_g (t := 2) (r := 4) (by omega) (by omega) le_rfl)
  have e1 : z₂ (1 : ℕ) (4 : ℕ) = 9 / 10 := by
    rw [z₂, hh, z₁]; norm_num
  obtain ⟨-, -, a5, a6⟩ := two_first
  have h1 : QLe 2 4 2 1 1 45 := by
    have h2 := qLe_average (t := 2) (r := 4) (k := 2) (i := 0) (z := 1) (v := 42) (by omega) (by omega)
      (by
        have := qLe_of_unimodal (t := 2) (r := 4) (k := 2) (m := 0) (p := 0) (by omega) (by omega)
          le_rfl (by simp) (by simp)
        rw [hc0] at this; exact_mod_cast this)
    have h3 : c 2 4 2 1 = 42 := by
      have h4 := c_step' (t := 2) (r := 4) (k := 2) (i := 0) (by omega) (by omega)
      have h5 : ((2 - 1 : ℕ) : ℤ) * cu (4 - (0 + 1)) 2 - (0 + 1 : ℕ) * df (4 - (0 + 1)) 2 = 0 := by
        have := (two_values 3).2
        rw [(two_values _).1]; push_cast at this ⊢; linarith
      rw [h5, mul_zero, hc0] at h4
      simp at h4; linarith
    rw [show 0 + 1 = 1 from rfl, h3, hc0] at h2
    norm_num at h2
    exact h2
  have h2 : QLe 2 4 2 2 (9 / 10) 45 := by
    refine qLe_transfer (U := 59 / 10) (V := 81 / 10) (by omega) le_rfl (by omega)
      (by rw [show 4 - 2 = 2 from rfl, a5]; norm_num) (by rw [show 4 - 2 = 2 from rfl, a5, a6]; norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_
    have : (2 * ((2 : ℕ) : ℝ) + (2 - 1 : ℕ) - 1) * (((2 : ℕ) + (2 - 1 : ℕ)) * (59 / 10) -
        (2 : ℕ) * (81 / 10)) / ((2 : ℕ) * ((2 : ℕ) + (2 - 1 : ℕ))) = 1 := by norm_num
    rw [this]; exact h1
  have h3 := g_le_of_qLe (t := 1 + 1) (r := 4) (k := 2) (v := 45) (by omega) (by omega)
    (two_stages (T := 1) (r := 4) le_rfl le_rfl (by omega) (by rw [e1]; exact h2) (by rw [e1]; norm_num))
  rw [hc4]
  exact_mod_cast h3

end two

/-- **Theorem 4.** For `k = 2` and `r ≥ 4 (t - 1)`, with `t ≥ 2`, `r ≥ 3` and `n = 2 r + t + 1`, the
largest score is the largest candidate score. -/
theorem theorem_four {n r t : ℕ} (ht : 2 ≤ t) (hr3 : 3 ≤ r) (hr : 4 * (t - 1) ≤ r)
    (hn : n = 2 * r + t + 1) :
    IsGreatest (scores n r 2) (g n r 2) ∧
      g n r 2 = (range (r + 1)).sup' nonempty_range_add_one (c t r 2) := by
  subst hn
  refine ⟨isGreatest_g _ _ _, le_antisymm ?_ (sup'_le _ _ fun i hi =>
    c_le_g (by omega) (by omega) (by rw [mem_range] at hi; omega))⟩
  obtain ⟨T, rfl⟩ : ∃ T, t = T + 1 := ⟨t - 1, by omega⟩
  by_cases hne : T = 1 ∧ r = 4
  · obtain ⟨rfl, rfl⟩ := hne
    rw [show 2 * 4 + (1 + 1) + 1 = 11 from rfl, two_four]
    exact le_sup' (c 2 4 2) (by simp : 4 ∈ range (4 + 1))
  · obtain ⟨p, h1, h2, -⟩ := two_main (T := T) (by omega) (by omega) hr3 hne
    rw [h2]
    exact le_sup' (c (T + 1) r 2) (by rw [mem_range]; omega)

/-- For `t = k = 2` the full star is optimal when `r` is `3` or `4`, and the first candidate is
optimal when `r ≥ 5`. -/
theorem g_two_two {r : ℕ} (hr : 3 ≤ r) :
    g (2 * r + 3) r 2 = if r ≤ 4 then c 2 r 2 r else c 2 r 2 0 := by
  split_ifs with h
  · obtain rfl | rfl : r = 3 ∨ r = 4 := by omega
    · refine g_eq_of_unimodal (t := 2) (r := 3) (by omega) (by omega) le_rfl (fun j hj => ?_)
        (fun j h1 h2 => by omega)
      refine not_lt.1 fun hc => ?_
      have := (two_sign (t := 2) (r := 3) (by omega) (by omega)).1 hc
      interval_cases j <;> norm_num at this
    · exact two_four
  · obtain ⟨p, h1, h2, h3⟩ := two_main (T := 1) (r := r) le_rfl (by omega) hr (by omega)
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact h2
    · have h4 := h3 0 hp
      refine absurd ((two_sign (t := 1 + 1) (r := r) (i := 0) (by omega) (by omega)).2 ?_)
        (not_lt.2 h4)
      push_cast; omega

end DeepIntersectingShadows
