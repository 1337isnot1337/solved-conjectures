import Conjectures.GrinshpanLinearClosure
import Conjectures.GrinshpanCubicTail

/-!
# The cubic comparison and the polynomial theorem for direct flows

For n ≥ 8 the elementary estimate Wₙ ≥ 9n pays the third-difference
and phase losses. The degree-six estimate uses both improvements from
the extracted terms. Only degrees six and seven require numerical
substitution. This replaces the remaining cubic table.

The final estimate still assumes the existence of a direct flow,
including local absolute continuity, its differential equation, and
coefficientwise radial approximations at each nonpositive time.
-/

namespace Grinshpan.Linear
open Finset PowerSeries Flow Flow.Radial Flow.Generating Flow.Milin
noncomputable section

variable {f : Series} {F : ℝ → Series} {z r : ℂ} {n p : ℕ}

private theorem large_sum (hn : 7 ≤ n) :
    ((n:ℝ)-1) + 24*((n:ℝ)-2) + 2*(7*(n:ℝ)-10)/3 ≤ cubicSum n := by
  have h₂ := square_koebe (show 2 ≤ n by omega)
  have h₃ := cube_koebe (show 3 ≤ n by omega)
  rw [cubicSum]
  rcases hn.eq_or_lt with h₇|h₈
  · subst n
    norm_num at h₂ h₃ ⊢
    linarith only [h₂,h₃]
  have hx : (8:ℝ) ≤ n := by exact_mod_cast (by omega : 8 ≤ n)
  have hu : 9*(n:ℝ) ≤ coeff n (koebe^2) := by
    linarith only [h₂,mul_le_mul_of_nonneg_left (show 55 ≤ (n:ℝ)^2 by nlinarith)
      (Nat.cast_nonneg (α := ℝ) n)]
  have hh := mul_le_mul (show 50 ≤ (n:ℝ)^2-14 by nlinarith) hu
    (by positivity) (by nlinarith)
  linarith only [h₃,hh,hx]

private theorem cost (h : DirectFlow F) (hn : 6 ≤ n)
    (ht : delta (F 0)*((n:ℝ)^2-4) ≤ 20) :
    ((n:ℝ)-1) + 24*((n:ℝ)-2) + 2*(7*(n:ℝ)-10)/3 ≤
      cubicSum n + ‖coeff 2 (F 0)‖ * quadraticSum (n-2) + extra n := by
  rcases hn.eq_or_lt with h₆|h₇
  · subst n
    have h₂ := square_koebe (by decide : 2 ≤ 6)
    have h₃ := cube_koebe (by decide : 3 ≤ 6)
    have h₄ := square_koebe (by decide : 2 ≤ 4)
    norm_num [delta,cubicSum,quadraticSum,extra] at ht h₂ h₃ h₄ ⊢
    have hu : coeff 4 (koebe^2) = 10 := by linarith only [h₄]
    rw [hu]
    linarith only [ht,h₂,h₃]
  have hp := quadraticSum_nonneg h (show 2 ≤ n-2 by omega)
  rw [extra,ite_eq_right (by omega),add_zero]
  exact (large_sum h₇).trans (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) hp))

private theorem main_part (h : DirectFlow F) (hr : ‖r‖ = 1)
    (he : r*coeff 2 (F 0) = (‖coeff 2 (F 0)‖:ℂ)) (hz : ‖z‖ = 1) (hn : 6 ≤ n) :
    (z*r^(n-1)*(coeff 2 (F 0) * (coeff 2 (F 0) * coeff n ((F 0)^3) -
      coeff n ((F 0)^2)))).re ≤
      ‖coeff 2 (F 0)‖ * (cubicSum n - delta (F 0) * quadraticSum (n-2) -
        ((n:ℝ)-1)) + 2 * debt (F 0) r z (n-1) := by
  have hf := direct_major h
  have hu : (z*r^(n-1)*(coeff 2 (F 0) *
      coeff n (F 0 * quadPart (F 0) (coeff 2 (F 0))))).re ≤
      ‖coeff 2 (F 0)‖ * (cubicSum n - delta (F 0) * quadraticSum (n-2)) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,norm_mul,norm_mul,norm_pow,hr,hz,one_pow,one_mul,one_mul]
    exact mul_le_mul_of_nonneg_left (cubic_slack h hn) (norm_nonneg _)
  have hv : z*r^(n-1)*(coeff 2 (F 0) *
        coeff n (F 0 * quadPart (F 0) (coeff 2 (F 0)))) =
      z*r^(n-1)*(coeff 2 (F 0) * (coeff 2 (F 0) * coeff n ((F 0)^3) -
        coeff n ((F 0)^2))) +
        (‖coeff 2 (F 0)‖:ℂ) * (z * direction (F 0) r (n-1)) := by
    rw [mul_quad _ _ (by omega),direction,← he,
      show r^(n-1) = r^(n-1-1)*r by rw [← pow_succ]; congr 1; omega]
    ring
  rw [hv,Complex.add_re,Complex.re_ofReal_mul] at hu
  have hd := mul_nonneg (delta_nonneg hf) (debt_nonneg hf hr hz (n-1))
  rw [debt,Nat.cast_sub (by omega),Nat.cast_one,delta] at hd
  rw [debt,Nat.cast_sub (by omega),Nat.cast_one]
  linarith only [hu,hd]

private theorem combined (h : DirectFlow F) (hr : ‖r‖ = 1)
    (he : r*coeff 2 (F 0) = (‖coeff 2 (F 0)‖:ℂ)) (hz : ‖z‖ = 1)
    (hn : 6 ≤ n) (ht : delta (F 0)*((n:ℝ)^2-4) ≤ 20) :
    (z*r^(n-1)*coeff n (remainder (F 0) (rev (F 0)) 3 1)).re ≤
      coeff n (remainder koebe inverse 3 1) := by
  obtain ⟨_,_,ha⟩ := h.approx 0 le_rfl
  obtain ⟨h₀,h₁⟩ := ha.normalized
  have h₁' := main_part h hr he hz hn
  have h₂ := cubic_tail ha (direct_major h) hr he hz hn
  have h₃ := cubic_budget h hr he hz hn ht
  have h₄ := mul_le_mul_of_nonneg_right (cost h hn ht) (delta_nonneg (direct_major h))
  have h₅ : (z*r^(n-1)*coeff n (F 0)).re = (n:ℝ) - debt (F 0) r z n := by
    rw [debt,direction,sub_sub_cancel,mul_assoc]
  rw [cubic_coeff h₀ h₁ (by omega),real_three (by omega),koebe_first,
    mul_add,mul_add,Complex.add_re,Complex.add_re]
  unfold delta cubicSum at h₁' h₄
  unfold delta at h₂ h₃
  linarith only [h₁',h₂,h₃,h₄,h₅]

theorem cubic_near (h : DirectFlow F) (hn : 6 ≤ n)
    (ht : delta (F 0)*((n:ℝ)^2-4) ≤ 20) : Bound (F 0) 3 n := by
  obtain ⟨r,hr,he⟩ := normalize (coeff 2 (F 0))
  obtain ⟨z,hz,hv⟩ := normalize (r^(n-1)*coeff n (remainder (F 0) (rev (F 0)) 3 1))
  have hh := combined h hr he hz hn ht
  rw [mul_assoc,hv,Complex.ofReal_re,norm_mul,norm_pow,hr,one_pow,one_mul] at hh
  exact hh

theorem cubic (h : DirectFlow F) (hn : 3 < n) : Bound (F 0) 3 n := by
  rcases (show n = 4 ∨ n = 5 ∨ 6 ≤ n by omega) with rfl|rfl|hl
  · exact (small_bases h).1.2
  · exact (small_bases h).2.2
  obtain ⟨_,_,ha⟩ := h.approx 0 le_rfl
  rcases le_total 20 (delta (F 0)*((n:ℝ)^2-4)) with ht|ht
  · exact cubic_far ha (direct_major h) hn.le ht
  exact cubic_near h hl ht

theorem all_bases (h : DirectFlow F) : Bases (F 0) :=
  ⟨fun _ hn _ => quadratic h hn.le,fun _ hn _ => cubic h hn⟩

/-- The polynomial coefficient estimate for every terminal series of
a direct flow. No additional coefficient estimates are assumed. -/
theorem flow_polynomial (h : DirectFlow F) (q : Polynomial ℂ) (hq : q.natDegree ≤ p)
    (hn : p < n) :
    ‖coeff n (q.eval₂ C (F 0))‖ ≤
      ∑ k ∈ Icc 1 p, weight n p k * ‖coeff k (q.eval₂ C (F 0))‖ :=
  polynomial h (single_all h) (all_bases h) q hq hn

end
end Grinshpan.Linear
