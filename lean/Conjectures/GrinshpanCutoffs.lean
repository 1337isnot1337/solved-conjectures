import Conjectures.GrinshpanSplit

/-!
# Reduction to small losses in the second coefficient

Bieberbach and convolution suffice once δ = 2 − |a₂| reaches the
explicit cutoff in any of the three remaining comparisons.
The inequalities defining the smaller ranges use cleared denominators.
-/

namespace Grinshpan.Linear
open Finset PowerSeries Flow Flow.Radial Flow.Generating Flow.Milin
noncomputable section

variable {f : Series} {G : ℕ → ℝ → Series} {d : ℕ → ℝ → ℂ} {m : ℕ}

theorem square_koebe (hm : 2 ≤ m) :
    6 * coeff m (koebe^2) = m * ((m:ℝ)^2-1) := by
  obtain ⟨i,rfl⟩ : ∃ i, m = i+2 := ⟨m-2,by omega⟩
  rw [koebe_power (by decide) hm,unrolled,show i+2+2-1 = i+3 by omega,
    show i+2-2 = i by omega]
  have hi := factorial_pos i
  norm_num [Nat.factorial]
  field_simp
  ring

theorem cube_koebe (hm : 3 ≤ m) :
    20 * coeff m (koebe^3) = ((m:ℝ)^2-4) * coeff m (koebe^2) := by
  obtain ⟨i,rfl⟩ : ∃ i, m = i+3 := ⟨m-3,by omega⟩
  have he := square_koebe (show 2 ≤ i+3 by omega)
  have hu : coeff (i+3) (koebe^2) = ((i:ℝ)+3)*(((i:ℝ)+3)^2-1)/6 := by
    push_cast at he
    linarith only [he]
  rw [koebe_power (by decide) hm,unrolled,show i+3+3-1 = i+5 by omega,
    show i+3-3 = i by omega,hu]
  have hi := factorial_pos i
  norm_num [Nat.factorial]
  field_simp
  ring

theorem quadratic_far (h₀ : constantCoeff f = 0) (h₁ : coeff 1 f = 1) (hf : Major f koebe)
    (hm : 2 ≤ m) (ht : 12 ≤ (2-‖coeff 2 f‖)*((m:ℝ)^2-1)) : Bound f 2 m := by
  have hp := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) m)
  have he := congrArg ((2-‖coeff 2 f‖) * ·) (square_koebe hm)
  rw [Bound,quadratic_coeff h₀ h₁ hm,real_two hm,koebe_first]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  linarith only [mul_le_mul_of_nonneg_left (hf.pow 2 m) (norm_nonneg (coeff 2 f)),
    direct_bound hf m,hp,he]

theorem cubic_far (h : Approximates G d f) (hf : Major f koebe)
    (hm : 3 ≤ m) (ht : 20 ≤ (2-‖coeff 2 f‖)*((m:ℝ)^2-4)) : Bound f 3 m := by
  have hp := mul_le_mul_of_nonneg_right ht ((hf.pow 2).nn m)
  have he := congrArg ((2-‖coeff 2 f‖) * ·) (cube_koebe hm)
  have hb : coeff m (koebe^2) ≤ (2-‖coeff 2 f‖)*coeff m (koebe^3) := by
    linarith only [hp,he]
  have ha : ‖coeff 2 f * coeff m (f^3) - coeff m (f^2)‖ ≤
      ‖coeff 2 f‖*coeff m (koebe^3) + coeff m (koebe^2) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf.pow 3 m) (norm_nonneg _)) (hf.pow 2 m)
  rw [Bound,cubic_coeff h.normalized.1 h.normalized.2 (by omega),real_three (by omega),
    koebe_first]
  refine (norm_add_le _ _).trans (le_trans
    (add_le_add (b := ‖coeff 2 f‖ * (‖coeff 2 f‖ * coeff m (koebe^3) + coeff m (koebe^2)) +
      1 * coeff m (koebe^3)) ((norm_add_le _ _).trans ?_) (direct_bound hf m)) ?_)
  · rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
      (mul_le_mul (first_norm h) (hf.pow 3 m) (norm_nonneg _) zero_le_one)
  · linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ 2+‖coeff 2 f‖ by positivity)]

theorem single_far (hf : Major f koebe) (hm : 2 ≤ m)
    (ht : 36 ≤ (2-‖coeff 2 f‖)*((m:ℝ)+17)*(m+1)) : Single f m := by
  have h₁ : 1 ≤ (m:ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hp := mul_le_mul_of_nonneg_right ht
    (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr h₁))
  have he := congrArg ((2-‖coeff 2 f‖)*((m:ℝ)+17) * ·) (square_koebe hm)
  have hu : ‖(m:ℂ)+17‖ = (m:ℝ)+17 := by
    rw [show (m:ℂ)+17 = (((m:ℝ)+17:ℝ):ℂ) by simp,
      Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hv : ‖(m:ℂ)-1‖ = (m:ℝ)-1 := by
    rw [show (m:ℂ)-1 = (((m:ℝ)-1:ℝ):ℂ) by simp,
      Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr h₁)]
  rw [Single,koebe_first]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul,hu,hv,Complex.norm_ofNat]
  linarith only [hp,he,mul_le_mul_of_nonneg_left (hf.pow 2 m)
    (show 0 ≤ ‖coeff 2 f‖*((m:ℝ)+17) by positivity),
    mul_le_mul_of_nonneg_left (direct_bound hf m)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (sub_nonneg.mpr h₁))]

/-- The remaining hypotheses concern only the ranges below the cutoffs. -/
structure Near (f : Series) : Prop where
  quadratic : ∀ m : ℕ, 5 ≤ m → m ≤ 10 →
    (2-‖coeff 2 f‖)*((m:ℝ)^2-1) < 12 → Bound f 2 m
  cubic : ∀ m : ℕ, 6 ≤ m → m < 24 →
    (2-‖coeff 2 f‖)*((m:ℝ)^2-4) < 20 → Bound f 3 m
  single : ∀ m : ℕ, 11 ≤ m →
    (2-‖coeff 2 f‖)*((m:ℝ)+17)*(m+1) < 36 → Single f m

variable {F : ℝ → Series}

theorem Near.remaining (hn : Near (F 0)) (h : DirectFlow F) : Remaining (F 0) := by
  obtain ⟨_,_,ha⟩ := h.approx 0 le_rfl
  obtain ⟨h₀,h₁⟩ := ha.normalized
  have hf := direct_major h
  constructor
  · intro m hm hm'
    exact (lt_or_ge _ _).elim (hn.quadratic m hm hm') (quadratic_far h₀ h₁ hf (by omega))
  · intro m hm hm'
    exact (lt_or_ge _ _).elim (hn.cubic m hm hm') (cubic_far ha hf (by omega))
  · intro m hm
    exact (lt_or_ge _ _).elim (hn.single m hm) (single_far hf (by omega))

theorem near_polynomial {n p : ℕ} (h : DirectFlow F) (hr : Near (F 0))
    (q : Polynomial ℂ) (hq : q.natDegree ≤ p) (hn : p < n) :
    ‖coeff n (q.eval₂ C (F 0))‖ ≤
      ∑ k ∈ Icc 1 p, weight n p k * ‖coeff k (q.eval₂ C (F 0))‖ := by
  obtain ⟨hs,hb⟩ := reduce h (hr.remaining h)
  exact polynomial h hs hb q hq hn

/-- The three cutoffs hold simultaneously under |a₂| ≤ 11/8. -/
theorem far_polynomial {n p : ℕ} (h : DirectFlow F) (ha : ‖coeff 2 (F 0)‖ ≤ 11/8)
    (q : Polynomial ℂ) (hq : q.natDegree ≤ p) (hn : p < n) :
    ‖coeff n (q.eval₂ C (F 0))‖ ≤
      ∑ k ∈ Icc 1 p, weight n p k * ‖coeff k (q.eval₂ C (F 0))‖ := by
  have hd : 5/8 ≤ 2-‖coeff 2 (F 0)‖ := by linarith
  apply near_polynomial h _ q hq hn
  constructor
  · intro m hm _ ht
    have hl : 5 ≤ (m:ℝ) := by exact_mod_cast hm
    have hb : 24 ≤ (m:ℝ)^2-1 := by nlinarith
    linarith only [ht,mul_le_mul hd hb (by norm_num) (by linarith only [hd])]
  · intro m hm _ ht
    have hl : 6 ≤ (m:ℝ) := by exact_mod_cast hm
    have hb : 32 ≤ (m:ℝ)^2-4 := by nlinarith
    linarith only [ht,mul_le_mul hd hb (by norm_num) (by linarith only [hd])]
  · intro m hm ht
    have hl : 11 ≤ (m:ℝ) := by exact_mod_cast hm
    have hb : 336 ≤ ((m:ℝ)+17)*(m+1) := by nlinarith
    linarith only [ht,mul_le_mul hd hb (by norm_num) (by linarith only [hd])]

end
end Grinshpan.Linear
