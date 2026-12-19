import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Compact

/-!
# Erdős's jump conjecture for 4-graphs: `3/32` is a non-jump

Formalization of `results/erdos-1075-uniformity-four`.
-/

open Finset

namespace Erdos1075UniformityFour

/-! ## Scalar inequalities -/

theorem quartic_nonneg (p b r : ℝ) (hp0 : 0 < p) (hp1 : p < 4/3) (hb0 : 0 < b) (hb1 : b < 4/9)
    (hr : 0 ≤ r) :
    0 ≤ ((1+r)^2 - (9/8*p + 9/4*b)*r) * ((1 - p/2) + r/2)^2
        - (p - 3/4*p^2 - 3/4*b) * ((1+r)^2 + 5*b*r) := by
  have c0 : 0 ≤ 3*b/4 + p^2 - 2*p + 1 := by nlinarith [sq_nonneg (p-1)]
  have c1 : 0 ≤ 15*b^2/4 + 51*b*p^2/16 - 11*b*p/4 - 3*b/4 - 9*p^3/32 + 25*p^2/8 - 45*p/8 + 3 := by
    nlinarith [mul_pos hp0 hb0, mul_pos (mul_pos hp0 hp0) hb0, sq_nonneg (p - 1), sq_nonneg (p-4/3),
      mul_pos (sub_pos.2 hp1) hp0, mul_pos (mul_pos (sub_pos.2 hp1) hp0) hp0,
      mul_pos (sub_pos.2 hb1) hb0, sq_nonneg (b - 1/3), sq_nonneg (p - 2/3),
      mul_nonneg hb0.le (sq_nonneg (p - 11/25))]
  have c2 : 0 ≤ 9*b*p/8 - 3*b/2 + 25*p^2/16 - 33*p/8 + 13/4 := by
    nlinarith [mul_pos hp0 hb0, mul_pos (sub_pos.2 hp1) hb0, sq_nonneg (p - 4/3), sq_nonneg (p-1)]
  have c3 : 0 ≤ -9*b/16 - 25*p/32 + 3/2 := by nlinarith
  have key : ((1+r)^2 - (9/8*p + 9/4*b)*r) * ((1 - p/2) + r/2)^2
        - (p - 3/4*p^2 - 3/4*b) * ((1+r)^2 + 5*b*r)
      = (3*b/4 + p^2 - 2*p + 1)
        + (15*b^2/4 + 51*b*p^2/16 - 11*b*p/4 - 3*b/4 - 9*p^3/32 + 25*p^2/8 - 45*p/8 + 3) * r
        + (9*b*p/8 - 3*b/2 + 25*p^2/16 - 33*p/8 + 13/4) * r^2
        + (-9*b/16 - 25*p/32 + 3/2) * r^3 + 1/4 * r^4 := by ring
  rw [key]
  have := mul_nonneg c1 hr
  have := mul_nonneg c2 (pow_nonneg hr 2)
  have := mul_nonneg c3 (pow_nonneg hr 3)
  have := pow_nonneg hr 4
  linarith


theorem aux_r (r : ℝ) (hr0 : 0 < r) : 8/9*(r/(1+r)^2)^2 ≤ r/6 := by
  have h1 : 0 < (1+r)^2 := by positivity
  rw [div_pow, ← sub_nonneg]
  have : r/6 - 8/9*(r^2/((1+r)^2)^2) = r*(3*(1+r)^4 - 16*r)/(18*(1+r)^4) := by
    field_simp; ring
  rw [this]
  apply div_nonneg _ (by positivity)
  apply mul_nonneg hr0.le
  have : (1+r)^4 = 1 + 4*r + 6*r^2 + 4*r^3 + r^4 := by ring
  rw [this]
  nlinarith [sq_nonneg (r - 1/9), pow_pos hr0 3, pow_pos hr0 4]

theorem final_r (p b r : ℝ) (hp0 : 0 < p) (hp1 : p < 4/3) (hb0 : 0 < b) (hb1 : b < 4/9)
    (hr : 0 ≤ r) :
    0 ≤ 3/4*p^2 - p + 3/4*b + ((1 - p/2) + r/2)^2 * (1 - (9/8*p + 9/4*b)*(r/(1+r)^2))
        / (1 + 5*b*(r/(1+r)^2)) := by
  have h1 : 0 < (1+r)^2 := by positivity
  have h2 : 0 < (1+r)^2 + 5*b*r := by positivity
  have : 3/4*p^2 - p + 3/4*b + ((1 - p/2) + r/2)^2 * (1 - (9/8*p + 9/4*b)*(r/(1+r)^2))
        / (1 + 5*b*(r/(1+r)^2)) =
      (((1+r)^2 - (9/8*p + 9/4*b)*r) * ((1 - p/2) + r/2)^2
        - (p - 3/4*p^2 - 3/4*b) * ((1+r)^2 + 5*b*r)) / ((1+r)^2 + 5*b*r) := by
    field_simp
    ring
  rw [this]
  exact div_nonneg (quartic_nonneg p b r hp0 hp1 hb0 hb1 hr) h2.le

theorem finish_identity (p b f d W : ℝ) (hd : d ≠ 0) (hf : f ≠ 0) (hg : 1 - f ≠ 0)
    (hW : W ≠ 0) :
    (3 + p*(d^2*(f*(1-f))))*(p*(d^2*(f*(1-f))))^2/4 - (p*(d^2*(f*(1-f))))*(d^2*(f*(1-f)))
      + 3/4*(b*(d^2*(f*(1-f))))*(d^2*(f*(1-f)))
      + (d - p*(d^2*(f*(1-f)))) * (f*d*(1 - p*d*(1-f)/2 - f/3))^2 / W
      - 7*(b*(d^2*(f*(1-f))))*(f*d*(1 - p*d*(1-f)/2 - f/3))^4
          / (12*(d*f^2/3)*W^2)
    = (d^2*(f*(1-f)))^2 * ((3 + p*(d^2*(f*(1-f))))*p^2/4 - p + 3/4*b
        + ((1 - p*d*(1-f)/2 - f/3)/(1-f))^2 / (d*W)
          * (1 - p*d*(f*(1-f)) - 7*(b*(d^2*(f*(1-f))))*(1 - p*d*(1-f)/2 - f/3)^2
              / (4*W))) := by
  field_simp
  ring

set_option maxHeartbeats 2000000 in
/-- Inequality (4) of the written proof, in the variables `p, b, f, d`. -/
theorem finish (p b f d : ℝ) (hp0 : 0 < p) (hp1 : p < 4/3) (hb0 : 0 < b) (hb1 : b < 4/9)
    (hf0 : 0 < f) (hf1 : f < 1) (hd0 : 0 < d) (hd1 : d ≤ 9/8)
    (hdj : d - 1 ≤ 3*b*(f*(1-f))^2) :
    0 ≤ (3 + p*(d^2*(f*(1-f))))*(p*(d^2*(f*(1-f))))^2/4 - (p*(d^2*(f*(1-f))))*(d^2*(f*(1-f)))
      + 3/4*(b*(d^2*(f*(1-f))))*(d^2*(f*(1-f)))
      + (d - p*(d^2*(f*(1-f)))) * (f*d*(1 - p*d*(1-f)/2 - f/3))^2 / (1 + 3*(b*(d^2*(f*(1-f)))))
      - 7*(b*(d^2*(f*(1-f))))*(f*d*(1 - p*d*(1-f)/2 - f/3))^4
          / (12*(d*f^2/3)*(1 + 3*(b*(d^2*(f*(1-f)))))^2) := by
  set j := f*(1-f) with hjdef
  set m := d^2*j with hmdef
  set Z0 := 1 - p*d*(1-f)/2 - f/3 with hZ0
  set s := b*m with hsdef
  set W := 1 + 3*s with hWdef
  have hg0 : 0 < 1 - f := by linarith
  have hj0 : 0 < j := mul_pos hf0 hg0
  have hj1 : j ≤ 1/4 := by nlinarith [sq_nonneg (f - 1/2)]
  have hm0 : 0 < m := by positivity
  have hs0 : 0 < s := by positivity
  have hW1 : 1 ≤ W := by linarith
  have hW0 : 0 < W := by linarith
  have hd2 : d ≤ 13/12 := by nlinarith [mul_le_mul hj1 hj1 hj0.le (by norm_num : (0:ℝ) ≤ 1/4)]
  have hdj' : d ≤ 1 + 3/4*b*j := by nlinarith [mul_le_mul_of_nonneg_left hj1 (mul_pos hb0 hj0).le]
  have hss : s ≤ 6/5*b*j := by
    have : d^2 ≤ 6/5 := by
      calc d^2 ≤ (13/12)^2 := pow_le_pow_left₀ hd0.le hd2 2
        _ ≤ 6/5 := by norm_num
    calc s = (b*j)*d^2 := by rw [hsdef, hmdef]; ring
      _ ≤ (b*j)*(6/5) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 6/5*b*j := by ring
  have hdW : d*W ≤ 1 + 5*b*j := by
    have hd3 : d^3 ≤ 4/3 := by
      calc d^3 ≤ (13/12)^3 := pow_le_pow_left₀ hd0.le hd2 3
        _ ≤ 4/3 := by norm_num
    have : d*W = d + 3*(b*j)*d^3 := by rw [hWdef, hsdef, hmdef]; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hd3 (mul_pos hb0 hj0).le
    linarith
  have hZ0pos : 0 < Z0 := by
    have : p*d < 3/2 := by nlinarith
    nlinarith [mul_pos hg0 hp0]
  have hZ0le : Z0 ≤ 1 := by nlinarith [mul_pos (mul_pos hp0 hd0) hg0]
  -- the parenthesis
  set C := 9/8*p + 9/4*b with hC
  have hCj : C*j < 5/8 := by
    have hC5 : C < 5/2 := by rw [hC]; linarith
    have := mul_lt_mul_of_pos_right hC5 hj0
    linarith
  have hbj : 0 ≤ b*j := (mul_pos hb0 hj0).le
  have hpar : 1 - C*j ≤ 1 - p*d*j - 7*s*Z0^2/(4*W) := by
    have hZ2 : Z0^2 ≤ 1 := pow_le_one₀ hZ0pos.le hZ0le
    have h1 : 7*s*Z0^2/(4*W) ≤ 7*s*Z0^2/4 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have h1' : 7*s*Z0^2 ≤ 7*s := by
      have := mul_le_mul_of_nonneg_left hZ2 hs0.le
      linarith
    have h2 : (p*j)*d ≤ (p*j)*(9/8) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_pos hp0 hj0).le
    have h3 : p*d*j = (p*j)*d := by ring
    rw [hC]
    nlinarith
  -- R
  set r := f/(1-f) with hr
  have hr0 : 0 < r := div_pos hf0 hg0
  have hfr : f = r/(1+r) := by rw [hr]; field_simp; ring
  have hjr : j = r/(1+r)^2 := by rw [hjdef, hfr]; field_simp; ring
  set R := Z0/(1-f) with hR
  have hRr : R = (1 - p/2) - p*(d-1)/2 + 2/3*r := by
    rw [hR, hZ0, hr]; field_simp; ring
  have hRlow : (1 - p/2) + r/2 ≤ R := by
    rw [hRr]
    have e1 : p*(d-1)/2 ≤ 2*b*j^2 := by
      rcases le_or_gt d 1 with h | h
      · have : p*(d-1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0.le (by linarith)
        nlinarith [sq_nonneg j]
      · have k1 : p*(d-1) ≤ p*(3*b*j^2) := mul_le_mul_of_nonneg_left hdj hp0.le
        have k2 : p*(3*b*j^2) ≤ (4/3)*(3*b*j^2) :=
          mul_le_mul_of_nonneg_right hp1.le (by positivity)
        linarith
    have e2 : 2*b*j^2 ≤ 8/9*j^2 := by
      have := mul_le_mul_of_nonneg_right hb1.le (sq_nonneg j)
      linarith
    have e3 : 8/9*j^2 ≤ r/6 := by
      rw [hjr]; exact aux_r r hr0
    linarith
  have hw : 1/3 ≤ 1 - p/2 := by linarith
  have hRpos : 0 < (1 - p/2) + r/2 := by linarith
  have hdW0 : 0 < d*W := by positivity
  have hparpos : 0 < 1 - C*j := by linarith
  rw [finish_identity p b f d W hd0.ne' hf0.ne' hg0.ne' hW0.ne']
  apply mul_nonneg (by positivity)
  have hR2 : ((1 - p/2) + r/2)^2 ≤ R^2 := pow_le_pow_left₀ hRpos.le hRlow 2
  have k1 : ((1 - p/2) + r/2)^2 * (1 - C*j) / (1 + 5*b*j)
      ≤ R^2 / (d*W) * (1 - p*d*j - 7*s*Z0^2/(4*W)) := by
    calc ((1 - p/2) + r/2)^2 * (1 - C*j) / (1 + 5*b*j)
        ≤ ((1 - p/2) + r/2)^2 * (1 - C*j) / (d*W) :=
          div_le_div_of_nonneg_left (by positivity) hdW0 hdW
      _ ≤ R^2 * (1 - p*d*j - 7*s*Z0^2/(4*W)) / (d*W) := by
          apply div_le_div_of_nonneg_right _ hdW0.le
          exact mul_le_mul hR2 hpar hparpos.le (sq_nonneg _)
      _ = R^2 / (d*W) * (1 - p*d*j - 7*s*Z0^2/(4*W)) := by ring
  have k2 := final_r p b r hp0 hp1 hb0 hb1 hr0.le
  rw [← hjr] at k2
  have k3 : 0 ≤ p * m * p^2 / 4 := by positivity
  have k4 : (3 + p*m)*p^2/4 = 3/4*p^2 + p*m*p^2/4 := by ring
  rw [k4]
  linarith


/-! ## The two cubics and the ordered step -/

variable {n : ℕ}

/-- `t_i = ∑_{j ∈ T_i} a_j`. -/
def tT (T : Fin n → Finset (Fin n)) (a : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j ∈ T i, a j

/-- The first cubic `P₁ = ∑ a_i (b_i + c + x)(B - b_i + y)`. -/
def P1f (a b : Fin n → ℝ) (c x y : ℝ) : ℝ :=
  ∑ i, a i * (b i + c + x) * ((∑ j, b j) - b i + y)

/-- The second cubic `P₂ = ∑ b_i (c + t_i)(A - t_i + x + y)`. -/
def P2f (T : Fin n → Finset (Fin n)) (a b : Fin n → ℝ) (c x y : ℝ) : ℝ :=
  ∑ i, b i * (c + tT T a i) * ((∑ j, a j) - tT T a i + x + y)

theorem sq_id1 (a b : Fin n → ℝ) (c x y : ℝ)
    (hsum : (∑ i, a i) + (∑ i, b i) + c + x + y = 3) :
    1 - P1f a b c x y = (3 + (1 - ∑ i, a i)) * (1 - ∑ i, a i)^2 / 4
      + ∑ i, a i * (b i - (y - (1 - ∑ i, a i)/2) - ((∑ i, b i) - 1))^2 := by
  set A := ∑ i, a i
  set B := ∑ i, b i
  have hc : c = 3 - A - B - x - y := by linarith
  have : P1f a b c x y = ∑ i, a i * ((3 - A)^2/4
      - (b i - (y - (1 - A)/2) - (B - 1))^2) := by
    unfold P1f
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hc]; ring
  rw [this]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

theorem sq_id2 (T : Fin n → Finset (Fin n)) (a b : Fin n → ℝ) (c x y : ℝ)
    (hsum : (∑ i, a i) + (∑ i, b i) + c + x + y = 3) :
    1 - P2f T a b c x y = (3 - ((∑ i, b i) - 1)) * ((∑ i, b i) - 1)^2 / 4
      + ∑ i, b i * (tT T a i - (x + y - (1 - ∑ i, a i)) - ((∑ i, b i) - 1)/2)^2 := by
  set A := ∑ i, a i
  set B := ∑ i, b i
  have hc : c = 3 - A - B - x - y := by linarith
  have : P2f T a b c x y = ∑ i, b i * ((3 - B)^2/4
      - (tT T a i - (x + y - (1 - A)) - (B - 1)/2)^2) := by
    unfold P2f
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hc]; ring
  rw [this]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Weighted square inequality, in division-free form. -/
theorem wsq (w r : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (lam κ : ℝ) :
    κ * ∑ i, w i * r i ^ 2 ≤ (κ + ∑ i, w i) * (∑ i, w i * (r i - lam)^2 + κ * lam^2) := by
  set W := ∑ i, w i
  set M1 := ∑ i, w i * r i
  set M2 := ∑ i, w i * r i ^ 2
  have hW : 0 ≤ W := Finset.sum_nonneg (fun i _ => hw i)
  have hexp : ∑ i, w i * (r i - lam)^2 = M2 - 2*lam*M1 + lam^2*W := by
    have : ∀ i, w i * (r i - lam)^2 = w i * r i ^ 2 - 2*lam*(w i * r i) + lam^2 * w i := by
      intro i; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  have hcs : M1^2 ≤ W * M2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (w i))
      (fun i => Real.sqrt (w i) * r i)
    have e1 : ∀ i, Real.sqrt (w i) * (Real.sqrt (w i) * r i) = w i * r i := by
      intro i; rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
    have e2 : ∀ i, Real.sqrt (w i) ^ 2 = w i := fun i => Real.sq_sqrt (hw i)
    have e3 : ∀ i, (Real.sqrt (w i) * r i)^2 = w i * r i ^ 2 := by
      intro i; rw [mul_pow, e2]
    simp only [e1, e2, e3] at this
    exact this
  rw [hexp]
  nlinarith [sq_nonneg (M1 - lam*(κ + W)), mul_nonneg hW hW]


/-- Step (3): the last index with a large second-list weight. This is the only place where the
order `ρ` of the indices is used. -/
theorem order_step (T : Fin n → Finset (Fin n)) (ρ : Fin n → ℕ)
    (hρ : ∀ i, ∀ j ∈ T i, ρ i < ρ j) (a b : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (L β α Z : ℝ) (hL : 0 < L) (hZ : 0 < Z) (hZdef : Z = β - L) (hB : L ≤ ∑ i, b i) :
    ∃ τ, τ * Z^2 ≤ ∑ i, a i * (b i - β)^2 ∧ L * (τ - α)^2 ≤ ∑ i, b i * (tT T a i - α)^2 := by
  have hsmall : ∀ j, b j < L → Z^2 ≤ (b j - β)^2 := by
    intro j hj
    have h1 : 0 < Z := hZ
    have h2 : Z ≤ β - b j := by linarith
    nlinarith
  by_cases hS : (Finset.univ.filter (fun i => L ≤ b i)).Nonempty
  · obtain ⟨i, hi, himax⟩ := Finset.exists_max_image _ ρ hS
    refine ⟨tT T a i, ?_, ?_⟩
    · unfold tT
      rw [Finset.sum_mul]
      calc ∑ j ∈ T i, a j * Z^2 ≤ ∑ j ∈ T i, a j * (b j - β)^2 := by
            apply Finset.sum_le_sum
            intro j hj
            apply mul_le_mul_of_nonneg_left _ (ha j)
            apply hsmall
            by_contra hcon
            have := himax j (by simp [not_lt.mp hcon])
            have := hρ i j hj
            omega
        _ ≤ ∑ j, a j * (b j - β)^2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun j _ _ => mul_nonneg (ha j) (sq_nonneg _))
    · have hLi : L ≤ b i := by simpa using hi
      calc L * (tT T a i - α)^2 ≤ b i * (tT T a i - α)^2 :=
            mul_le_mul_of_nonneg_right hLi (sq_nonneg _)
        _ ≤ ∑ j, b j * (tT T a j - α)^2 :=
            Finset.single_le_sum (f := fun j => b j * (tT T a j - α)^2)
              (fun j _ => mul_nonneg (hb j) (sq_nonneg _)) (Finset.mem_univ i)
  · have hall : ∀ j, b j < L := by
      intro j
      by_contra hcon
      exact hS ⟨j, by simp [not_lt.mp hcon]⟩
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      rw [h0, Finset.sum_empty] at hB
      linarith
    obtain ⟨i, -, himin⟩ := Finset.exists_min_image Finset.univ (fun j => (tT T a j - α)^2) hne
    refine ⟨tT T a i, ?_, ?_⟩
    · have htA : tT T a i ≤ ∑ j, a j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => ha j)
      calc tT T a i * Z^2 ≤ (∑ j, a j) * Z^2 := mul_le_mul_of_nonneg_right htA (sq_nonneg _)
        _ = ∑ j, a j * Z^2 := Finset.sum_mul _ _ _
        _ ≤ ∑ j, a j * (b j - β)^2 :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hsmall j (hall j)) (ha j))
    · calc L * (tT T a i - α)^2 ≤ (∑ j, b j) * (tT T a i - α)^2 :=
            mul_le_mul_of_nonneg_right hB (sq_nonneg _)
        _ = ∑ j, b j * (tT T a i - α)^2 := Finset.sum_mul _ _ _
        _ ≤ ∑ j, b j * (tT T a j - α)^2 :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (himin j (Finset.mem_univ j))
              (hb j))


theorem finish' (p b f d m h s Z L W : ℝ) (hp0 : 0 < p) (hp1 : p < 4/3) (hb0 : 0 < b)
    (hb1 : b < 4/9) (hf0 : 0 < f) (hf1 : f < 1) (hd0 : 0 < d) (hd1 : d ≤ 9/8)
    (hdj : d - 1 ≤ 3*b*(f*(1-f))^2)
    (hm : m = d^2*(f*(1-f))) (hh : h = p*m) (hs : s = b*m)
    (hZ : Z = f*d*(1 - p*d*(1-f)/2 - f/3)) (hL : L = d*f^2/3) (hW : W = 1 + 3*s) :
    0 ≤ (3+h)*h^2/4 - h*m + 3/4*s*m + (d - h)*Z^2/W - 7*s*Z^4/(12*L*W^2) := by
  subst hm hh hs hZ hL hW
  exact finish p b f d hp0 hp1 hb0 hb1 hf0 hf1 hd0 hd1 hdj

theorem K_bound (t : ℝ) (ht1 : 1 ≤ t) (ht2 : t ≤ 9/8) :
    (t-1)^2/3 ≤ (3+t)^4/(256*t) - 1 := by
  have ht0 : 0 < t := by linarith
  rw [div_sub_one (by positivity), le_div_iff₀ (by positivity)]
  have : (3+t)^4 - 256*t - (t-1)^2/3*(256*t) = (t-1)^2*(t^2 + 14*t + 81 - 256*t/3) := by ring
  have h2 : 0 ≤ t^2 + 14*t + 81 - 256*t/3 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg (t-1)) h2]

/-- Inequality (1) of the written proof, multiplied by `s`. -/
theorem step1 (s S1 S2 h m t K : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hm0 : 0 < m)
    (hm81 : m ≤ 81/256) (hK : (t-1)^2/3 ≤ K)
    (hmain : s*S1 + (1-s)*S2 + K < s*m*(h - s + (1-s)*(t-1))) :
    s*S1 + (1-s)*S2 - s*h*m + 3/4*s^2*m < 0 := by
  have q1 : s*(1-s)*m*(t-1) - (t-1)^2/3 ≤ 3/4*(s*(1-s)*m)^2 := by
    nlinarith [sq_nonneg (t - 1 - 3/2*(s*(1-s)*m))]
  have q2 : 3/4*(s*(1-s)*m)^2 ≤ 1/4*s^2*m := by
    have r1 : (1-s)^2 ≤ 1 := by nlinarith
    have r2 : (1-s)^2*m ≤ 1/3 := by
      have := mul_le_mul r1 hm81 hm0.le (by norm_num)
      linarith
    have : 3/4*(s*(1-s)*m)^2 = 3/4*(s^2*m)*((1-s)^2*m) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left r2 (by positivity : (0:ℝ) ≤ 3/4*(s^2*m))
    linarith
  have q3 : s*m*(h - s + (1-s)*(t-1)) = s*h*m - s^2*m + s*(1-s)*m*(t-1) := by ring
  rw [q3] at hmain
  linarith

/-- The bounds `h > 0`, `p < 4/3`, `b < 4/9` and `|k| < 1/6` derived from (1). -/
theorem step_bounds (s S1 S2 h k m : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hm0 : 0 < m)
    (hm81 : m ≤ 81/256) (hS1 : (3+h)*h^2/4 ≤ S1) (hS2 : (3-k)*k^2/4 ≤ S2)
    (h3h : 1 ≤ 3 + h) (h3k : 1 ≤ 3 - k)
    (h1s : s*S1 + (1-s)*S2 - s*h*m + 3/4*s^2*m < 0) :
    0 < h ∧ h < 4/3*m ∧ s < 4/9*m ∧ k^2 < 1/36 := by
  have hS1n : 0 ≤ S1 := le_trans (by positivity) hS1
  have hS2n : 0 ≤ S2 := le_trans (by positivity) hS2
  have hsm : 0 < s*m := mul_pos hs0 hm0
  have hS2s : 0 ≤ (1-s)*S2 := mul_nonneg (by linarith) hS2n
  have hsS1n : 0 ≤ s*S1 := mul_nonneg hs0.le hS1n
  have hh0 : 0 < h := by
    have : 0 < h*(s*m) := by nlinarith
    exact pos_of_mul_pos_left this hsm.le
  have hsS1 : s*((3+h)*h^2/4) ≤ s*S1 := mul_le_mul_of_nonneg_left hS1 hs0.le
  have hsS2 : (1-s)*((3-k)*k^2/4) ≤ (1-s)*S2 :=
    mul_le_mul_of_nonneg_left hS2 (by linarith)
  have hph : (3+h)*h^2/4 < h*m := by
    have : s*((3+h)*h^2/4) < s*(h*m) := by nlinarith
    exact lt_of_mul_lt_mul_left this hs0.le
  have hp43 : h < 4/3*m := by nlinarith
  have hhm : h*m - (3+h)*h^2/4 ≤ m^2/3 := by nlinarith [sq_nonneg (h - 2/3*m)]
  have hb49 : s < 4/9*m := by
    have : 3/4*s^2*m < s*(h*m - (3+h)*h^2/4) := by nlinarith
    have : 3/4*s^2*m < s*(m^2/3) := lt_of_lt_of_le this (mul_le_mul_of_nonneg_left hhm hs0.le)
    nlinarith
  have hs964 : s < 9/64 := by nlinarith
  refine ⟨hh0, hp43, hb49, ?_⟩
  have w1 : (1-s)*((3-k)*k^2/4) < s*(m^2/3) := by
    have : (1-s)*((3-k)*k^2/4) < s*(h*m - (3+h)*h^2/4) := by nlinarith
    exact lt_of_lt_of_le this (mul_le_mul_of_nonneg_left hhm hs0.le)
  have w2 : (55/64)*(k^2/4) ≤ (1-s)*((3-k)*k^2/4) := by
    have : k^2/4 ≤ (3-k)*k^2/4 := by nlinarith [sq_nonneg k]
    have := mul_le_mul this (by linarith : 55/64 ≤ 1 - s) (by norm_num)
      (by nlinarith [sq_nonneg k])
    linarith
  have w3 : s*(m^2/3) ≤ (9/64)*((81/256)^2/3) := by
    have : m^2 ≤ (81/256)^2 := pow_le_pow_left₀ hm0.le hm81 2
    apply mul_le_mul hs964.le (by linarith) (by positivity) (by norm_num)
  nlinarith

theorem step_w1 (s A Q1 E1 k : ℝ) (hs0 : 0 < s) (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hQ1 : 0 ≤ Q1)
    (h' : 1/(3*s) * E1 ≤ (1/(3*s) + A) * (Q1 + 1/(3*s) * k^2)) :
    s*E1/(1 + 3*s) ≤ s*Q1 + k^2/3 := by
  rw [div_le_iff₀ (by linarith)]
  have h'' : s*E1 ≤ (1 + 3*s*A)*(s*Q1 + k^2/3) := by
    have e : (1 + 3*s*A)*(s*Q1 + k^2/3) = (3*s*s)*((1/(3*s) + A) * (Q1 + 1/(3*s) * k^2)) := by
      field_simp
    have e' : s*E1 = (3*s*s)*(1/(3*s) * E1) := by field_simp
    rw [e, e']
    exact mul_le_mul_of_nonneg_left h' (by positivity)
  have : (1 + 3*s*A)*(s*Q1 + k^2/3) ≤ (1 + 3*s)*(s*Q1 + k^2/3) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have := mul_le_mul_of_nonneg_left hA1 (by positivity : (0:ℝ) ≤ 3*s)
    linarith
  linarith

theorem step_w2 (s B Q2 E2 k : ℝ) (hs0 : 0 < s) (hs7 : s < 1/7) (hB0 : 0 ≤ B) (hB1 : B < 7/6)
    (hE2 : 0 ≤ E2)
    (h' : 1 * ((1-s)*E2) ≤ (1 + (1-s)*B) * ((1-s)*Q2 + 1 * (k/2)^2)) :
    3*E2/7 ≤ (1-s)*Q2 + k^2/4 := by
  have hBB : 3*(1 + (1-s)*B) ≤ 7*(1-s) := by nlinarith
  have hpos : 0 < 1 + (1-s)*B := by nlinarith
  have : 3*E2*(1 + (1-s)*B) ≤ 7*((1-s)*Q2 + k^2/4)*(1 + (1-s)*B) := by
    have := mul_le_mul_of_nonneg_left hBB hE2
    nlinarith
  have := le_of_mul_le_mul_right this hpos
  linarith

theorem step_kk (s k : ℝ) (hs0 : 0 < s) (hs7 : s < 1/7) (hk6 : k < 1/6) :
    k^2/3 + k^2/4 ≤ (1-s)*((3-k)*k^2/4) := by
  have : 7/12 ≤ (1-s)*(3-k)/4 := by nlinarith
  nlinarith [sq_nonneg k]

theorem step3 (s α Z L W τ E1 E2 : ℝ) (hs0 : 0 < s) (hL : 0 < L) (hW : 0 < W)
    (hτ1 : τ * Z^2 ≤ E1) (hτ2 : L * (τ - α)^2 ≤ E2) :
    s*α*Z^2/W - 7*s^2*Z^4/(12*L*W^2) ≤ s*E1/W + 3*E2/7 := by
  have k1 : s*(τ*Z^2)/W ≤ s*E1/W :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτ1 hs0.le) hW.le
  have k2 : 3*(L*(τ-α)^2)/7 ≤ 3*E2/7 := by linarith
  have k3 : s*α*Z^2/W - 7*s^2*Z^4/(12*L*W^2) + 3*L/7*(τ - α + 7*s*Z^2/(6*L*W))^2
      = s*(τ*Z^2)/W + 3*(L*(τ-α)^2)/7 := by
    field_simp
    ring
  have : 0 ≤ 3*L/7*(τ - α + 7*s*Z^2/(6*L*W))^2 := by positivity
  linarith

set_option maxHeartbeats 1000000 in
/-- Steps (3) and (4) of the written proof: the ordered estimate and the scalar contradiction. -/
theorem core_tail (x y d h m s B E1 E2 β α : ℝ) (hx : 0 < x) (hy : 0 < y) (hd : d = x + y)
    (hm : m = x*y) (hβ : β = y - h/2) (hα : α = d - h) (hs0 : 0 < s) (hd98 : d < 9/8)
    (hh0 : 0 < h) (hp43 : h < 4/3*m) (hb49 : s < 4/9*m) (hB : 5/6 < B)
    (hsharp : d - 1 ≤ 7/4*s*m)
    (h2 : s*((3+h)*h^2/4) - s*h*m + 3/4*s^2*m + s*E1/(1+3*s) + 3*E2/7 < 0)
    (hord : ∀ L Z, 0 < L → 0 < Z → Z = β - L → L ≤ B →
      ∃ τ, τ*Z^2 ≤ E1 ∧ L*(τ - α)^2 ≤ E2) : False := by
  have hm0 : 0 < m := by rw [hm]; exact mul_pos hx hy
  have hd0 : 0 < d := by rw [hd]; linarith
  have hW : 0 < 1 + 3*s := by linarith
  obtain ⟨p, hpdef⟩ : ∃ p, p = h/m := ⟨_, rfl⟩
  obtain ⟨bb, hbbdef⟩ : ∃ bb, bb = s/m := ⟨_, rfl⟩
  obtain ⟨f, hfdef⟩ : ∃ f, f = y/d := ⟨_, rfl⟩
  have hf0 : 0 < f := by rw [hfdef]; exact div_pos hy hd0
  have hf1 : f < 1 := by rw [hfdef, div_lt_one hd0, hd]; linarith
  have hmf : m = d^2*(f*(1-f)) := by
    rw [hfdef, hm, hd]; field_simp; ring
  have hhp : h = p*m := by rw [hpdef]; field_simp
  have hsb : s = bb*m := by rw [hbbdef]; field_simp
  have hp0 : 0 < p := by rw [hpdef]; exact div_pos hh0 hm0
  have hp1 : p < 4/3 := by rw [hpdef, div_lt_iff₀ hm0]; linarith
  have hbb0 : 0 < bb := by rw [hbbdef]; exact div_pos hs0 hm0
  have hbb1 : bb < 4/9 := by rw [hbbdef, div_lt_iff₀ hm0]; linarith
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = f*d*(1 - p*d*(1-f)/2 - f/3) := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L, L = d*f^2/3 := ⟨_, rfl⟩
  have hZ0 : 0 < 1 - p*d*(1-f)/2 - f/3 := by
    have hpd : p*d < 3/2 := by
      have := mul_lt_mul'' hp1 hd98 hp0.le hd0.le
      linarith
    have : p*d*(1-f) ≤ 3/2*(1-f) :=
      mul_le_mul_of_nonneg_right hpd.le (by linarith)
    linarith
  have hZ : 0 < Z := by rw [hZdef]; positivity
  have hL : 0 < L := by rw [hLdef]; positivity
  have hZβ : Z = β - L := by
    rw [hZdef, hLdef, hβ, hhp, hfdef, hpdef, hm, hd]
    field_simp
    ring
  have hLB : L ≤ B := by
    have : L ≤ d/3 := by
      rw [hLdef]
      have : f^2 ≤ 1 := pow_le_one₀ hf0.le hf1.le
      have := mul_le_mul_of_nonneg_left this hd0.le
      linarith
    linarith
  obtain ⟨τ, hτ1, hτ2⟩ := hord L Z hL hZ hZβ hLB
  have h3 := step3 s α Z L (1 + 3*s) τ E1 E2 hs0 hL hW hτ1 hτ2
  have hdj : d - 1 ≤ 3*bb*(f*(1-f))^2 := by
    have hfj : f*(1-f) = m/d^2 := by rw [hmf]; field_simp
    rw [hfj]
    have hd4 : d^4 ≤ 12/7 := by
      have : d^4 ≤ (9/8)^4 := pow_le_pow_left₀ hd0.le hd98.le 4
      linarith
    have : 3*bb*(m/d^2)^2 = 3*(s*m)/d^4 := by rw [hbbdef]; field_simp
    rw [this, le_div_iff₀ (by positivity)]
    have k1 := mul_le_mul_of_nonneg_left hd4 (by positivity : (0:ℝ) ≤ 7/4*s*m)
    have k2 : (d-1)*d^4 ≤ (7/4*s*m)*d^4 :=
      mul_le_mul_of_nonneg_right hsharp (by positivity)
    linarith
  have hfin := finish' p bb f d m h s Z L (1 + 3*s) hp0 hp1 hbb0 hbb1 hf0 hf1 hd0 hd98.le hdj
    hmf hhp hsb hZdef hLdef rfl
  have : s*((3+h)*h^2/4 - h*m + 3/4*s*m + (d - h)*Z^2/(1 + 3*s)
      - 7*s*Z^4/(12*L*(1 + 3*s)^2)) < 0 := by
    have : s*((3+h)*h^2/4 - h*m + 3/4*s*m + (d - h)*Z^2/(1 + 3*s)
        - 7*s*Z^4/(12*L*(1 + 3*s)^2))
        = s*((3+h)*h^2/4) - s*h*m + 3/4*s^2*m
          + (s*α*Z^2/(1 + 3*s) - 7*s^2*Z^4/(12*L*(1 + 3*s)^2)) := by
      rw [hα]; ring
    rw [this]; linarith
  have := mul_nonneg hs0.le hfin
  linarith

set_option maxHeartbeats 1000000 in
/-- The scalar part of the contradiction in the ordered case. -/
theorem core_scalar (A B c x y s t S1 S2 Q1 Q2 E1 E2 : ℝ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hc : 0 ≤ c) (hx : 0 < x) (hy : 0 < y) (hsum : A + B + c + x + y = 3)
    (hs0 : 0 < s) (hs1 : s < 1) (ht1 : 1 ≤ t) (ht2 : t < 9/8) (hdt : x + y ≤ t)
    (e1 : S1 = (3 + (1 - A))*(1 - A)^2/4 + Q1) (e2 : S2 = (3 - (B - 1))*(B - 1)^2/4 + Q2)
    (hQ1 : 0 ≤ Q1) (hQ2 : 0 ≤ Q2) (hE2 : 0 ≤ E2)
    (wsq1 : 1/(3*s) * E1 ≤ (1/(3*s) + A) * (Q1 + 1/(3*s) * (B - 1)^2))
    (wsq2 : 1 * ((1-s)*E2) ≤ (1 + (1-s)*B) * ((1-s)*Q2 + 1 * ((B - 1)/2)^2))
    (hord : ∀ L Z, 0 < L → 0 < Z → Z = (y - (1 - A)/2) - L → L ≤ B →
      ∃ τ, τ*Z^2 ≤ E1 ∧ L*(τ - ((x + y) - (1 - A)))^2 ≤ E2)
    (hmain : s*S1 + (1-s)*S2 + ((3+t)^4/(256*t) - 1) < s*(x*y)*((1 - A) - s + (1-s)*(t-1)))
    (hsharp : t - 1 ≤ 7/4*s*(x*y)) : False := by
  obtain ⟨h, hhdef⟩ : ∃ h, h = 1 - A := ⟨_, rfl⟩
  obtain ⟨k, hkdef⟩ : ∃ k, k = B - 1 := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m, m = x * y := ⟨_, rfl⟩
  obtain ⟨d, hddef⟩ : ∃ d, d = x + y := ⟨_, rfl⟩
  rw [← hhdef] at e1 hmain hord
  rw [← hkdef] at e2 wsq1 wsq2
  rw [← hmdef] at hmain hsharp
  rw [← hddef] at hdt hord
  have hm0 : 0 < m := by rw [hmdef]; exact mul_pos hx hy
  have hd0 : 0 < d := by rw [hddef]; linarith
  have hd98 : d < 9/8 := by linarith
  have hmd : m ≤ d^2/4 := by
    rw [hmdef, hddef]; nlinarith [sq_nonneg (x - y)]
  have hm81 : m ≤ 81/256 := by
    have : d^2 ≤ (9/8)^2 := pow_le_pow_left₀ hd0.le hd98.le 2
    linarith
  have hK := K_bound t ht1 ht2.le
  have h3h : 1 ≤ 3 + h := by linarith
  have h3k : 1 ≤ 3 - k := by linarith
  have hS1 : (3+h)*h^2/4 ≤ S1 := by rw [e1]; linarith
  have hS2 : (3-k)*k^2/4 ≤ S2 := by rw [e2]; linarith
  have h1s := step1 s S1 S2 h m t _ hs0 hs1 hm0 hm81 hK hmain
  obtain ⟨hh0, hp43, hb49, hk2⟩ := step_bounds s S1 S2 h k m hs0 hs1 hm0 hm81 hS1 hS2 h3h h3k h1s
  have hs964 : s < 9/64 := by linarith
  have hk6 : k < 1/6 := by nlinarith only [hk2]
  have hk6' : -1/6 < k := by nlinarith only [hk2]
  have hA1 : A ≤ 1 := by linarith
  have hw1 := step_w1 s A Q1 E1 k hs0 hA0 hA1 hQ1 wsq1
  have hw2 := step_w2 s B Q2 E2 k hs0 (by linarith) hB0 (by linarith) hE2 wsq2
  have hkk := step_kk s k hs0 (by linarith) hk6
  have h2 : s*((3+h)*h^2/4) - s*h*m + 3/4*s^2*m + s*E1/(1 + 3*s) + 3*E2/7 < 0 := by
    have e1' : s*S1 = s*((3+h)*h^2/4) + s*Q1 := by rw [e1]; ring
    have e2' : (1-s)*S2 = (1-s)*((3-k)*k^2/4) + (1-s)*Q2 := by rw [e2]; ring
    linarith only [h1s, hw1, hw2, hkk, e1', e2']
  exact core_tail x y d h m s B E1 E2 _ _ hx hy hddef hmdef rfl rfl hs0 hd98 hh0 hp43 hb49
    (by linarith) (by linarith) h2 hord


/-- The contradiction in the ordered case, after localization and normalization: the
hypotheses are the normalized consequences of a maximum exceeding one. -/
theorem core (T : Fin n → Finset (Fin n)) (ρ : Fin n → ℕ) (hρ : ∀ i, ∀ j ∈ T i, ρ i < ρ j)
    (a b : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (c x y s t : ℝ) (hc : 0 ≤ c)
    (hx : 0 < x) (hy : 0 < y) (hsum : (∑ i, a i) + (∑ i, b i) + c + x + y = 3)
    (hs0 : 0 < s) (hs1 : s < 1) (ht1 : 1 ≤ t) (ht2 : t < 9/8) (hdt : x + y ≤ t)
    (hmain : s*(1 - P1f a b c x y) + (1-s)*(1 - P2f T a b c x y) + ((3+t)^4/(256*t) - 1)
      < s*(x*y)*((1 - ∑ i, a i) - s + (1-s)*(t-1)))
    (hsharp : t - 1 ≤ 7/4*s*(x*y)) : False := by
  have hQ1 : 0 ≤ ∑ i, a i * (b i - (y - (1 - ∑ i, a i)/2) - ((∑ i, b i) - 1))^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (ha i) (sq_nonneg _))
  have hQ2 : 0 ≤ ∑ i, b i * (tT T a i - (x + y - (1 - ∑ i, a i)) - ((∑ i, b i) - 1)/2)^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hb i) (sq_nonneg _))
  have hE2 : 0 ≤ ∑ i, b i * (tT T a i - (x + y - (1 - ∑ i, a i)))^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hb i) (sq_nonneg _))
  have wsq1 := wsq a (fun i => b i - (y - (1 - ∑ i, a i)/2)) ha ((∑ i, b i) - 1) (1/(3*s))
  have wsq2 := wsq (fun i => (1-s)*b i) (fun i => tT T a i - (x + y - (1 - ∑ i, a i)))
      (fun i => mul_nonneg (by linarith) (hb i)) (((∑ i, b i) - 1)/2) 1
  have r1 : ∑ i, (1-s)*b i * (tT T a i - (x + y - (1 - ∑ i, a i)))^2
      = (1-s)*∑ i, b i * (tT T a i - (x + y - (1 - ∑ i, a i)))^2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
  have r2 : ∑ i, (1-s)*b i * (tT T a i - (x + y - (1 - ∑ i, a i)) - ((∑ i, b i) - 1)/2)^2
      = (1-s)*∑ i, b i * (tT T a i - (x + y - (1 - ∑ i, a i)) - ((∑ i, b i) - 1)/2)^2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
  have r3 : ∑ i, (1-s)*b i = (1-s)*∑ i, b i := by rw [Finset.mul_sum]
  simp only [r1, r2, r3] at wsq2
  refine core_scalar (∑ i, a i) (∑ i, b i) c x y s t _ _ _ _ _ _
    (Finset.sum_nonneg (fun i _ => ha i)) (Finset.sum_nonneg (fun i _ => hb i)) hc hx hy hsum
    hs0 hs1 ht1 ht2 hdt (sq_id1 a b c x y hsum) (sq_id2 T a b c x y hsum) hQ1 hQ2 hE2
    wsq1 wsq2 ?_ hmain hsharp
  intro L Z hL hZ hZβ hLB
  exact order_step T ρ hρ a b ha hb L _ _ Z hL hZ hZβ hLB


/-! ## Hypergraph polynomials -/

/-- The polynomial `P_G(w) = ∑_{e ∈ G} ∏_{v ∈ e} w_v` of a hypergraph given by its edge set. -/
def Pg {α : Type*} (E : Finset (Finset α)) (w : α → ℝ) : ℝ := ∑ e ∈ E, ∏ z ∈ e, w z

/-! ## The construction -/

/-- Vertices: `u, v, c, x, y` (the five vertices of `Fin 5`) and two lists `a_i, b_i`. -/
abbrev Vtx (n : ℕ) := Fin 5 ⊕ (Fin n ⊕ Fin n)

variable {n : ℕ}

def vU : Vtx n := Sum.inl 0
def vV : Vtx n := Sum.inl 1
def vC : Vtx n := Sum.inl 2
def vX : Vtx n := Sum.inl 3
def vY : Vtx n := Sum.inl 4
def va (i : Fin n) : Vtx n := Sum.inr (Sum.inl i)
def vb (i : Fin n) : Vtx n := Sum.inr (Sum.inr i)

@[simp] lemma va_inj {i j : Fin n} : (va i : Vtx n) = va j ↔ i = j := by simp [va]
@[simp] lemma vb_inj {i j : Fin n} : (vb i : Vtx n) = vb j ↔ i = j := by simp [vb]
@[simp] lemma va_ne_vb {i j : Fin n} : (va i : Vtx n) ≠ vb j := by simp [va, vb]
@[simp] lemma vb_ne_va {i j : Fin n} : (vb i : Vtx n) ≠ va j := by simp [va, vb]
@[simp] lemma va_ne_U {i : Fin n} : (va i : Vtx n) ≠ vU := by simp [va, vU]
@[simp] lemma va_ne_V {i : Fin n} : (va i : Vtx n) ≠ vV := by simp [va, vV]
@[simp] lemma va_ne_C {i : Fin n} : (va i : Vtx n) ≠ vC := by simp [va, vC]
@[simp] lemma va_ne_X {i : Fin n} : (va i : Vtx n) ≠ vX := by simp [va, vX]
@[simp] lemma va_ne_Y {i : Fin n} : (va i : Vtx n) ≠ vY := by simp [va, vY]
@[simp] lemma vb_ne_U {i : Fin n} : (vb i : Vtx n) ≠ vU := by simp [vb, vU]
@[simp] lemma vb_ne_V {i : Fin n} : (vb i : Vtx n) ≠ vV := by simp [vb, vV]
@[simp] lemma vb_ne_C {i : Fin n} : (vb i : Vtx n) ≠ vC := by simp [vb, vC]
@[simp] lemma vb_ne_X {i : Fin n} : (vb i : Vtx n) ≠ vX := by simp [vb, vX]
@[simp] lemma vb_ne_Y {i : Fin n} : (vb i : Vtx n) ≠ vY := by simp [vb, vY]
@[simp] lemma U_ne_va {i : Fin n} : vU ≠ (va i : Vtx n) := (va_ne_U).symm
@[simp] lemma V_ne_va {i : Fin n} : vV ≠ (va i : Vtx n) := (va_ne_V).symm
@[simp] lemma C_ne_va {i : Fin n} : vC ≠ (va i : Vtx n) := (va_ne_C).symm
@[simp] lemma X_ne_va {i : Fin n} : vX ≠ (va i : Vtx n) := (va_ne_X).symm
@[simp] lemma Y_ne_va {i : Fin n} : vY ≠ (va i : Vtx n) := (va_ne_Y).symm
@[simp] lemma U_ne_vb {i : Fin n} : vU ≠ (vb i : Vtx n) := (vb_ne_U).symm
@[simp] lemma V_ne_vb {i : Fin n} : vV ≠ (vb i : Vtx n) := (vb_ne_V).symm
@[simp] lemma C_ne_vb {i : Fin n} : vC ≠ (vb i : Vtx n) := (vb_ne_C).symm
@[simp] lemma X_ne_vb {i : Fin n} : vX ≠ (vb i : Vtx n) := (vb_ne_X).symm
@[simp] lemma Y_ne_vb {i : Fin n} : vY ≠ (vb i : Vtx n) := (vb_ne_Y).symm
@[simp] lemma U_ne_V : (vU : Vtx n) ≠ vV := by simp [vU, vV]
@[simp] lemma U_ne_C : (vU : Vtx n) ≠ vC := by simp [vU, vC]
@[simp] lemma U_ne_X : (vU : Vtx n) ≠ vX := by simp [vU, vX]
@[simp] lemma U_ne_Y : (vU : Vtx n) ≠ vY := by simp [vU, vY]
@[simp] lemma V_ne_C : (vV : Vtx n) ≠ vC := by simp [vV, vC]
@[simp] lemma V_ne_X : (vV : Vtx n) ≠ vX := by simp [vV, vX]
@[simp] lemma V_ne_Y : (vV : Vtx n) ≠ vY := by simp [vV, vY]
@[simp] lemma C_ne_X : (vC : Vtx n) ≠ vX := by simp [vC, vX]
@[simp] lemma C_ne_Y : (vC : Vtx n) ≠ vY := by simp [vC, vY]
@[simp] lemma X_ne_Y : (vX : Vtx n) ≠ vY := by simp [vX, vY]
@[simp] lemma V_ne_U : (vV : Vtx n) ≠ vU := U_ne_V.symm
@[simp] lemma C_ne_U : (vC : Vtx n) ≠ vU := U_ne_C.symm
@[simp] lemma X_ne_U : (vX : Vtx n) ≠ vU := U_ne_X.symm
@[simp] lemma Y_ne_U : (vY : Vtx n) ≠ vU := U_ne_Y.symm
@[simp] lemma C_ne_V : (vC : Vtx n) ≠ vV := V_ne_C.symm
@[simp] lemma X_ne_V : (vX : Vtx n) ≠ vV := V_ne_X.symm
@[simp] lemma Y_ne_V : (vY : Vtx n) ≠ vV := V_ne_Y.symm
@[simp] lemma X_ne_C : (vX : Vtx n) ≠ vC := C_ne_X.symm
@[simp] lemma Y_ne_C : (vY : Vtx n) ≠ vC := C_ne_Y.symm
@[simp] lemma Y_ne_X : (vY : Vtx n) ≠ vX := X_ne_Y.symm

/-- The four-element set `{s₁, s₂, p, q}`. -/
def quad (s1 s2 p q : Vtx n) : Finset (Vtx n) := {s1, s2, p, q}

/-- Left factor sets and right factor sets of the two cubics. -/
def L1 (i : Fin n) : Finset (Vtx n) := {vb i, vC, vX}
def R1 (i : Fin n) : Finset (Vtx n) := insert vY ((univ.erase i).image vb)
def K1 (i : Fin n) : Finset (Vtx n × Vtx n) := (L1 i ×ˢ R1 i).erase (vX, vY)
def L2 (T : Fin n → Finset (Fin n)) (i : Fin n) : Finset (Vtx n) := insert vC ((T i).image va)
def R2 (T : Fin n → Finset (Fin n)) (i : Fin n) : Finset (Vtx n) :=
  insert vX (insert vY ((T i)ᶜ.image va))

/-- Edges `u a_i p q` of the first cubic, without the triples `a_i x y`. -/
def E1 : Finset (Finset (Vtx n)) :=
  univ.biUnion (fun i => (K1 i).image (fun pq => quad vU (va i) pq.1 pq.2))
/-- Edges `v b_i p q` of the second cubic. -/
def E2 (T : Fin n → Finset (Fin n)) : Finset (Finset (Vtx n)) :=
  univ.biUnion (fun i => (L2 T i ×ˢ R2 T i).image (fun pq => quad vV (vb i) pq.1 pq.2))
/-- The distinguished edge `u v x y`. -/
def Edist : Finset (Vtx n) := quad vU vV vX vY

/-- The 4-graph `G_T` of the written proof, as a set of 4-subsets of `Vtx n`. -/
def edges (T : Fin n → Finset (Fin n)) : Finset (Finset (Vtx n)) := insert Edist (E1 ∪ E2 T)

/-- The polynomial of the written proof,
`P = u (P₁ - A x y) + v P₂ + u v x y`. -/
def Pf (T : Fin n → Finset (Fin n)) (w : Vtx n → ℝ) : ℝ :=
  w vU * (P1f (fun i => w (va i)) (fun i => w (vb i)) (w vC) (w vX) (w vY)
      - (∑ i, w (va i)) * w vX * w vY)
    + w vV * P2f T (fun i => w (va i)) (fun i => w (vb i)) (w vC) (w vX) (w vY)
    + w vU * w vV * w vX * w vY

lemma quad_card (s1 s2 p q : Vtx n) (h12 : s1 ≠ s2) (h1p : s1 ≠ p) (h1q : s1 ≠ q)
    (h2p : s2 ≠ p) (h2q : s2 ≠ q) (hpq : p ≠ q) : (quad s1 s2 p q).card = 4 := by
  unfold quad
  rw [card_insert_of_notMem (by simp [h12, h1p, h1q]), card_insert_of_notMem (by simp [h2p, h2q]),
    card_pair hpq]

lemma quad_prod (w : Vtx n → ℝ) (s1 s2 p q : Vtx n) (h12 : s1 ≠ s2) (h1p : s1 ≠ p)
    (h1q : s1 ≠ q) (h2p : s2 ≠ p) (h2q : s2 ≠ q) (hpq : p ≠ q) :
    ∏ z ∈ quad s1 s2 p q, w z = w s1 * w s2 * (w p * w q) := by
  unfold quad
  rw [prod_insert (by simp [h12, h1p, h1q]), prod_insert (by simp [h2p, h2q]), prod_pair hpq]
  ring

/-- Summing over the edges `{s₁, s₂, p, q}` with `(p, q)` in a set of pairs from disjoint
`L × R`. -/
lemma sum_quad (w : Vtx n → ℝ) (s1 s2 : Vtx n) (L R : Finset (Vtx n))
    (K : Finset (Vtx n × Vtx n)) (hK : K ⊆ L ×ˢ R) (hLR : Disjoint L R)
    (h1 : s1 ∉ L ∪ R) (h2 : s2 ∉ L ∪ R) (h12 : s1 ≠ s2) :
    ∑ e ∈ K.image (fun pq => quad s1 s2 pq.1 pq.2), ∏ z ∈ e, w z
      = w s1 * w s2 * ∑ pq ∈ K, w pq.1 * w pq.2 := by
  have mem : ∀ pq ∈ K, pq.1 ∈ L ∧ pq.2 ∈ R := fun pq hpq => mem_product.1 (hK hpq)
  have ne : ∀ pq ∈ K, s1 ≠ pq.1 ∧ s1 ≠ pq.2 ∧ s2 ≠ pq.1 ∧ s2 ≠ pq.2 ∧ pq.1 ≠ pq.2 := by
    intro pq hpq
    obtain ⟨hl, hr⟩ := mem pq hpq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; exact h1 (mem_union_left _ hl)
    · rintro rfl; exact h1 (mem_union_right _ hr)
    · rintro rfl; exact h2 (mem_union_left _ hl)
    · rintro rfl; exact h2 (mem_union_right _ hr)
    · intro he; exact Finset.disjoint_left.1 hLR hl (he ▸ hr)
  rw [sum_image, mul_sum]
  · refine sum_congr rfl (fun pq hpq => ?_)
    obtain ⟨a1, a2, a3, a4, a5⟩ := ne pq hpq
    rw [quad_prod w _ _ _ _ h12 a1 a2 a3 a4 a5]
  · intro pq hpq pq' hpq' heq
    simp only at heq
    obtain ⟨hl, hr⟩ := mem pq hpq
    obtain ⟨hl', hr'⟩ := mem pq' hpq'
    obtain ⟨a1, a2, a3, a4, a5⟩ := ne pq hpq
    obtain ⟨b1, b2, b3, b4, b5⟩ := ne pq' hpq'
    have m1 : pq.1 ∈ quad s1 s2 pq'.1 pq'.2 := heq ▸ (by simp [quad])
    have m2 : pq.2 ∈ quad s1 s2 pq'.1 pq'.2 := heq ▸ (by simp [quad])
    simp only [quad, mem_insert, mem_singleton] at m1 m2
    have e1 : pq.1 = pq'.1 := by
      rcases m1 with h | h | h | h
      · exact absurd h.symm a1
      · exact absurd h.symm a3
      · exact h
      · exact absurd (h ▸ hr') (Finset.disjoint_left.1 hLR hl)
    have e2 : pq.2 = pq'.2 := by
      rcases m2 with h | h | h | h
      · exact absurd h.symm a2
      · exact absurd h.symm a4
      · exact absurd (h ▸ hl') (Finset.disjoint_right.1 hLR hr)
      · exact h
    exact Prod.ext e1 e2

lemma mem_L1 {i : Fin n} {z : Vtx n} : z ∈ L1 i ↔ z = vb i ∨ z = vC ∨ z = vX := by
  simp [L1]
lemma mem_R1 {i : Fin n} {z : Vtx n} : z ∈ R1 i ↔ z = vY ∨ ∃ j, j ≠ i ∧ vb j = z := by
  simp [R1]
lemma mem_L2 {T : Fin n → Finset (Fin n)} {i : Fin n} {z : Vtx n} :
    z ∈ L2 T i ↔ z = vC ∨ ∃ j ∈ T i, va j = z := by
  simp [L2]
lemma mem_R2 {T : Fin n → Finset (Fin n)} {i : Fin n} {z : Vtx n} :
    z ∈ R2 T i ↔ z = vX ∨ z = vY ∨ ∃ j, j ∉ T i ∧ va j = z := by
  simp [R2]

lemma disj1 (i : Fin n) : Disjoint (L1 i) (R1 i) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  rw [mem_L1] at hz; rw [mem_R1] at hz'
  rcases hz with rfl | rfl | rfl <;> rcases hz' with h | ⟨j, hj, h⟩ <;> simp_all

lemma disj2 (T : Fin n → Finset (Fin n)) (i : Fin n) : Disjoint (L2 T i) (R2 T i) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  rw [mem_L2] at hz; rw [mem_R2] at hz'
  rcases hz with rfl | ⟨j, hj, rfl⟩ <;> rcases hz' with h | h | ⟨k, hk, h⟩ <;> simp_all

lemma nm1 (i : Fin n) : (vU : Vtx n) ∉ L1 i ∪ R1 i ∧ va i ∉ L1 i ∪ R1 i ∧ (vV : Vtx n) ∉ L1 i ∪ R1 i := by
  simp only [mem_union, mem_L1, mem_R1]
  refine ⟨?_, ?_, ?_⟩ <;> simp

lemma nm2 (T : Fin n → Finset (Fin n)) (i : Fin n) :
    (vV : Vtx n) ∉ L2 T i ∪ R2 T i ∧ vb i ∉ L2 T i ∪ R2 T i ∧ (vU : Vtx n) ∉ L2 T i ∪ R2 T i := by
  simp only [mem_union, mem_L2, mem_R2]
  refine ⟨?_, ?_, ?_⟩ <;> simp

lemma sum_L1 (w : Vtx n → ℝ) (i : Fin n) : ∑ z ∈ L1 i, w z = w (vb i) + w vC + w vX := by
  simp [L1, sum_insert, add_assoc]

lemma sum_R1 (w : Vtx n → ℝ) (i : Fin n) :
    ∑ z ∈ R1 i, w z = w vY + ((∑ j, w (vb j)) - w (vb i)) := by
  unfold R1
  rw [sum_insert (by simp), sum_image (by intro j _ k _ h; simpa using h),
    sum_erase_eq_sub (mem_univ i)]

lemma sum_L2 (w : Vtx n → ℝ) (T : Fin n → Finset (Fin n)) (i : Fin n) :
    ∑ z ∈ L2 T i, w z = w vC + tT T (fun j => w (va j)) i := by
  unfold L2 tT
  rw [sum_insert (by simp), sum_image (by intro j _ k _ h; simpa using h)]

lemma sum_R2 (w : Vtx n → ℝ) (T : Fin n → Finset (Fin n)) (i : Fin n) :
    ∑ z ∈ R2 T i, w z = w vX + w vY + ((∑ j, w (va j)) - tT T (fun j => w (va j)) i) := by
  unfold R2 tT
  rw [sum_insert (by simp), sum_insert (by simp), sum_image (by intro j _ k _ h; simpa using h)]
  rw [← sum_compl_add_sum (T i) (fun j => w (va j))]
  ring

lemma mem_img1 {i : Fin n} {e : Finset (Vtx n)}
    (he : e ∈ (K1 i).image (fun pq => quad vU (va i) pq.1 pq.2)) :
    vU ∈ e ∧ vV ∉ e ∧ ∀ j, va j ∈ e → j = i := by
  obtain ⟨pq, hpq, rfl⟩ := mem_image.1 he
  have hm := mem_product.1 (mem_of_mem_erase hpq)
  rw [mem_L1] at hm; rw [mem_R1] at hm
  obtain ⟨h1, h2⟩ := hm
  refine ⟨by simp [quad], ?_, ?_⟩
  · simp only [quad, mem_insert, mem_singleton, not_or]
    refine ⟨by simp, by simp, ?_, ?_⟩
    · rcases h1 with h | h | h <;> rw [h] <;> simp
    · rcases h2 with h | ⟨j, -, h⟩
      · rw [h]; simp
      · rw [← h]; simp
  · intro j hj
    simp only [quad, mem_insert, mem_singleton] at hj
    rcases hj with h | h | h | h
    · simp at h
    · simpa using h
    · rcases h1 with h' | h' | h' <;> rw [h'] at h <;> simp at h
    · rcases h2 with h' | ⟨k, -, h'⟩
      · rw [h'] at h; simp at h
      · rw [← h'] at h; simp at h

lemma mem_img2 {T : Fin n → Finset (Fin n)} {i : Fin n} {e : Finset (Vtx n)}
    (he : e ∈ (L2 T i ×ˢ R2 T i).image (fun pq => quad vV (vb i) pq.1 pq.2)) :
    vV ∈ e ∧ vU ∉ e ∧ ∀ j, vb j ∈ e → j = i := by
  obtain ⟨pq, hpq, rfl⟩ := mem_image.1 he
  have hm := mem_product.1 hpq
  rw [mem_L2] at hm; rw [mem_R2] at hm
  obtain ⟨h1, h2⟩ := hm
  refine ⟨by simp [quad], ?_, ?_⟩
  · simp only [quad, mem_insert, mem_singleton, not_or]
    refine ⟨by simp, by simp, ?_, ?_⟩
    · rcases h1 with h | ⟨j, -, h⟩
      · rw [h]; simp
      · rw [← h]; simp
    · rcases h2 with h | h | ⟨j, -, h⟩
      · rw [h]; simp
      · rw [h]; simp
      · rw [← h]; simp
  · intro j hj
    simp only [quad, mem_insert, mem_singleton] at hj
    rcases hj with h | h | h | h
    · simp at h
    · simpa using h
    · rcases h1 with h' | ⟨k, -, h'⟩
      · rw [h'] at h; simp at h
      · rw [← h'] at h; simp at h
    · rcases h2 with h' | h' | ⟨k, -, h'⟩
      · rw [h'] at h; simp at h
      · rw [h'] at h; simp at h
      · rw [← h'] at h; simp at h

lemma sum_E1 (w : Vtx n → ℝ) :
    ∑ e ∈ (E1 : Finset (Finset (Vtx n))), ∏ z ∈ e, w z
      = w vU * (P1f (fun i => w (va i)) (fun i => w (vb i)) (w vC) (w vX) (w vY)
          - (∑ i, w (va i)) * w vX * w vY) := by
  unfold E1
  rw [sum_biUnion]
  · have : ∀ i, ∑ e ∈ (K1 i).image (fun pq => quad vU (va i) pq.1 pq.2), ∏ z ∈ e, w z
        = w vU * (w (va i) * ((w (vb i) + w vC + w vX) * (w vY + ((∑ j, w (vb j)) - w (vb i)))
            - w vX * w vY)) := by
      intro i
      rw [sum_quad w vU (va i) (L1 i) (R1 i) (K1 i) (erase_subset _ _) (disj1 i) (nm1 i).1
        (nm1 i).2.1 (by simp)]
      unfold K1
      rw [sum_erase_eq_sub (mem_product.2 ⟨by simp [L1], by simp [R1]⟩), sum_product,
        ← sum_mul_sum, sum_L1, sum_R1]
      ring
    rw [sum_congr rfl (fun i _ => this i), ← mul_sum]
    unfold P1f
    congr 1
    simp only [Finset.sum_mul]
    rw [← sum_sub_distrib]
    refine sum_congr rfl (fun i _ => by ring)
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he he'
    exact hij ((mem_img1 he').2.2 i (by
      obtain ⟨pq, -, rfl⟩ := mem_image.1 he; simp [quad]))

lemma sum_E2 (w : Vtx n → ℝ) (T : Fin n → Finset (Fin n)) :
    ∑ e ∈ E2 T, ∏ z ∈ e, w z
      = w vV * P2f T (fun i => w (va i)) (fun i => w (vb i)) (w vC) (w vX) (w vY) := by
  unfold E2
  rw [sum_biUnion]
  · have : ∀ i, ∑ e ∈ (L2 T i ×ˢ R2 T i).image (fun pq => quad vV (vb i) pq.1 pq.2), ∏ z ∈ e, w z
        = w vV * (w (vb i) * ((w vC + tT T (fun j => w (va j)) i) *
            (w vX + w vY + ((∑ j, w (va j)) - tT T (fun j => w (va j)) i)))) := by
      intro i
      rw [sum_quad w vV (vb i) (L2 T i) (R2 T i) _ subset_rfl (disj2 T i) (nm2 T i).1
        (nm2 T i).2.1 (by simp)]
      rw [sum_product, ← sum_mul_sum, sum_L2, sum_R2]
      ring
    rw [sum_congr rfl (fun i _ => this i), ← mul_sum]
    unfold P2f
    congr 1
    refine sum_congr rfl (fun i _ => by ring)
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he he'
    exact hij ((mem_img2 he').2.2 i (by
      obtain ⟨pq, -, rfl⟩ := mem_image.1 he; simp [quad]))

lemma mem_E1 {e : Finset (Vtx n)} (he : e ∈ (E1 : Finset (Finset (Vtx n)))) : vU ∈ e ∧ vV ∉ e := by
  obtain ⟨i, -, hi⟩ := mem_biUnion.1 he
  exact ⟨(mem_img1 hi).1, (mem_img1 hi).2.1⟩

lemma mem_E2 {T : Fin n → Finset (Fin n)} {e : Finset (Vtx n)} (he : e ∈ E2 T) :
    vV ∈ e ∧ vU ∉ e := by
  obtain ⟨i, -, hi⟩ := mem_biUnion.1 he
  exact ⟨(mem_img2 hi).1, (mem_img2 hi).2.1⟩

/-- The polynomial of the constructed 4-graph is the formula `P` of the written proof. -/
theorem Pg_edges (T : Fin n → Finset (Fin n)) (w : Vtx n → ℝ) : Pg (edges T) w = Pf T w := by
  unfold Pg edges Pf
  rw [sum_insert, sum_union, sum_E1, sum_E2]
  · unfold Edist
    rw [quad_prod w _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    ring
  · rw [Finset.disjoint_left]
    intro e he he'
    exact (mem_E2 he').2 (mem_E1 he).1
  · intro h
    rcases mem_union.1 h with h | h
    · exact (mem_E1 h).2 (by simp [Edist, quad])
    · exact (mem_E2 h).2 (by simp [Edist, quad])


/-! ## Homogeneity and the edge sizes -/

lemma Pg_smul {α : Type*} (E : Finset (Finset α)) (hE : ∀ e ∈ E, e.card = 4) (w : α → ℝ)
    (r : ℝ) : Pg E (fun z => r * w z) = r^4 * Pg E w := by
  unfold Pg
  rw [mul_sum]
  refine sum_congr rfl (fun e he => ?_)
  rw [prod_mul_distrib, prod_const, hE e he]

lemma edges_card (T : Fin n → Finset (Fin n)) : ∀ e ∈ edges T, e.card = 4 := by
  intro e he
  rcases mem_insert.1 he with rfl | he
  · exact quad_card _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  rcases mem_union.1 he with he | he
  · obtain ⟨i, -, hi⟩ := mem_biUnion.1 he
    obtain ⟨pq, hpq, rfl⟩ := mem_image.1 hi
    have hm := mem_product.1 (mem_of_mem_erase hpq)
    have h1 := (nm1 i).1
    have h2 := (nm1 i).2.1
    refine quad_card _ _ _ _ (by simp) ?_ ?_ ?_ ?_ ?_
    · intro h; exact h1 (mem_union_left _ (h ▸ hm.1))
    · intro h; exact h1 (mem_union_right _ (h ▸ hm.2))
    · intro h; exact h2 (mem_union_left _ (h ▸ hm.1))
    · intro h; exact h2 (mem_union_right _ (h ▸ hm.2))
    · intro h; exact Finset.disjoint_left.1 (disj1 i) hm.1 (h ▸ hm.2)
  · obtain ⟨i, -, hi⟩ := mem_biUnion.1 he
    obtain ⟨pq, hpq, rfl⟩ := mem_image.1 hi
    have hm := mem_product.1 hpq
    have h1 := (nm2 T i).1
    have h2 := (nm2 T i).2.1
    refine quad_card _ _ _ _ (by simp) ?_ ?_ ?_ ?_ ?_
    · intro h; exact h1 (mem_union_left _ (h ▸ hm.1))
    · intro h; exact h1 (mem_union_right _ (h ▸ hm.2))
    · intro h; exact h2 (mem_union_left _ (h ▸ hm.1))
    · intro h; exact h2 (mem_union_right _ (h ▸ hm.2))
    · intro h; exact Finset.disjoint_left.1 (disj2 T i) hm.1 (h ▸ hm.2)

lemma Pf_smul (T : Fin n → Finset (Fin n)) (w : Vtx n → ℝ) (r : ℝ) :
    Pf T (fun z => r * w z) = r^4 * Pf T w := by
  rw [← Pg_edges, ← Pg_edges, Pg_smul _ (edges_card T)]

lemma sum_Vtx (f : Vtx n → ℝ) :
    ∑ z, f z = f vU + f vV + f vC + f vX + f vY + (∑ i, f (va i)) + ∑ i, f (vb i) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_five]
  simp only [vU, vV, vC, vX, vY, va, vb]
  ring

/-! ## Coordinatewise linearity -/

lemma P1f_addx (a b : Fin n → ℝ) (c x y τ : ℝ) :
    P1f a b c (x + τ) y = P1f a b c x y + τ * ∑ i, a i * ((∑ j, b j) - b i + y) := by
  unfold P1f; rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl (fun i _ => by ring)

lemma P1f_addy (a b : Fin n → ℝ) (c x y τ : ℝ) :
    P1f a b c x (y + τ) = P1f a b c x y + τ * ∑ i, a i * (b i + c + x) := by
  unfold P1f; rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl (fun i _ => by ring)

lemma P2f_addx (T : Fin n → Finset (Fin n)) (a b : Fin n → ℝ) (c x y τ : ℝ) :
    P2f T a b c (x + τ) y = P2f T a b c x y + τ * ∑ i, b i * (c + tT T a i) := by
  unfold P2f; rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl (fun i _ => by ring)

lemma P2f_addy (T : Fin n → Finset (Fin n)) (a b : Fin n → ℝ) (c x y τ : ℝ) :
    P2f T a b c x (y + τ) = P2f T a b c x y + τ * ∑ i, b i * (c + tT T a i) := by
  unfold P2f; rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl (fun i _ => by ring)

/-- Abbreviations for the two lists of weights. -/
def wa (w : Vtx n → ℝ) : Fin n → ℝ := fun i => w (va i)
def wb (w : Vtx n → ℝ) : Fin n → ℝ := fun i => w (vb i)

lemma Pf_eq (T : Fin n → Finset (Fin n)) (w : Vtx n → ℝ) :
    Pf T w = w vU * (P1f (wa w) (wb w) (w vC) (w vX) (w vY) - (∑ i, wa w i) * w vX * w vY)
      + w vV * P2f T (wa w) (wb w) (w vC) (w vX) (w vY) + w vU * w vV * w vX * w vY := rfl

/-- The partial derivatives of `P` at the four vertices of the distinguished edge. -/
def Du (w : Vtx n → ℝ) : ℝ :=
  P1f (wa w) (wb w) (w vC) (w vX) (w vY) - (∑ i, wa w i) * w vX * w vY + w vV * w vX * w vY
def Dv (T : Fin n → Finset (Fin n)) (w : Vtx n → ℝ) : ℝ :=
  P2f T (wa w) (wb w) (w vC) (w vX) (w vY) + w vU * w vX * w vY
def Dx (T : Fin n → Finset (Fin n)) (w : Vtx n → ℝ) : ℝ :=
  w vU * (∑ i, wa w i * ((∑ j, wb w j) - wb w i + w vY) - (∑ i, wa w i) * w vY)
    + w vV * ∑ i, wb w i * (w vC + tT T (wa w) i) + w vU * w vV * w vY
def Dy (T : Fin n → Finset (Fin n)) (w : Vtx n → ℝ) : ℝ :=
  w vU * (∑ i, wa w i * (wb w i + w vC + w vX) - (∑ i, wa w i) * w vX)
    + w vV * ∑ i, wb w i * (w vC + tT T (wa w) i) + w vU * w vV * w vX

lemma wa_upd (w : Vtx n → ℝ) (p : Vtx n) (r : ℝ) (hp : ∀ i, va i ≠ p) :
    wa (Function.update w p r) = wa w := by
  funext i; simp [wa, Function.update_of_ne (hp i)]
lemma wb_upd (w : Vtx n → ℝ) (p : Vtx n) (r : ℝ) (hp : ∀ i, vb i ≠ p) :
    wb (Function.update w p r) = wb w := by
  funext i; simp [wb, Function.update_of_ne (hp i)]

lemma Pf_updU (T : Fin n → Finset (Fin n)) (w : Vtx n → ℝ) (τ : ℝ) :
    Pf T (Function.update w vU (w vU + τ)) = Pf T w + τ * Du w := by
  rw [Pf_eq, Pf_eq, wa_upd _ _ _ (fun i => va_ne_U), wb_upd _ _ _ (fun i => vb_ne_U)]
  simp only [Du, Function.update_self, Function.update_of_ne V_ne_U, Function.update_of_ne C_ne_U,
    Function.update_of_ne X_ne_U, Function.update_of_ne Y_ne_U]
  ring

lemma Pf_updV (T : Fin n → Finset (Fin n)) (w : Vtx n → ℝ) (τ : ℝ) :
    Pf T (Function.update w vV (w vV + τ)) = Pf T w + τ * Dv T w := by
  rw [Pf_eq, Pf_eq, wa_upd _ _ _ (fun i => va_ne_V), wb_upd _ _ _ (fun i => vb_ne_V)]
  simp only [Dv, Function.update_self, Function.update_of_ne U_ne_V, Function.update_of_ne C_ne_V,
    Function.update_of_ne X_ne_V, Function.update_of_ne Y_ne_V]
  ring

lemma Pf_updX (T : Fin n → Finset (Fin n)) (w : Vtx n → ℝ) (τ : ℝ) :
    Pf T (Function.update w vX (w vX + τ)) = Pf T w + τ * Dx T w := by
  rw [Pf_eq, Pf_eq, wa_upd _ _ _ (fun i => va_ne_X), wb_upd _ _ _ (fun i => vb_ne_X)]
  simp only [Dx, Function.update_self, Function.update_of_ne U_ne_X, Function.update_of_ne C_ne_X,
    Function.update_of_ne V_ne_X, Function.update_of_ne Y_ne_X, P1f_addx, P2f_addx]
  ring

lemma Pf_updY (T : Fin n → Finset (Fin n)) (w : Vtx n → ℝ) (τ : ℝ) :
    Pf T (Function.update w vY (w vY + τ)) = Pf T w + τ * Dy T w := by
  rw [Pf_eq, Pf_eq, wa_upd _ _ _ (fun i => va_ne_Y), wb_upd _ _ _ (fun i => vb_ne_Y)]
  simp only [Dy, Function.update_self, Function.update_of_ne U_ne_Y, Function.update_of_ne C_ne_Y,
    Function.update_of_ne V_ne_Y, Function.update_of_ne X_ne_Y, P1f_addy, P2f_addy]
  ring


/-! ## Maximizers and the first-order conditions -/

/-- Nonnegative weights of total `4`. -/
def Simplex (n : ℕ) : Set (Vtx n → ℝ) := {w | (∀ z, 0 ≤ w z) ∧ ∑ z, w z = 4}

lemma simplex_compact (n : ℕ) : IsCompact (Simplex n) := by
  have hK : IsCompact (Set.univ.pi (fun _ : Vtx n => Set.Icc (0:ℝ) 4)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  refine hK.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {w : Vtx n → ℝ | ∀ z, 0 ≤ w z} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter (fun z => isClosed_le continuous_const (continuous_apply z))
    have h2 : IsClosed {w : Vtx n → ℝ | ∑ z, w z = 4} :=
      isClosed_eq (continuous_finsetSum _ (fun z _ => continuous_apply z)) continuous_const
    exact h1.inter h2
  · intro w hw
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]
    intro z
    refine ⟨hw.1 z, ?_⟩
    rw [← hw.2]
    exact Finset.single_le_sum (f := w) (fun z _ => hw.1 z) (Finset.mem_univ z)

lemma Pf_continuous (T : Fin n → Finset (Fin n)) : Continuous (fun w => Pf T w) := by
  unfold Pf P1f P2f tT
  fun_prop

lemma simplex_nonempty (n : ℕ) : (Simplex n).Nonempty := by
  refine ⟨Pi.single vU 4, ?_, ?_⟩
  · intro z
    by_cases h : z = vU
    · subst h; simp
    · simp [h]
  · rw [Fintype.sum_pi_single']

/-- The scalar first-order condition. -/
lemma kkt_scalar (V D W0 : ℝ) (hW0 : 0 < W0)
    (h : ∀ τ, -W0 < τ → 256*(V + τ*D) ≤ V*(4+τ)^4) : D = V := by
  let g : ℝ → ℝ := fun τ => V*(4+τ)^4 - 256*(V + τ*D)
  have hmin : IsLocalMin g 0 := by
    have : Set.Ioi (-W0) ∈ nhds (0:ℝ) := Ioi_mem_nhds (by linarith)
    filter_upwards [this] with τ hτ
    simp only [g]
    have := h τ hτ
    have e : V*(4+0)^4 - 256*(V+0*D) = 0 := by ring
    rw [e]
    linarith
  have hder : HasDerivAt g (V*(4*(4+0)^3*1) - 256*(0 + 1*D)) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ => 4 + τ) 1 0 := (hasDerivAt_id 0).const_add 4
    have h2 := h1.pow 4
    have h3 : HasDerivAt (fun τ : ℝ => V + τ*D) (0 + 1*D) 0 :=
      (hasDerivAt_const 0 V).add ((hasDerivAt_id 0).mul_const D)
    have := (h2.const_mul V).sub (h3.const_mul 256)
    convert this using 1
  have := hmin.hasDerivAt_eq_zero hder
  linarith

/-- At a maximizer on the simplex, a coordinate in which `P` is affine with slope `D` and which
carries positive weight has `D = max`. -/
lemma kkt_simplex (T : Fin n → Finset (Fin n)) (w : Vtx n → ℝ) (hw : w ∈ Simplex n)
    (hmax : ∀ w' ∈ Simplex n, Pf T w' ≤ Pf T w) (p : Vtx n) (hp : 0 < w p) (D : ℝ)
    (hD : ∀ τ, Pf T (Function.update w p (w p + τ)) = Pf T w + τ * D) : D = Pf T w := by
  apply kkt_scalar (Pf T w) D (w p) hp
  intro τ hτ
  have hp4 : w p ≤ 4 := by
    rw [← hw.2]; exact Finset.single_le_sum (f := w) (fun z _ => hw.1 z) (Finset.mem_univ p)
  have h4 : 0 < 4 + τ := by linarith
  set w1 := Function.update w p (w p + τ) with hw1
  have hsum1 : ∑ z, w1 z = 4 + τ := by
    rw [hw1, Finset.sum_update_of_mem (Finset.mem_univ p)]
    have := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ p) w
    rw [hw.2] at this
    linarith
  have hw1n : ∀ z, 0 ≤ w1 z := by
    intro z
    by_cases hz : z = p
    · subst hz; simp [hw1]; linarith
    · simp [hw1, Function.update_of_ne hz, hw.1 z]
  have hmem : (fun z => (4/(4+τ)) * w1 z) ∈ Simplex n := by
    refine ⟨fun z => mul_nonneg (by positivity) (hw1n z), ?_⟩
    rw [← mul_sum, hsum1]; field_simp
  have := hmax _ hmem
  rw [Pf_smul, hD] at this
  rw [div_pow] at this
  have h44 : (0:ℝ) < (4+τ)^4 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ h44] at this
  linarith

/-! ## Auxiliary facts about the two cubics -/

lemma tT_nonneg (T : Fin n → Finset (Fin n)) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (i : Fin n) :
    0 ≤ tT T a i := Finset.sum_nonneg (fun j _ => ha j)

lemma tT_le (T : Fin n → Finset (Fin n)) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (i : Fin n) :
    tT T a i ≤ ∑ j, a j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => ha j)

lemma le_sum_b (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (i : Fin n) : b i ≤ ∑ j, b j :=
  Finset.single_le_sum (f := b) (fun j _ => hb j) (Finset.mem_univ i)

lemma P1_split (a b : Fin n → ℝ) (c x y : ℝ) :
    P1f a b c x y = ∑ i, a i * (b i + c) * ((∑ j, b j) - b i)
      + x * ∑ i, a i * ((∑ j, b j) - b i + y) + y * ∑ i, a i * (b i + c + x)
      - x * y * ∑ i, a i := by
  unfold P1f
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => by ring)

lemma P2_split (T : Fin n → Finset (Fin n)) (a b : Fin n → ℝ) (c x y : ℝ) :
    P2f T a b c x y = ∑ i, b i * (c + tT T a i) * ((∑ j, a j) - tT T a i)
      + (x + y) * ∑ i, b i * (c + tT T a i) := by
  unfold P2f
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by ring)

lemma P1f_le (a b : Fin n → ℝ) (c x y : ℝ) (ha : ∀ i, 0 ≤ a i) :
    P1f a b c x y ≤ (∑ i, a i) * ((∑ i, b i) + c + x + y)^2/4 := by
  unfold P1f
  rw [sum_mul, sum_div]
  refine sum_le_sum (fun i _ => ?_)
  have := sq_nonneg ((b i + c + x) - ((∑ j, b j) - b i + y))
  have := mul_le_mul_of_nonneg_left
    (show (b i + c + x) * ((∑ j, b j) - b i + y) ≤ ((∑ i, b i) + c + x + y)^2/4 by nlinarith)
    (ha i)
  linarith [show a i * (b i + c + x) * ((∑ j, b j) - b i + y)
    = a i * ((b i + c + x) * ((∑ j, b j) - b i + y)) by ring]

lemma P2f_le (T : Fin n → Finset (Fin n)) (a b : Fin n → ℝ) (c x y : ℝ) (hb : ∀ i, 0 ≤ b i) :
    P2f T a b c x y ≤ (∑ i, b i) * ((∑ i, a i) + c + x + y)^2/4 := by
  unfold P2f
  rw [sum_mul, sum_div]
  refine sum_le_sum (fun i _ => ?_)
  have := sq_nonneg ((c + tT T a i) - ((∑ j, a j) - tT T a i + x + y))
  have := mul_le_mul_of_nonneg_left
    (show (c + tT T a i) * ((∑ j, a j) - tT T a i + x + y) ≤ ((∑ i, a i) + c + x + y)^2/4 by
      nlinarith)
    (hb i)
  linarith [show b i * (c + tT T a i) * ((∑ j, a j) - tT T a i + x + y)
    = b i * ((c + tT T a i) * ((∑ j, a j) - tT T a i + x + y)) by ring]

lemma P1f_sub_nonneg (a b : Fin n → ℝ) (c x y : ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ P1f a b c x y - (∑ i, a i) * x * y := by
  unfold P1f
  rw [sum_mul, sum_mul, ← sum_sub_distrib]
  refine sum_nonneg (fun i _ => ?_)
  have h1 := le_sum_b b hb i
  have : x * y ≤ (b i + c + x) * ((∑ j, b j) - b i + y) :=
    mul_le_mul (by linarith [hb i]) (by linarith) hy (by linarith [hb i])
  have := mul_le_mul_of_nonneg_left this (ha i)
  linarith [show a i * (b i + c + x) * ((∑ j, b j) - b i + y)
    = a i * ((b i + c + x) * ((∑ j, b j) - b i + y)) by ring]

lemma P2f_nonneg (T : Fin n → Finset (Fin n)) (a b : Fin n → ℝ) (c x y : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ P2f T a b c x y := by
  unfold P2f
  refine sum_nonneg (fun i _ => ?_)
  have := tT_nonneg T a ha i
  have := tT_le T a ha i
  have := hb i
  positivity

lemma P1f_div (a b : Fin n → ℝ) (c x y l : ℝ) (hl : l ≠ 0) :
    P1f (fun i => a i / l) (fun i => b i / l) (c / l) (x / l) (y / l) = P1f a b c x y / l^3 := by
  unfold P1f
  rw [sum_div]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← sum_div]
  field_simp

lemma tT_div (T : Fin n → Finset (Fin n)) (a : Fin n → ℝ) (l : ℝ) (i : Fin n) :
    tT T (fun i => a i / l) i = tT T a i / l := by
  unfold tT; rw [sum_div]

lemma P2f_div (T : Fin n → Finset (Fin n)) (a b : Fin n → ℝ) (c x y l : ℝ) (hl : l ≠ 0) :
    P2f T (fun i => a i / l) (fun i => b i / l) (c / l) (x / l) (y / l)
      = P2f T a b c x y / l^3 := by
  unfold P2f
  rw [sum_div]
  refine sum_congr rfl (fun i _ => ?_)
  rw [tT_div, ← sum_div]
  field_simp

/-! ## Scalar facts for the localization -/

lemma cubic_amgm (A R : ℝ) (hA : 0 ≤ A) (hR : 0 ≤ R) : A * R^2 / 4 ≤ (A + R)^3 / 27 := by
  nlinarith [mul_nonneg (sq_nonneg (2*A - R)) (by linarith : 0 ≤ A + 4*R)]

lemma quartic_amgm (σ : ℝ) (h0 : 0 ≤ σ) (h4 : σ ≤ 4) : σ * ((4 - σ)^3 / 27) ≤ 1 := by
  nlinarith [mul_nonneg (sq_nonneg (σ - 1)) (by nlinarith : 0 ≤ σ^2 - 10*σ + 27)]

lemma z_small (z : ℝ) (h0 : 0 < z) (h1 : z ≤ 1) (h : z < ((1 + z)/2)^4) : z < 9/100 := by
  by_contra hc
  push Not at hc
  have : (1+z)^4 - 16*z = (z - 1)*(z^3 + 5*z^2 + 11*z - 1) := by ring
  have h2 : 0 ≤ z^3 + 5*z^2 + 11*z - 1 := by nlinarith
  have h3 : (z - 1)*(z^3 + 5*z^2 + 11*z - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) h2
  have : ((1 + z)/2)^4 = (1+z)^4/16 := by ring
  linarith

/-- The algebraic identity behind the normalization. -/
lemma norm_identity (U V0 P1 P2 A X Y l : ℝ) (hl : 0 < l) (hq : U + V0 = 4 - 3*l)
    (hq0 : 0 < U + V0) :
    U/(U+V0)*(1 - P1/l^3) + (1 - U/(U+V0))*(1 - P2/l^3)
      + ((3 + (U+V0)/l)^4/(256*((U+V0)/l)) - 1)
      + (U*(P1 - A*X*Y) + V0*P2 + U*V0*X*Y - 1)/((U+V0)*l^3)
    = U/(U+V0)*((X/l)*(Y/l))*((1 - A/l) - U/(U+V0) + (1 - U/(U+V0))*((U+V0)/l - 1)) := by
  have hV0 : V0 = 4 - 3*l - U := by linarith
  subst hV0
  have h4 : (4:ℝ) - 3*l ≠ 0 := by
    have : U + (4 - 3*l - U) = 4 - 3*l := by ring
    rw [← this]; exact hq0.ne'
  have e : U + (4 - 3*l - U) = 4 - 3*l := by ring
  rw [e] at *
  have e2 : 3 + (4 - 3*l)/l = 4/l := by field_simp; ring
  rw [e2]
  field_simp
  ring

/-! ## The ordered bound -/

set_option maxHeartbeats 1000000 in
/-- **Ordered case.** At a maximizer on the simplex, an ordered graph has value at most one. -/
theorem ordered_max_le_one (T : Fin n → Finset (Fin n)) (ρ : Fin n → ℕ)
    (hρ : ∀ i, ∀ j ∈ T i, ρ i < ρ j) (w : Vtx n → ℝ) (hw : w ∈ Simplex n)
    (hmax : ∀ w' ∈ Simplex n, Pf T w' ≤ Pf T w) : Pf T w ≤ 1 := by
  by_contra hV1
  push Not at hV1
  obtain ⟨V, hVdef⟩ : ∃ V, V = Pf T w := ⟨_, rfl⟩
  rw [← hVdef] at hV1
  have hnn := hw.1
  have hsum : w vU + w vV + w vC + w vX + w vY + (∑ i, wa w i) + (∑ i, wb w i) = 4 := by
    rw [← hw.2, sum_Vtx]; rfl
  have ha : ∀ i, 0 ≤ wa w i := fun i => hnn _
  have hb : ∀ i, 0 ≤ wb w i := fun i => hnn _
  -- first-order conditions
  have kU : w vU * Du w = w vU * V := by
    rcases (hnn vU).eq_or_lt with h0 | hpos
    · rw [← h0]; ring
    · rw [kkt_simplex T w hw hmax vU hpos (Du w) (Pf_updU T w), hVdef]
  have kV : w vV * Dv T w = w vV * V := by
    rcases (hnn vV).eq_or_lt with h0 | hpos
    · rw [← h0]; ring
    · rw [kkt_simplex T w hw hmax vV hpos (Dv T w) (Pf_updV T w), hVdef]
  have kX : w vX * Dx T w = w vX * V := by
    rcases (hnn vX).eq_or_lt with h0 | hpos
    · rw [← h0]; ring
    · rw [kkt_simplex T w hw hmax vX hpos (Dx T w) (Pf_updX T w), hVdef]
  have kY : w vY * Dy T w = w vY * V := by
    rcases (hnn vY).eq_or_lt with h0 | hpos
    · rw [← h0]; ring
    · rw [kkt_simplex T w hw hmax vY hpos (Dy T w) (Pf_updY T w), hVdef]
  have hVeq := Pf_eq T w
  rw [← hVdef] at hVeq
  have hUV : w vU * Du w + w vV * Dv T w = V + w vU * w vV * w vX * w vY := by
    rw [hVeq]; unfold Du Dv; ring
  have hXY : w vX * Dx T w + w vY * Dy T w
      + w vU * (∑ i, wa w i * (wb w i + w vC) * ((∑ j, wb w j) - wb w i))
      + w vV * (∑ i, wb w i * (w vC + tT T (wa w) i) * ((∑ j, wa w j) - tT T (wa w) i))
      = V + w vU * w vV * w vX * w vY := by
    rw [hVeq, P1_split, P2_split]; unfold Dx Dy; ring
  have hG1 : 0 ≤ ∑ i, wa w i * (wb w i + w vC) * ((∑ j, wb w j) - wb w i) := by
    refine sum_nonneg (fun i _ => ?_)
    have := le_sum_b (wb w) hb i
    have := ha i; have := hb i; have := hnn vC
    have : 0 ≤ (∑ j, wb w j) - wb w i := by linarith
    positivity
  have hG2 : 0 ≤ ∑ i, wb w i * (w vC + tT T (wa w) i) * ((∑ j, wa w j) - tT T (wa w) i) := by
    refine sum_nonneg (fun i _ => ?_)
    have := tT_le T (wa w) ha i
    have := tT_nonneg T (wa w) ha i
    have := hb i; have := hnn vC
    have : 0 ≤ (∑ j, wa w j) - tT T (wa w) i := by linarith
    positivity
  have hP1 := P1f_sub_nonneg (wa w) (wb w) (w vC) (w vX) (w vY) ha hb (hnn _) (hnn _) (hnn _)
  have hP2 := P2f_nonneg T (wa w) (wb w) (w vC) (w vX) (w vY) ha hb (hnn _) (hnn _) (hnn _)
  have hA0 : 0 ≤ ∑ i, wa w i := sum_nonneg (fun i _ => ha i)
  have hB0 : 0 ≤ ∑ i, wb w i := sum_nonneg (fun i _ => hb i)
  -- the distinguished edge has positive weight
  have hprod : 0 < w vU * w vV * w vX * w vY := by
    have h0 : 0 ≤ w vU * w vV * w vX * w vY := by
      have := hnn vU; have := hnn vV; have := hnn vX; have := hnn vY; positivity
    rcases h0.eq_or_lt with h | h
    · exfalso
      have e1 := P1f_le (wa w) (wb w) (w vC) (w vX) (w vY) ha
      have e2 := P2f_le T (wa w) (wb w) (w vC) (w vX) (w vY) hb
      have c1 := cubic_amgm (∑ i, wa w i) ((∑ i, wb w i) + w vC + w vX + w vY) hA0
        (by have := hnn vC; have := hnn vX; have := hnn vY; linarith)
      have c2 := cubic_amgm (∑ i, wb w i) ((∑ i, wa w i) + w vC + w vX + w vY) hB0
        (by have := hnn vC; have := hnn vX; have := hnn vY; linarith)
      obtain ⟨S, hS⟩ : ∃ S, S = 4 - w vU - w vV := ⟨_, rfl⟩
      have hS1 : (∑ i, wa w i) + ((∑ i, wb w i) + w vC + w vX + w vY) = S := by linarith
      have hS2 : (∑ i, wb w i) + ((∑ i, wa w i) + w vC + w vX + w vY) = S := by linarith
      rw [hS1] at c1; rw [hS2] at c2
      have hUP : w vU * P1f (wa w) (wb w) (w vC) (w vX) (w vY) ≤ w vU * (S^3/27) :=
        mul_le_mul_of_nonneg_left (by linarith) (hnn _)
      have hVP : w vV * P2f T (wa w) (wb w) (w vC) (w vX) (w vY) ≤ w vV * (S^3/27) :=
        mul_le_mul_of_nonneg_left (by linarith) (hnn _)
      have hAXY : 0 ≤ w vU * ((∑ i, wa w i) * w vX * w vY) := by
        have := hnn vU; have := hnn vX; have := hnn vY; positivity
      have hq := quartic_amgm (w vU + w vV) (by have := hnn vU; have := hnn vV; linarith)
        (by have := hnn vC; have := hnn vX; have := hnn vY; linarith)
      have : 4 - (w vU + w vV) = S := by linarith
      rw [this] at hq
      nlinarith
    · exact h
  have hU0 : 0 < w vU := lt_of_le_of_ne (hnn _) (fun h => by rw [← h] at hprod; simp at hprod)
  have hV0 : 0 < w vV := lt_of_le_of_ne (hnn _) (fun h => by rw [← h] at hprod; simp at hprod)
  have hX0 : 0 < w vX := lt_of_le_of_ne (hnn _) (fun h => by rw [← h] at hprod; simp at hprod)
  have hY0 : 0 < w vY := lt_of_le_of_ne (hnn _) (fun h => by rw [← h] at hprod; simp at hprod)
  have hVpos : 0 < V := by linarith
  have hPV : w vU * w vV * w vX * w vY ≤ V := by
    rw [hVeq]
    have := mul_nonneg (hnn vU) hP1
    have := mul_nonneg (hnn vV) hP2
    linarith
  -- the probability `z` of the distinguished edge
  obtain ⟨z, hz⟩ : ∃ z, z = w vU * w vV * w vX * w vY / V := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; positivity
  have hz1 : z ≤ 1 := by rw [hz, div_le_one hVpos]; exact hPV
  have hzV : z * V = w vU * w vV * w vX * w vY := by rw [hz]; field_simp
  have hq : w vU + w vV = 1 + z := by
    have : (w vU + w vV) * V = (1 + z) * V := by nlinarith
    exact mul_right_cancel₀ hVpos.ne' this
  have hxy : w vX + w vY ≤ 1 + z := by
    have h1 : (w vX + w vY) * V ≤ (1 + z) * V := by
      have := mul_nonneg (hnn vU) hG1
      have := mul_nonneg (hnn vV) hG2
      nlinarith
    exact le_of_mul_le_mul_right h1 hVpos
  have hzlt : z < ((1 + z)/2)^4 := by
    have h1 : z < w vU * w vV * w vX * w vY := by
      rw [hz]; exact div_lt_self hprod hV1
    have h2 : w vU * w vV ≤ ((1+z)/2)^2 := by rw [← hq]; nlinarith [sq_nonneg (w vU - w vV)]
    have h3 : w vX * w vY ≤ ((1+z)/2)^2 := by
      have : w vX * w vY ≤ ((w vX + w vY)/2)^2 := by nlinarith [sq_nonneg (w vX - w vY)]
      have h4 : ((w vX + w vY)/2)^2 ≤ ((1+z)/2)^2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
    have : w vU * w vV * w vX * w vY ≤ ((1+z)/2)^2 * ((1+z)/2)^2 := by
      rw [show w vU * w vV * w vX * w vY = (w vU * w vV) * (w vX * w vY) by ring]
      exact mul_le_mul h2 h3 (by positivity) (by positivity)
    nlinarith
  have hz9 := z_small z hz0 hz1 hzlt
  -- normalization
  obtain ⟨l, hl⟩ : ∃ l, l = 1 - z/3 := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; linarith
  have hl1 : l ≤ 1 := by rw [hl]; linarith
  have hqpos : 0 < w vU + w vV := by linarith
  have hql : w vU + w vV = 4 - 3*l := by rw [hl, hq]; ring
  apply core T ρ hρ (fun i => wa w i / l) (fun i => wb w i / l)
    (fun i => div_nonneg (ha i) hl0.le) (fun i => div_nonneg (hb i) hl0.le)
    (w vC / l) (w vX / l) (w vY / l) (w vU / (w vU + w vV)) ((w vU + w vV) / l)
    (div_nonneg (hnn _) hl0.le) (div_pos hX0 hl0) (div_pos hY0 hl0)
  · rw [← sum_div, ← sum_div]
    have : (∑ i, wa w i) + (∑ i, wb w i) + w vC + w vX + w vY = 3 * l := by linarith
    rw [show (∑ i, wa w i)/l + (∑ i, wb w i)/l + w vC/l + w vX/l + w vY/l
      = ((∑ i, wa w i) + (∑ i, wb w i) + w vC + w vX + w vY)/l by ring, this]
    field_simp
  · exact div_pos hU0 hqpos
  · rw [div_lt_one hqpos]; linarith
  · rw [le_div_iff₀ hl0]; linarith
  · rw [div_lt_iff₀ hl0]; rw [hl]; linarith
  · rw [← add_div]; exact div_le_div_of_nonneg_right (hxy.trans hq.symm.le) hl0.le
  · rw [P1f_div _ _ _ _ _ _ hl0.ne', P2f_div _ _ _ _ _ _ _ hl0.ne', ← sum_div]
    have key := norm_identity (w vU) (w vV) (P1f (wa w) (wb w) (w vC) (w vX) (w vY))
      (P2f T (wa w) (wb w) (w vC) (w vX) (w vY)) (∑ i, wa w i) (w vX) (w vY) l hl0 hql hqpos
    have hpos : 0 < (w vU * (P1f (wa w) (wb w) (w vC) (w vX) (w vY)
        - (∑ i, wa w i) * w vX * w vY) + w vV * P2f T (wa w) (wb w) (w vC) (w vX) (w vY)
        + w vU * w vV * w vX * w vY - 1) / ((w vU + w vV) * l^3) := by
      apply div_pos _ (by positivity)
      linarith
    linarith
  · -- the sharper upper bound on `t - 1`
    have hzq : z * ((w vU + w vV) * l) ≤ w vU * w vX * w vY * ((w vU + w vV)^2 * l) := by
      have h1 : z ≤ w vU * w vV * w vX * w vY := by
        rw [hz]; exact div_le_self hprod.le hV1.le
      have h2 : w vU * w vV * w vX * w vY ≤ w vU * w vX * w vY * (w vU + w vV) := by
        have : w vV ≤ w vU + w vV := by linarith
        have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ w vU * w vX * w vY)
        linarith
      have h3 : 0 ≤ (w vU + w vV) * l := by positivity
      calc z * ((w vU + w vV) * l) ≤ (w vU * w vX * w vY * (w vU + w vV)) * ((w vU + w vV) * l) :=
            mul_le_mul_of_nonneg_right (h1.trans h2) h3
        _ = w vU * w vX * w vY * ((w vU + w vV)^2 * l) := by ring
    have hq2 : (w vU + w vV)^2 * l ≤ 21/16 := by
      have : (w vU + w vV)^2 ≤ (109/100)^2 := pow_le_pow_left₀ hqpos.le (by linarith) 2
      have := mul_le_mul this hl1 hl0.le (by positivity)
      linarith
    have key : ((w vU + w vV) - l) * (w vU + w vV) * l ≤ 7/4 * (w vU * w vX * w vY) := by
      have e : (w vU + w vV) - l = 4/3 * z := by rw [hq, hl]; ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hq2 (by positivity : 0 ≤ w vU * w vX * w vY)
      nlinarith
    rw [div_sub_one hl0.ne', div_le_iff₀ hl0]
    rw [show 7/4 * (w vU / (w vU + w vV)) * (w vX / l * (w vY / l)) * l
      = 7/4 * (w vU * w vX * w vY) / ((w vU + w vV) * l) by field_simp]
    rw [le_div_iff₀ (by positivity)]
    nlinarith

/-- **Ordered case** (the main lemma of the written proof): for every ordered choice of the
successor sets, `P ≤ 1` on nonnegative weights of total four. -/
theorem ordered_le_one (T : Fin n → Finset (Fin n)) (ρ : Fin n → ℕ)
    (hρ : ∀ i, ∀ j ∈ T i, ρ i < ρ j) (w : Vtx n → ℝ) (hw : w ∈ Simplex n) : Pf T w ≤ 1 := by
  obtain ⟨w0, hw0, hmax⟩ := (simplex_compact n).exists_isMaxOn (simplex_nonempty n)
    (Pf_continuous T).continuousOn
  have := ordered_max_le_one T ρ hρ w0 hw0 (fun w' hw' => hmax hw')
  exact (hmax hw).trans this

/-- Homogeneous form of a bound on the simplex. -/
lemma bound_of_simplex (T : Fin n → Finset (Fin n)) (M : ℝ)
    (hM : ∀ w ∈ Simplex n, Pf T w ≤ M) (w : Vtx n → ℝ) (hw : ∀ z, 0 ≤ w z) :
    Pf T w ≤ M * ((∑ z, w z)/4)^4 := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ z, w z := ⟨_, rfl⟩
  rw [← hS]
  have hS0 : 0 ≤ S := by rw [hS]; exact sum_nonneg (fun z _ => hw z)
  rcases hS0.eq_or_lt with h0 | hpos
  · have hz : ∀ z, w z = 0 := by
      intro z
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hw z)).1 (by rw [← hS, ← h0])
        z (mem_univ z)
      exact this
    have : w = fun z => 0 * w z := by funext z; simp [hz z]
    rw [this, Pf_smul, ← h0]; simp
  · have hmem : (fun z => (4/S) * w z) ∈ Simplex n := by
      refine ⟨fun z => mul_nonneg (by positivity) (hw z), ?_⟩
      rw [← mul_sum, ← hS]; field_simp
    have h1 := hM _ hmem
    have : w = fun z => (S/4) * ((4/S) * w z) := by
      funext z; field_simp
    rw [this, Pf_smul]
    have h2 : 0 ≤ (S/4)^4 := by positivity
    have := mul_le_mul_of_nonneg_left h1 h2
    linarith

/-! ## Deleting vertices -/

lemma prod_le_exp {α : Type*} [Fintype α] [DecidableEq α] (w : α → ℝ) (hw : ∀ z, 0 ≤ w z) :
    ∑ t ∈ (univ : Finset α).powerset, ∏ z ∈ t, w z ≤ Real.exp (∑ z, w z) := by
  rw [← prod_one_add, Real.exp_sum]
  refine prod_le_prod₀ (fun z _ => by linarith [hw z]) (fun z _ => ?_)
  linarith [Real.add_one_le_exp (w z)]

/-- Deleting the vertices of `D` (setting their weights to zero) loses at most the deleted
weight times `exp (∑ w)`. -/
lemma Pg_delete {α : Type*} [Fintype α] [DecidableEq α] (E : Finset (Finset α)) (w : α → ℝ)
    (hw : ∀ z, 0 ≤ w z) (D : Finset α) :
    Pg E w ≤ Pg E (fun z => if z ∈ D then 0 else w z) + (∑ z ∈ D, w z) * Real.exp (∑ z, w z) := by
  unfold Pg
  beta_reduce
  have step : ∀ e ∈ E, ∏ z ∈ e, w z - ∏ z ∈ e, (if z ∈ D then 0 else w z)
      ≤ ∑ z ∈ D, (if z ∈ e then ∏ y ∈ e, w y else 0) := by
    intro e _
    by_cases h : ∃ z ∈ e, z ∈ D
    · obtain ⟨z0, hz0e, hz0D⟩ := h
      have h0 : ∏ z ∈ e, (if z ∈ D then 0 else w z) = 0 :=
        prod_eq_zero hz0e (by simp [hz0D])
      rw [h0, sub_zero]
      have := Finset.single_le_sum (f := fun z => if z ∈ e then ∏ y ∈ e, w y else 0)
        (fun z _ => ite_nonneg (prod_nonneg (fun y _ => hw y)) (le_refl 0)) hz0D
      simpa [hz0e] using this
    · push Not at h
      have : ∏ z ∈ e, (if z ∈ D then 0 else w z) = ∏ z ∈ e, w z :=
        prod_congr rfl (fun z hz => by simp [h z hz])
      rw [this, sub_self]
      exact sum_nonneg (fun z _ => ite_nonneg (prod_nonneg (fun y _ => hw y)) (le_refl 0))
  have h1 : ∑ e ∈ E, ∏ z ∈ e, w z - ∑ e ∈ E, ∏ z ∈ e, (if z ∈ D then 0 else w z)
      ≤ ∑ z ∈ D, ∑ e ∈ E, (if z ∈ e then ∏ y ∈ e, w y else 0) := by
    rw [← sum_sub_distrib, sum_comm]
    exact sum_le_sum step
  have h2 : ∀ z ∈ D, ∑ e ∈ E, (if z ∈ e then ∏ y ∈ e, w y else 0)
      ≤ w z * Real.exp (∑ z, w z) := by
    intro z _
    rw [← sum_filter]
    have e1 : ∑ e ∈ E.filter (fun e => z ∈ e), ∏ y ∈ e, w y
        = w z * ∑ e ∈ E.filter (fun e => z ∈ e), ∏ y ∈ e.erase z, w y := by
      rw [mul_sum]
      refine sum_congr rfl (fun e he => ?_)
      rw [mul_prod_erase e w (mem_filter.1 he).2]
    rw [e1]
    apply mul_le_mul_of_nonneg_left _ (hw z)
    calc ∑ e ∈ E.filter (fun e => z ∈ e), ∏ y ∈ e.erase z, w y
        = ∑ t ∈ (E.filter (fun e => z ∈ e)).image (fun e => e.erase z), ∏ y ∈ t, w y := by
          rw [sum_image]
          intro e he e' he' heq
          simp only at heq
          rw [← insert_erase (mem_filter.1 he).2, ← insert_erase (mem_filter.1 he').2, heq]
      _ ≤ ∑ t ∈ (univ : Finset α).powerset, ∏ y ∈ t, w y :=
          sum_le_sum_of_subset_of_nonneg (fun t _ => mem_powerset.2 (subset_univ t))
            (fun t _ _ => prod_nonneg (fun y _ => hw y))
      _ ≤ Real.exp (∑ z, w z) := prod_le_exp w hw
  have h3 := sum_le_sum h2
  rw [← sum_mul] at h3
  linarith

/-! ## The cycle -/

variable {n : ℕ}

/-- The cyclic successor sets `T_i = {i+1, i+2}` on `n + 2` indices. -/
def cycT (n : ℕ) : Fin (n+2) → Finset (Fin (n+2)) := fun i => {i + 1, i + 2}

lemma P2f_congr (T T' : Fin n → Finset (Fin n)) (a b : Fin n → ℝ) (c x y : ℝ)
    (h : ∀ j, b j = 0 ∨ tT T a j = tT T' a j) : P2f T a b c x y = P2f T' a b c x y := by
  unfold P2f
  refine sum_congr rfl (fun j _ => ?_)
  rcases h j with h | h
  · rw [h]; ring
  · rw [h]

lemma Pf_congr (T T' : Fin n → Finset (Fin n)) (w : Vtx n → ℝ)
    (h : ∀ j, wb w j = 0 ∨ tT T (wa w) j = tT T' (wa w) j) : Pf T w = Pf T' w := by
  rw [Pf_eq, Pf_eq, P2f_congr T T' _ _ _ _ _ h]

lemma fin_last_eq (n : ℕ) : Fin.last (n+1) = (-1 : Fin (n+2)) :=
  eq_neg_of_add_eq_zero_left (Fin.last_add_one (n+1))

lemma val_add_one_of_ne (δ : Fin (n+2)) (h : δ ≠ -1) : (δ + 1).val = δ.val + 1 := by
  apply Fin.val_add_one_of_lt
  rw [Fin.lt_last_iff_ne_last, fin_last_eq]; exact h

/-- After deleting the indices `i, i+1`, the cyclic successor sets become ordered when the
indices are read from `i+2`. -/
lemma cyc_ordered (i j k : Fin (n+2)) (hj : j ≠ i ∧ j ≠ i + 1)
    (hk : k ∈ cycT n j) :
    (j - (i + 2)).val < (k - (i + 2)).val := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = j - (i + 2) := ⟨_, rfl⟩
  have hj' : j = δ + (i + 2) := by rw [hδ]; abel
  have h1 : δ ≠ -1 := by
    intro h; apply hj.2; rw [hj', h]
    rw [show (2 : Fin (n+2)) = 1 + 1 from rfl]; abel
  have h2 : δ + 1 ≠ -1 := by
    intro h; apply hj.1; rw [hj']
    have : δ = -1 - 1 := eq_sub_of_add_eq h
    rw [this, show (2 : Fin (n+2)) = 1 + 1 from rfl]; abel
  rw [← hδ]
  simp only [cycT, mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl
  · have : j + 1 - (i + 2) = δ + 1 := by rw [hδ]; abel
    rw [this, val_add_one_of_ne δ h1]; omega
  · have : j + 2 - (i + 2) = (δ + 1) + 1 := by
      rw [hδ, show (2 : Fin (n+2)) = 1 + 1 from rfl]; abel
    rw [this, val_add_one_of_ne _ h2, val_add_one_of_ne δ h1]; omega

lemma one_ne_zero_fin (n : ℕ) : (1 : Fin (n+2)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp at this

lemma add_one_ne_self (i : Fin (n+2)) : i + 1 ≠ i := by
  intro h
  apply one_ne_zero_fin n
  have : i + 1 = i + 0 := by rw [h, add_zero]
  exact add_left_cancel this

lemma add_one_ne_add_two (i : Fin (n+2)) : i + 1 ≠ i + 2 := by
  intro h
  rw [show (2 : Fin (n+2)) = 1 + 1 from rfl, ← add_assoc] at h
  exact add_one_ne_self (i + 1) h.symm

/-- **The cycle.** On nonnegative weights of total four, `P(G_n) ≤ 1 + 8 e⁴/(n+2)`. -/
theorem cycle_bound (w : Vtx (n+2) → ℝ) (hw : w ∈ Simplex (n+2)) :
    Pf (cycT n) w ≤ 1 + 8 * Real.exp 4 / (n+2) := by
  have hnn := hw.1
  have hsum : w vU + w vV + w vC + w vX + w vY + (∑ i, wa w i) + (∑ i, wb w i) = 4 := by
    rw [← hw.2, sum_Vtx]; rfl
  have hAB : (∑ i, wa w i) + (∑ i, wb w i) ≤ 4 := by
    have := hnn vU; have := hnn vV; have := hnn vC; have := hnn vX; have := hnn vY; linarith
  have hN : (0:ℝ) < n + 2 := by positivity
  -- a light pair of consecutive indices
  obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Finset (Fin (n+2))),
      wa w i + wb w i + wa w (i+1) + wb w (i+1) ≤ 8/(n+2) := by
    apply exists_le_of_sum_le univ_nonempty
    have e1 : ∑ i : Fin (n+2), wa w (i+1) = ∑ i, wa w i :=
      Equiv.sum_comp (Equiv.addRight 1) (wa w)
    have e2 : ∑ i : Fin (n+2), wb w (i+1) = ∑ i, wb w i :=
      Equiv.sum_comp (Equiv.addRight 1) (wb w)
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, e1, e2, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have : ((n+2 : ℕ) : ℝ) * (8 / (n+2)) = 8 := by push_cast; field_simp
    rw [this]; linarith
  -- delete the pair
  set D : Finset (Vtx (n+2)) := {va i, vb i, va (i+1), vb (i+1)} with hD
  set w0 : Vtx (n+2) → ℝ := fun z => if z ∈ D then 0 else w z with hw0
  have hdel := Pg_delete (edges (cycT n)) w hnn D
  rw [hw.2] at hdel
  have hDsum : ∑ z ∈ D, w z = wa w i + wb w i + wa w (i+1) + wb w (i+1) := by
    have h1 : i + 1 ≠ i := add_one_ne_self i
    rw [hD, sum_insert (by simp [h1.symm]), sum_insert (by simp [h1.symm]),
      sum_pair (by simp)]
    simp only [wa, wb]; ring
  -- the remaining graph is ordered
  let T' : Fin (n+2) → Finset (Fin (n+2)) := fun j =>
    if j = i ∨ j = i + 1 then ∅ else (cycT n j).filter (fun k => k ≠ i ∧ k ≠ i + 1)
  have hρ : ∀ j, ∀ k ∈ T' j, (j - (i+2)).val < (k - (i+2)).val := by
    intro j k hk
    by_cases hj : j = i ∨ j = i + 1
    · simp [T', hj] at hk
    · simp only [T', hj, ite_false, mem_filter] at hk
      push Not at hj
      exact cyc_ordered i j k hj hk.1
  have hw0nn : ∀ z, 0 ≤ w0 z := by
    intro z; simp only [hw0]; split_ifs
    · exact le_refl 0
    · exact hnn z
  have hcongr : Pf (cycT n) w0 = Pf T' w0 := by
    apply Pf_congr
    intro j
    by_cases hj : j = i ∨ j = i + 1
    · left
      simp only [wb, hw0, hD]
      rcases hj with rfl | rfl <;> simp
    · right
      simp only [tT, T', hj, ite_false]
      rw [sum_filter_of_ne]
      intro k _ hk
      simp only [wa, hw0, hD] at hk
      constructor
      · rintro rfl; simp at hk
      · rintro rfl; simp at hk
  have hord := bound_of_simplex T' 1 (ordered_le_one T' _ hρ) w0 hw0nn
  have hs0 : ∑ z, w0 z ≤ 4 := by
    rw [← hw.2]
    refine sum_le_sum (fun z _ => ?_)
    simp only [hw0]; split_ifs
    · exact hnn z
    · exact le_refl _
  have hs1 : 0 ≤ ∑ z, w0 z := sum_nonneg (fun z _ => hw0nn z)
  have hpow : ((∑ z, w0 z)/4)^4 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  have h1 : Pg (edges (cycT n)) w0 ≤ 1 := by
    rw [Pg_edges, hcongr]; linarith
  rw [← Pg_edges]
  have hexp : 0 ≤ Real.exp 4 := (Real.exp_pos 4).le
  have : (∑ z ∈ D, w z) * Real.exp 4 ≤ 8/(n+2) * Real.exp 4 :=
    mul_le_mul_of_nonneg_right (hDsum ▸ hi) hexp
  have e : 8 / ((n:ℝ)+2) * Real.exp 4 = 8 * Real.exp 4 / (n+2) := by ring
  linarith

/-! ## The strict gain on the cycle -/

/-- Integer weights (the weights of the written proof times `8 (n+2)³`). -/
def kap (n : ℕ) : Vtx (n+2) → ℕ
  | Sum.inl j => ![n + 2, 8*n^3 + 48*n^2 + 95*n + 62, 8*n^3 + 32*n^2 + 32*n + 8,
      8*n^2 + 34*n + 28, 8*n^2 + 34*n + 36] j
  | Sum.inr (Sum.inl _) => 8*n^2 + 32*n + 28
  | Sum.inr (Sum.inr _) => 8*n^2 + 32*n + 32

lemma kap_sum (n : ℕ) : ∑ z, (kap n z : ℝ) = 32 * ((n:ℝ)+2)^3 := by
  rw [sum_Vtx]
  simp only [kap, vU, vV, vC, vX, vY, va, vb, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  simp
  ring

theorem kap_gain (n : ℕ) :
    (8*((n:ℝ)+2)^3)^4 + 64*((n:ℝ)+2)^6 ≤ Pf (cycT n) (fun z => (kap n z : ℝ)) := by
  have ht : ∀ i, tT (cycT n) (wa (fun z => (kap n z : ℝ))) i = 2*(8*(n:ℝ)^2 + 32*n + 28) := by
    intro i
    simp only [tT, cycT, wa, kap, va]
    rw [sum_pair (add_one_ne_add_two i)]
    push_cast; ring
  rw [Pf_eq]
  simp only [P1f, P2f, ht]
  simp only [wa, wb, kap, vU, vV, vC, vX, vY, va, vb, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  simp
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [pow_nonneg hn 2, pow_nonneg hn 3, pow_nonneg hn 4, pow_nonneg hn 5, pow_nonneg hn 6]

/-- **Strict gain on the cycle**: an explicit weighting of total four with
`P(G_n) ≥ 1 + 1/(64 (n+2)⁶)`. -/
theorem cycle_gain (n : ℕ) :
    ∃ w ∈ Simplex (n+2), 1 + 1/(64*((n:ℝ)+2)^6) ≤ Pf (cycT n) w := by
  have hN : (0:ℝ) < (n:ℝ) + 2 := by positivity
  have hD : (0:ℝ) < 32*((n:ℝ)+2)^3 := by positivity
  refine ⟨fun z => (4/(32*((n:ℝ)+2)^3)) * (kap n z : ℝ), ⟨fun z => by positivity, ?_⟩, ?_⟩
  · rw [← mul_sum, kap_sum]; field_simp
  · rw [Pf_smul]
    have h := kap_gain n
    have h2 : (4/(32*((n:ℝ)+2)^3))^4 * ((8*((n:ℝ)+2)^3)^4 + 64*((n:ℝ)+2)^6)
        = 1 + 1/(64*((n:ℝ)+2)^6) := by
      field_simp; ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_left h (by positivity)

/-! ## Blow-ups -/

section blowup
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The blow-up of a hypergraph `E` on `α` with vertex classes `F v ⊆ β`: one edge for each edge
`e` of `E` and each choice of one vertex in every class `F v`, `v ∈ e`. -/
def blowup (E : Finset (Finset α)) (F : α → Finset β) : Finset (Finset β) :=
  E.biUnion (fun e => (e.pi F).image (fun g => e.attach.image (fun v => g v.1 v.2)))

variable (E : Finset (Finset α)) (F : α → Finset β)
  (hF : ∀ v v', v ≠ v' → Disjoint (F v) (F v'))
include hF

omit [DecidableEq β] in
lemma blowup_inj {e : Finset α} {g : (a : α) → a ∈ e → β} (hg : g ∈ e.pi F) :
    Function.Injective (fun v : e => g v.1 v.2) := by
  intro v v' h
  simp only at h
  by_contra hne
  have hne' : v.1 ≠ v'.1 := fun h' => hne (Subtype.ext h')
  have h1 := mem_pi.1 hg v.1 v.2
  have h2 := mem_pi.1 hg v'.1 v'.2
  rw [h] at h1
  exact Finset.disjoint_left.1 (hF _ _ hne') h1 h2

lemma blowup_card_edge (hE : ∀ e ∈ E, e.card = 4) : ∀ T ∈ blowup E F, T.card = 4 := by
  intro T hT
  obtain ⟨e, he, hT⟩ := mem_biUnion.1 hT
  obtain ⟨g, hg, rfl⟩ := mem_image.1 hT
  rw [card_image_of_injective _ (blowup_inj F hF hg), card_attach, hE e he]

lemma blowup_mem_image {e : Finset α} {g : (a : α) → a ∈ e → β} (hg : g ∈ e.pi F) {v : α}
    {x : β} (hx : x ∈ F v) (hxT : x ∈ e.attach.image (fun v => g v.1 v.2)) :
    ∃ hv : v ∈ e, g v hv = x := by
  obtain ⟨v', -, hv'⟩ := mem_image.1 hxT
  have h1 := mem_pi.1 hg v'.1 v'.2
  rw [hv'] at h1
  by_cases hvv : v'.1 = v
  · subst hvv; exact ⟨v'.2, hv'⟩
  · exact absurd hx (Finset.disjoint_left.1 (hF _ _ hvv) h1)

lemma blowup_card : (blowup E F).card = ∑ e ∈ E, ∏ v ∈ e, (F v).card := by
  unfold blowup
  rw [card_biUnion]
  · refine sum_congr rfl (fun e _ => ?_)
    rw [card_image_of_injOn, card_pi]
    intro g hg g' hg' heq
    simp only at heq
    funext v hv
    have hx : g v hv ∈ e.attach.image (fun v => g' v.1 v.2) := by
      rw [← heq]; exact mem_image.2 ⟨⟨v, hv⟩, mem_attach _ _, rfl⟩
    obtain ⟨hv', h⟩ := blowup_mem_image F hF hg' (mem_pi.1 hg v hv) hx
    exact h.symm
  · intro e _ e' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T hT hT'
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hT
    obtain ⟨g', hg', heq⟩ := mem_image.1 hT'
    apply hne
    have sub : ∀ (e e' : Finset α) (g : (a : α) → a ∈ e → β) (g' : (a : α) → a ∈ e' → β),
        g ∈ e.pi F → g' ∈ e'.pi F →
        e'.attach.image (fun v => g' v.1 v.2) = e.attach.image (fun v => g v.1 v.2) →
        e ⊆ e' := by
      intro e e' g g' hg hg' heq v hv
      have hx : g v hv ∈ e'.attach.image (fun v => g' v.1 v.2) := by
        rw [heq]; exact mem_image.2 ⟨⟨v, hv⟩, mem_attach _ _, rfl⟩
      exact (blowup_mem_image F hF hg' (mem_pi.1 hg v hv) hx).1
    exact Subset.antisymm (sub e e' g g' hg hg' heq) (sub e' e g' g hg' hg heq.symm)

omit hF in
lemma blowup_sub (S : Finset β) :
    ((blowup E F).filter (fun T => T ⊆ S)).card ≤ ∑ e ∈ E, ∏ v ∈ e, (F v ∩ S).card := by
  have hsub : (blowup E F).filter (fun T => T ⊆ S) ⊆ blowup E (fun v => F v ∩ S) := by
    intro T hT
    obtain ⟨hT, hTS⟩ := mem_filter.1 hT
    obtain ⟨e, he, hT⟩ := mem_biUnion.1 hT
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hT
    refine mem_biUnion.2 ⟨e, he, mem_image.2 ⟨g, ?_, rfl⟩⟩
    rw [mem_pi]
    intro v hv
    exact mem_inter.2 ⟨mem_pi.1 hg v hv, hTS (mem_image.2 ⟨⟨v, hv⟩, mem_attach _ _, rfl⟩)⟩
  refine (card_le_card hsub).trans ?_
  unfold blowup
  refine card_biUnion_le.trans (sum_le_sum (fun e _ => ?_))
  exact card_image_le.trans (card_pi _ _).le

end blowup

/-- Classes of prescribed sizes inside `Fin N`. -/
lemma exists_classes {α : Type*} [Fintype α] [DecidableEq α] (N : ℕ) (k : α → ℕ)
    (hk : ∑ v, k v ≤ N) :
    ∃ F : α → Finset (Fin N), (∀ v, (F v).card = k v) ∧
      ∀ v v', v ≠ v' → Disjoint (F v) (F v') := by
  have hcard : Fintype.card (Σ v, Fin (k v)) ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simpa using hk
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun v => (univ : Finset (Fin (k v))).map
    ⟨fun j => emb ⟨v, j⟩, fun j j' h => by simpa using emb.injective h⟩, ?_, ?_⟩
  · intro v; simp
  · intro v v' hvv
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [mem_map, mem_univ, true_and] at hx hx'
    obtain ⟨j, rfl⟩ := hx
    obtain ⟨j', hj'⟩ := hx'
    have := emb.injective hj'
    exact hvv (congrArg Sigma.fst this).symm

/-! ## The main theorem -/

/-- The upper bound for the cycle, for all nonnegative weights. -/
lemma cycle_upper (n : ℕ) (c : Vtx (n+2) → ℝ) (hc : ∀ z, 0 ≤ c z) :
    Pf (cycT n) c ≤ (1 + 8 * Real.exp 4 / (n+2)) * ((∑ z, c z)/4)^4 :=
  bound_of_simplex (cycT n) _ (fun w hw => cycle_bound w hw) c hc

/-- **Main theorem** (four-uniform case of Erdős's jump question, `Erdős 1075`): for every
`γ > 4⁻⁴` there is `ε > 0` such that for all sufficiently large `N` some simple 4-graph on
`Fin N` has at least `(1 + ε) (N/4)⁴` edges while every nonempty vertex set `S` spans fewer than
`γ |S|⁴` edges. -/
theorem main_theorem (γ : ℝ) (hγ : 1 / 4^4 < γ) :
    ∃ ε > (0:ℝ), ∃ N0 : ℕ, ∀ N ≥ N0, ∃ H : Finset (Finset (Fin N)),
      (∀ e ∈ H, e.card = 4) ∧ (1 + ε) * ((N:ℝ)/4)^4 ≤ H.card ∧
      ∀ S : Finset (Fin N), S.Nonempty → ((H.filter (fun e => e ⊆ S)).card : ℝ) < γ * (S.card:ℝ)^4 := by
  -- choose the cycle length
  have hδγ : 0 < 256*γ - 1 := by norm_num at hγ; linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 8 * Real.exp 4 / (256*γ - 1) < n + 2 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (8 * Real.exp 4 / (256*γ - 1))
    exact ⟨n, by linarith⟩
  have hN2 : (0:ℝ) < n + 2 := by positivity
  have hΛ : 1 + 8 * Real.exp 4 / (n+2) < 256*γ := by
    rw [div_lt_iff₀ hδγ] at hn
    have : 8 * Real.exp 4 / (n+2) < 256*γ - 1 := by
      rw [div_lt_iff₀ hN2]; linarith
    linarith
  -- the gain
  set Nr : ℝ := (n:ℝ) + 2 with hNr
  set δ : ℝ := 1/(64*Nr^6) with hδ
  have hδ0 : 0 < δ := by positivity
  set D : ℕ := 32*(n+2)^3 with hD
  have hDr : (D:ℝ) = 32*Nr^3 := by rw [hD, hNr]; push_cast; ring
  have hD0 : (0:ℝ) < D := by rw [hDr]; positivity
  have hgain : (D/4 : ℝ)^4 * (1 + δ) ≤ Pf (cycT n) (fun z => (kap n z : ℝ)) := by
    have := kap_gain n
    rw [← hNr] at this
    have e : (D/4 : ℝ)^4 * (1 + δ) = (8*Nr^3)^4 + 64*Nr^6 := by
      rw [hDr, hδ]; field_simp; ring
    linarith
  refine ⟨δ/2, by positivity, ⌈8*(D:ℝ)*(1+δ)/δ⌉₊ + 1, ?_⟩
  intro N hN
  have hNpos : (0:ℝ) < N := by
    have : (1:ℕ) ≤ N := by omega
    exact_mod_cast this
  have hNbig : 8*(D:ℝ)*(1+δ)/δ < N := by
    have h1 := Nat.le_ceil (8*(D:ℝ)*(1+δ)/δ)
    have h2 : ((⌈8*(D:ℝ)*(1+δ)/δ⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at h2
    linarith
  -- class sizes
  set k : ℕ := N / D with hk
  have hkD : k * D ≤ N := Nat.div_mul_le_self N D
  have hkD' : (N:ℝ) - D ≤ k * D := by
    have h1 : N < (N / D + 1) * D := by
      have := Nat.lt_div_mul_add (a := N) (b := D) (by positivity)
      linarith
    have h2 : (N:ℝ) < ((N/D : ℕ) + 1 : ℝ) * D := by exact_mod_cast h1
    rw [hk]; nlinarith
  have hsumk : ∑ z, k * kap n z ≤ N := by
    rw [← mul_sum]
    have : ∑ z, kap n z = D := by
      have := kap_sum n
      rw [← hNr, ← hDr] at this
      exact_mod_cast this
    rw [this]; exact hkD
  obtain ⟨F, hFcard, hFdisj⟩ := exists_classes N (fun z => k * kap n z) hsumk
  set E := edges (cycT n) with hE
  refine ⟨blowup E F, blowup_card_edge E F hFdisj (edges_card _), ?_, ?_⟩
  · -- many edges
    rw [blowup_card E F hFdisj]
    simp only [hFcard]
    push_cast
    have e1 : ∑ e ∈ E, ∏ v ∈ e, ((k:ℝ) * (kap n v : ℝ)) = Pg E (fun z => (k:ℝ) * (kap n z : ℝ)) :=
      rfl
    rw [e1, Pg_smul E (edges_card _), hE, Pg_edges]
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : (k:ℝ)^4 * ((D/4 : ℝ)^4 * (1 + δ)) ≤ (k:ℝ)^4 * Pf (cycT n) (fun z => (kap n z : ℝ)) :=
      mul_le_mul_of_nonneg_left hgain (by positivity)
    -- (k D / 4)^4 ≥ ((N - D)/4)^4 ≥ (1 - 4 D/N) (N/4)^4
    set r : ℝ := D / N with hr
    have hr0 : 0 ≤ r := by positivity
    have hr1 : 4*r*(1+δ) ≤ δ/2 := by
      rw [hr]
      rw [div_lt_iff₀ hδ0] at hNbig
      have e : 4*((D:ℝ)/N)*(1+δ) = 4*D*(1+δ)/N := by ring
      rw [e, div_le_iff₀ hNpos]
      nlinarith
    have hr2 : r ≤ 1 := by nlinarith
    have hND : (0:ℝ) ≤ N - D := by
      have : (D:ℝ) ≤ N := by
        have := hr2; rw [hr, div_le_one hNpos] at this; exact this
      linarith
    have hpow : ((N:ℝ) - D)^4 ≤ ((k:ℝ) * D)^4 := pow_le_pow_left₀ hND hkD' 4
    have hbern : 1 - 4*r ≤ (1 - r)^4 := by
      have := one_add_mul_le_pow (a := -r) (by linarith) 4
      push_cast at this; linarith
    have hNr' : (N:ℝ) - D = N * (1 - r) := by rw [hr]; field_simp
    have key : (1 + δ/2) * ((N:ℝ)/4)^4 ≤ (k:ℝ)^4 * ((D/4 : ℝ)^4 * (1 + δ)) := by
      have e2 : (k:ℝ)^4 * ((D/4 : ℝ)^4 * (1 + δ)) = ((k:ℝ)*D)^4 / 256 * (1 + δ) := by ring
      rw [e2]
      have h3 : ((N:ℝ) - D)^4 / 256 * (1 + δ) ≤ ((k:ℝ)*D)^4 / 256 * (1 + δ) := by
        have := hpow; gcongr
      refine le_trans ?_ h3
      rw [hNr', mul_pow]
      have h4 : (1 + δ/2) ≤ (1 - 4*r) * (1 + δ) := by nlinarith
      have h5 : (1 - 4*r) * (1 + δ) ≤ (1 - r)^4 * (1 + δ) :=
        mul_le_mul_of_nonneg_right hbern (by positivity)
      have h6 : 0 ≤ (N:ℝ)^4 / 256 := by positivity
      have := mul_le_mul_of_nonneg_left (h4.trans h5) h6
      calc (1 + δ/2) * ((N:ℝ)/4)^4 = (N:ℝ)^4/256 * (1 + δ/2) := by ring
        _ ≤ (N:ℝ)^4/256 * ((1 - r)^4 * (1 + δ)) := this
        _ = (N:ℝ)^4 * (1 - r)^4 / 256 * (1 + δ) := by ring
    linarith
  · -- every vertex set is sparse
    intro S hS
    have h1 := blowup_sub E F S
    have hc : ∀ z, (0:ℝ) ≤ ((F z ∩ S).card : ℝ) := fun z => Nat.cast_nonneg _
    have h2' : (((blowup E F).filter (fun T => T ⊆ S)).card : ℝ)
        ≤ ∑ e ∈ E, ∏ v ∈ e, ((F v ∩ S).card : ℝ) := by exact_mod_cast h1
    have h2 : (((blowup E F).filter (fun T => T ⊆ S)).card : ℝ)
        ≤ Pg E (fun z => ((F z ∩ S).card : ℝ)) := h2'
    rw [hE, Pg_edges] at h2
    have h3 := cycle_upper n _ hc
    have hsum : ∑ z, ((F z ∩ S).card : ℝ) ≤ S.card := by
      have : ∑ z, (F z ∩ S).card = (univ.biUnion (fun z => F z ∩ S)).card := by
        rw [card_biUnion]
        intro z _ z' _ hzz
        exact Finset.disjoint_of_subset_left inter_subset_left
          (Finset.disjoint_of_subset_right inter_subset_left (hFdisj z z' hzz))
      have h' : (univ.biUnion (fun z => F z ∩ S)).card ≤ S.card :=
        card_le_card (biUnion_subset.2 (fun z _ => inter_subset_right))
      have h'' : ∑ z, (F z ∩ S).card ≤ S.card := by rw [this]; exact h'
      exact_mod_cast h''
    have hS0 : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
    have h4 : ((∑ z, ((F z ∩ S).card : ℝ))/4)^4 ≤ ((S.card:ℝ)/4)^4 :=
      pow_le_pow_left₀ (div_nonneg (sum_nonneg (fun z _ => hc z)) (by norm_num))
        (div_le_div_of_nonneg_right hsum (by norm_num)) 4
    have hΛ0 : 0 ≤ 1 + 8 * Real.exp 4 / (n+2) := by positivity
    have h5 := mul_le_mul_of_nonneg_left h4 hΛ0
    have h6 : (1 + 8 * Real.exp 4 / (n+2)) * ((S.card:ℝ)/4)^4 < γ * (S.card:ℝ)^4 := by
      have e : (1 + 8 * Real.exp 4 / (n+2)) * ((S.card:ℝ)/4)^4
          = (1 + 8 * Real.exp 4 / (n+2)) / 256 * (S.card:ℝ)^4 := by ring
      rw [e]
      exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
    linarith

/-! ## The non-jump consequence -/

/-- Erdős's notion of a jump (as in Erdős 1974 and Frankl–Rödl): `α` is a jump for `r` if there
is `c > 0` such that for every `ε > 0` and every `t ≥ r`, every sufficiently large `r`-graph with
at least `(α + ε) binom(n, r)` edges has `t` vertices spanning at least `(α + c) binom(t, r)`
edges. -/
def IsJump (r : ℕ) (α : ℝ) : Prop :=
  ∃ c > (0:ℝ), ∀ ε > (0:ℝ), ∀ t ≥ r, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ H : Finset (Finset (Fin n)),
    (∀ e ∈ H, e.card = r) → (α + ε) * (n.choose r : ℝ) ≤ H.card →
    ∃ S : Finset (Fin n), S.card = t ∧ (α + c) * (t.choose r : ℝ) ≤ (H.filter (fun e => e ⊆ S)).card

lemma choose_four_mul (m : ℕ) : ((m+4).choose 4 : ℝ) * 24 = (m+4)*(m+3)*(m+2)*(m+1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (m+4) 4
  have h2 : (m+4).descFactorial 4 = (m+4)*(m+3)*(m+2)*(m+1) := by
    simp [Nat.descFactorial_succ]; ring
  rw [h2] at h
  have h3 : ((m+4)*(m+3)*(m+2)*(m+1) : ℕ) = 24 * (m+4).choose 4 := by
    rw [h]; rfl
  have : (((m+4)*(m+3)*(m+2)*(m+1) : ℕ) : ℝ) = ((24 * (m+4).choose 4 : ℕ) : ℝ) := by rw [h3]
  push_cast at this
  linarith

/-- **Non-jump.** `3/32 = 4!/4⁴` is not a jump for 4-graphs. -/
theorem not_isJump_three_thirtyseconds : ¬ IsJump 4 (3/32) := by
  rintro ⟨c, hc, hjump⟩
  obtain ⟨ε, hε, N0, hmain⟩ := main_theorem (1/256 + c/48) (by norm_num; linarith)
  -- the size of the witness set
  obtain ⟨m, hm⟩ := exists_nat_gt (12*(3/32 + c)/c)
  obtain ⟨n0, hn0⟩ := hjump (3*ε/32) (by positivity) (m+4) (by omega)
  obtain ⟨n, hnn0, hnN0⟩ : ∃ n, n0 ≤ n ∧ N0 ≤ n := ⟨max n0 N0, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨H, hH4, hHcard, hHsparse⟩ := hmain n hnN0
  have hdense : (3/32 + 3*ε/32) * (n.choose 4 : ℝ) ≤ H.card := by
    have h1 : (n.choose 4 : ℝ) ≤ (n:ℝ)^4/24 := by
      have := Nat.choose_le_pow_div (α := ℝ) 4 n
      simpa [Nat.factorial] using this
    have h2 : (3/32 + 3*ε/32) * (n.choose 4 : ℝ) ≤ (3/32 + 3*ε/32) * ((n:ℝ)^4/24) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (3/32 + 3*ε/32) * ((n:ℝ)^4/24) = (1 + ε) * ((n:ℝ)/4)^4 := by ring
    linarith
  obtain ⟨S, hS, hSdense⟩ := hn0 n hnn0 H hH4 hdense
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos, hS]; omega
  have hsp := hHsparse S hSne
  rw [hS] at hsp
  -- `γ t⁴ ≤ (3/32 + c) binom(t, 4)` for `t = m + 4`
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have ht : 12*(3/32 + c)/c < (m:ℝ) + 4 := by linarith
  rw [div_lt_iff₀ hc] at ht
  have key : (1/256 + c/48) * (((m+4 : ℕ) : ℝ))^4 ≤ (3/32 + c) * ((m+4).choose 4 : ℝ) := by
    have hc4 := choose_four_mul m
    push_cast
    have hprod : ((m:ℝ)+4)^4 - 6*((m:ℝ)+4)^3 ≤ ((m:ℝ)+4)*(m+3)*(m+2)*(m+1) := by
      nlinarith [pow_nonneg hm0 2, pow_nonneg hm0 3]
    have hT : 0 ≤ ((m:ℝ)+4)^3 := by positivity
    have : (c/2) * ((m:ℝ)+4)^4 ≥ 6*(3/32 + c)*((m:ℝ)+4)^3 := by
      have := mul_le_mul_of_nonneg_right ht.le hT
      nlinarith
    nlinarith
  linarith

end Erdos1075UniformityFour

#print axioms Erdos1075UniformityFour.ordered_le_one
#print axioms Erdos1075UniformityFour.cycle_bound
#print axioms Erdos1075UniformityFour.cycle_gain
#print axioms Erdos1075UniformityFour.main_theorem
#print axioms Erdos1075UniformityFour.not_isJump_three_thirtyseconds
