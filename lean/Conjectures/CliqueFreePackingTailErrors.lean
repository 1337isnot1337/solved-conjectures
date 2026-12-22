import Conjectures.CliqueFreePackingSmallErrors

/-!
# Exponential estimates for every test

Bound each exponential by exp(-X^5000). The exponents keep the
probability-weighted cost in the deviation estimates and the
normalization by board order in the row count.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {X a b : ℝ} {i j : ℤ}

structure Tiny (X : ℝ) (i : ℤ) (a : ℝ) : Prop where
  base : 1000 ≤ X
  le : a ≤ X^i*exp (-(X^(5000:ℤ)))

private theorem square_pow (X : ℝ) (n : ℤ) : X^(n*(2:ℕ) : ℤ) ≤ (X^n)^2 := by
  rw [zpow_mul,zpow_natCast]

namespace Tiny

theorem add (p : Tiny X i a) (q : Tiny X j b) : Tiny X (max i j + 1) (a+b) := by
  refine ⟨p.base,(add_le_add p.le q.le).trans ?_⟩
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right
    ((PowerBound.exact_pow p.base i).add (PowerBound.exact_pow p.base j)).le (exp_pos _).le

theorem mul (p : PowerBound X i a) (q : Tiny X j b) : Tiny X (i+j) (a*b) := by
  refine ⟨p.base,(mul_le_mul_of_nonneg_left q.le p.nonneg).trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (p.mul (PowerBound.exact_pow p.base j)).le (exp_pos _).le

theorem raise (p : Tiny X i a) (e : i ≤ j) : Tiny X j a :=
  ⟨p.base,p.le.trans (mul_le_mul_of_nonneg_right
    (zpow_le_zpow_right₀ (by linarith only [p.base]) e) (exp_pos _).le)⟩

theorem of_le (hx : 1000 ≤ X) (h : X^(5000:ℤ) ≤ a) : Tiny X 0 (exp (-a)) :=
  ⟨hx,by rw [zpow_zero,one_mul]; exact exp_le_exp.mpr (neg_le_neg h)⟩

theorem ratio (p : PowerBound X i b) (hb : 0 < b) (q : X^j ≤ a)
    (e : 5000 ≤ j-i) : Tiny X 0 (exp (-(a/b))) :=
  of_le p.base ((zpow_le_zpow_right₀ (by linarith only [p.base]) e).trans
    (lower_div p.base q p hb))

private theorem gap (hx : 1000 ≤ X) : X^(-1:ℤ) ≤ 3-exp 1 := by
  have he : exp (1/8) ≤ 1 / (1 - 1/8) :=
    exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  have up : exp 1 ≤ 3-1/1000 := by
    calc
      exp 1 = exp (1/8) ^ 8 := by rw [← exp_nat_mul]; norm_num
      _ ≤ (1 / (1 - 1/8)) ^ 8 := pow_le_pow_left₀ (exp_pos _).le he _
      _ ≤ _ := by norm_num
  linarith only [up,(PowerBound.exact_pow hx (-1)).fraction (by decide)]

theorem rejected (hx : 1000 ≤ X) (p : X^i ≤ a) (q : X^j ≤ b) (e : 5003 ≤ i+j) :
    Tiny X 2 (7*(exp (-(3-exp 1)*(a/4)*b/4) + exp (-(3-exp 1)*(a/8)*b/4))) := by
  have single (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1000) :
      Tiny X 0 (exp (-(3-exp 1)*(a/c)*b/4)) := by
    have low := lower_mul hx
      (lower_mul hx (gap hx) (lower_div hx p (PowerBound.constant hx hc.le hc') hc)) q
    rw [neg_mul,neg_mul,neg_div]
    exact ratio (PowerBound.constant hx (by norm_num : (0:ℝ) ≤ 4) (by norm_num))
      (by norm_num) low (by omega)
  exact mul (PowerBound.constant hx (by norm_num : (0:ℝ) ≤ 7) (by norm_num))
    ((single 4 (by norm_num) (by norm_num)).add (single 8 (by norm_num) (by norm_num)))

end Tiny

namespace StepScale

variable {k c : ℕ} {θ p Λ μ U L P H E : ℝ} (s : StepScale X k θ p Λ μ U L P H E)
include s

theorem next_cap : PowerBound X (-5996) (nextCap μ p P Λ) := by
  have h : PowerBound X 1 4 := .constant s.base (by norm_num) (by norm_num)
  have m := s.weight_bound
  exact ((m.mul ((s.two.mul s.p_bound).mul s.support_bound)).maxBound
    (m.mul ((s.two.mul s.p_bound).add ((s.p_bound.mul s.load_bound).add h)))).raise (by decide)

theorem total_rate : PowerBound X (-190) (totalRate (2*θ*p*L) θ (2*θ*p) Λ) := by
  have h := (s.tau_bound.mul s.rate_bound).add
    ((s.tau_bound.mul s.load_bound).add (s.two.mul s.theta_bound))
  exact (h.mul (s.two.add (s.two.mul s.load_bound))).raise (by decide)

private theorem test_tail {m : ℝ} (hm : 0 < m) (factor : PowerBound X 7 m) :
    Tiny X 1 (tailCost (m*nextCap μ p P Λ)
      (m*totalRate (2*θ*p*L) θ (2*θ*p) Λ) (X^(-310:ℤ))) := by
  have h : PowerBound X 1 4 := .constant s.base (by norm_num) (by norm_num)
  have d := (h.mul (factor.mul s.next_cap)).mul
    ((factor.mul s.total_rate).add (PowerBound.exact_pow s.base (-310)))
  have hX := s.pos
  have hn := (factor.mul s.total_rate).nonneg
  have hp := s.p_bound.nonneg
  have hΛ := s.load_bound.nonneg
  have hu : 0 < μ := by rw [s.weight]; positivity
  have hc : 0 < nextCap μ p P Λ := by
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    positivity
  exact Tiny.mul s.two (Tiny.ratio d (by positivity)
    (square_pow X (-310)) (by decide))

theorem resource_tail :
    Tiny X 4 (failureBound (nextCap μ p P Λ) (totalRate (2*θ*p*L) θ (2*θ*p) Λ)
      U Λ H (X^(-310:ℤ)) (X^(-330:ℤ)) (X^(5990:ℤ))) := by
  have hU := zero_lt_one.trans_le s.multiplier
  have hΛ := s.load_bound.nonneg
  have hH := s.fee
  have h : 0 < scoreFactor U Λ H := by unfold scoreFactor; positivity
  have r := Tiny.rejected (a:=X^(-330:ℤ)) (b:=X^(5990:ℤ)) (i:=-330) (j:=5990)
    s.base le_rfl le_rfl (by decide)
  exact (((s.test_tail (by positivity : 0 < 8*U) (s.mass_factor.raise (by decide))).add
    (s.test_tail h s.score_factor)).add r).raise (by decide)

theorem order_tail_bound (hc : c ≤ k) :
    Tiny X 3 (orderError c θ (X^(7660:ℤ)) (X^(7660:ℤ)) 1) := by
  have h : PowerBound X 1 4 := .constant s.base (by norm_num) (by norm_num)
  have count := PowerBound.exact_pow s.base 7660
  have d := h.mul ((s.theta_bound.mul (s.line_bound hc)).add count)
  have hX := s.pos
  have ht := s.theta_bound.nonneg
  have r := Tiny.rejected (a:=X^(7660:ℤ)) (b:=1) (i:=7660) (j:=0)
    s.base le_rfl (by rw [zpow_zero]) (by decide)
  exact (Tiny.mul s.two (Tiny.ratio d (by positivity) (square_pow X 7660) (by decide))).add r

theorem rectangle_tail_bound :
    Tiny X 0 (rectangleRate E P U μ (2*θ*p*L+2*θ*p*Λ)) := by
  have h : PowerBound X 1 16 := .constant s.base (by norm_num) (by norm_num)
  have rate := (s.tau_bound.mul s.rate_bound).add (s.tau_bound.mul s.load_bound)
  have d := (((h.mul s.support_bound).mul s.upper_bound).mul s.weight_bound).mul
    ((s.mass_factor.mul rate).add s.error_bound)
  have hX := s.pos
  have hU := zero_lt_one.trans_le s.multiplier
  have hP := zero_lt_one.trans_le s.support
  have hμ : 0 < μ := by rw [s.weight]; positivity
  have hE : 0 < E := by rw [s.error]; positivity
  have hn := rate.nonneg
  have low : X^(-600:ℤ) ≤ E^2 := by
    rw [s.error]
    exact square_pow X (-300)
  exact Tiny.ratio d (by positivity) low (by decide)

theorem board_tail_bound (hc : c ≤ k) :
    Tiny X 33000 (boardError c θ (2*θ*p) p Λ μ U L P H (X^(-310:ℤ)) (X^(-330:ℤ))
      (X^(5990:ℤ)) E (X^(7660:ℤ)) (X^(7660:ℤ)) 1) := by
  have size := s.line_bound hc
  have one : PowerBound X 1 1 := .constant s.base (by norm_num) (by norm_num)
  have h₁ := Tiny.mul (s.two.mul size) s.resource_tail
  have h₂ := Tiny.mul ((size.add one).pow 2)
    (Tiny.mul s.two (Tiny.mul (size.pow 2) s.rectangle_tail_bound))
  exact ((h₁.add (s.order_tail_bound hc)).add h₂).raise (by decide)

end StepScale

end
end CliqueFreePacking.Drift
