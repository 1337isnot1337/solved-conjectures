import Conjectures.CliqueFreePackingSharpFactors

/-! The reciprocal survival sum controls the remaining board order.
Its error is small even relative to the final survival probability. -/

namespace CliqueFreePacking.Sharp
open Real Finset Drift Iteration
noncomputable section

structure Sizing (k m p η e : ℝ) : Prop where
  initial : 0 < k
  time : 0 < p
  slack : 0 < η
  small : η ≤ 1/30
  error : e ≤ p*(η/100)
  lower : (1-η/50)*(k*p) ≤ m
  upper : m ≤ (1+η/30)*(k*p)

variable {X r θ η e p m k : ℝ} {t T : ℕ}

theorem Clock.duration (c : Clock X r θ T) {a : Rates} (w : Window a X η T)
    (ht : t ≤ T) (hs : 0 < θ) :
    t*a.E ≤ survival θ t*(η/100) := by
  have hp := c.pos
  have h1 : 1/r^4/2 ≤ survival θ t :=
    c.bounds.1.trans (pow_le_pow_of_le_one (by linarith only [c.small])
      (sub_le_self _ hs.le) ht)
  have h : PowerBound X 64 r := ⟨c.large,hp.le,c.eqn.ge⟩
  have h2 : PowerBound X 1 2 := .constant c.large (by norm_num) (by norm_num)
  have hz := lower_div c.large (show X^(0:ℤ) ≤ 1 by rw [zpow_zero]) (h.pow 4) (by positivity)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) w.err).trans ?_
  exact w.accumulated.lower (lower_mul c.large
    ((lower_div c.large hz h2 (by norm_num)).trans h1)
    (lower_div c.large w.eta (.constant c.large (by norm_num) (by norm_num))
      (by norm_num))) (by decide)

theorem size_of_reciprocals {I : Type} {S : Finset I} {ρ : I → ℝ}
    (hk : 0 < k) (hp : 0 < p) (hl : p ≤ 1) (hη : 0 < η) (hs : η ≤ 1/30)
    (he : e ≤ p*(η/100))
    (rates : ∀ i ∈ S, p ≤ ρ i ∧ ρ i ≤ (1+η/100)*p)
    (total : |(∑ i ∈ S, 1/(k*ρ i))-1| ≤ e) : Sizing k S.card p η e := by
  have low : (∑ i ∈ S, 1/(k*ρ i)) ≤ ∑ _ ∈ S, 1/(k*p) :=
    sum_le_sum fun i hi => one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (rates i hi).1 hk.le)
  have up : (∑ _ ∈ S, 1/(k*((1+η/100)*p))) ≤ ∑ i ∈ S, 1/(k*ρ i) :=
    sum_le_sum fun i hi => one_div_le_one_div_of_le (mul_pos hk (hp.trans_le (rates i hi).1))
      (mul_le_mul_of_nonneg_left (rates i hi).2 hk.le)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at low up
  obtain ⟨h₁,h₂⟩ := abs_le.mp total
  have hs' : e ≤ η/100 := he.trans (mul_le_of_le_one_left (by positivity) hl)
  refine ⟨hk,hp,hη,hs,he,?_,?_⟩
  · rw [← le_div_iff₀ (by positivity)]
    linarith only [low,h₁,hs',hη]
  have hh := (div_le_iff₀ (by positivity)).mp (up.trans
    (show (∑ i ∈ S, 1/(k*ρ i)) ≤ 1+η/100 by linarith only [h₂,hs']))
  have hc : (1+η/100)^2 ≤ 1+η/30 := by
    nlinarith only [hη,mul_le_mul_of_nonneg_left hs hη.le]
  linarith only [hh,mul_le_mul_of_nonneg_right hc (mul_pos hk hp).le]

namespace Sizing
variable (s : Sizing k m p η e)
include s

theorem pos : 0 < m := lt_of_lt_of_le
  (mul_pos (by linarith only [s.small]) (mul_pos s.initial s.time)) s.lower

theorem row {z : ℝ} (hz : p*(1-η/10) ≤ z) : 1-η/5 ≤ k/m*z := by
  have hη := s.slack
  have h := mul_le_mul_of_nonneg_left s.upper (by linarith only [s.small] : 0 ≤ 1-η/5)
  rw [div_mul_eq_mul_div,le_div_iff₀ s.pos]
  have e : (1-η/5)*(1+η/30) ≤ 1-η/10 := by nlinarith
  linarith only [h,mul_le_mul_of_nonneg_left hz s.initial.le,
    mul_le_mul_of_nonneg_right e (mul_pos s.initial s.time).le]

theorem scale : k/m*p ≤ 2 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ s.pos]
  linarith only [s.lower,mul_le_mul_of_nonneg_right s.small (mul_pos s.initial s.time).le,
    mul_pos s.initial s.time]

theorem top {z : ℝ} (hz : z ≤ 3/2*p) : k/m*z ≤ 2 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ s.pos]
  linarith only [s.lower,mul_le_mul_of_nonneg_right s.small (mul_pos s.initial s.time).le,
    mul_pos s.initial s.time,mul_le_mul_of_nonneg_left hz s.initial.le]

theorem additive : k/m*e ≤ η/20 := by
  have h := mul_le_mul_of_nonneg_left s.error (div_nonneg s.initial.le s.pos.le)
  linarith only [h,mul_le_mul_of_nonneg_right s.scale s.slack.le,s.slack]

theorem factor : k/m*(p*(1-η)) ≤ 1-2*(η/5+η/20) := by
  rw [div_mul_eq_mul_div,div_le_iff₀ s.pos]
  have hη := s.slack
  have q : 1-η ≤ (1-2*(η/5+η/20))*(1-η/50) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right q (mul_pos s.initial s.time).le,
    mul_le_mul_of_nonneg_left s.lower (by linarith only [s.small] : 0 ≤ 1-2*(η/5+η/20))]

end Sizing
end
end CliqueFreePacking.Sharp
