import Conjectures.ABSSDrawProduct

namespace ABSS.Draw
open Finset Real
open scoped Classical
noncomputable section

variable {V Ω : Type} [DecidableEq V] [Fintype Ω] {p : Ω → ℝ}
variable {X T : Finset V} {F : Ω → V → ℝ} {t K μ : ℝ}

theorem Exchange.scaled (h : Exchange X p F) (sub : T ⊆ X)
    (bound : ∀ ω, p ω ≠ 0 → ∀ z ∈ X, 0 ≤ F ω z ∧ F ω z ≤ K)
    (mean : ∀ ω, p ω ≠ 0 → t * (∑ z ∈ X, F ω z) ≤ t * (μ*X.card))
    (small : |t| * K ≤ 1) :
    avg p (fun ω => exp (t * ∑ z ∈ T, F ω z)) ≤ exp ((t * μ + (t*K)^2)*T.card) := by
  simp only [mul_sum]
  refine (h.map (t * ·)).exponential sub fun ω hω => ?_
  have point (z) (hz : z ∈ X) : exp (t * F ω z) ≤ 1 + t * F ω z + (t*K)^2 := by
    obtain ⟨lo,hi⟩ := bound ω hω z hz
    have b : |t * F ω z| ≤ |t| * K := by
      rw [abs_mul,abs_of_nonneg lo]
      exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
    have hh := (abs_le.mp (abs_exp_sub_one_sub_id_le (b.trans small))).2
    have e := pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [sq_abs,mul_pow |t|,sq_abs,← mul_pow] at e
    linarith only [hh,e]
  refine (sum_le_sum point).trans ?_
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  linarith only [mean ω hω, mul_le_mul_of_nonneg_right (add_one_le_exp (t*μ + (t*K)^2))
    (Nat.cast_nonneg X.card)]

theorem Exchange.markov (h : Exchange X p F) (sub : T ⊆ X)
    (bound : ∀ ω, p ω ≠ 0 → ∀ z ∈ X, 0 ≤ F ω z ∧ F ω z ≤ K)
    (mean : ∀ ω, p ω ≠ 0 → t * (∑ z ∈ X, F ω z) ≤ t * (μ*X.card))
    (small : |t| * K ≤ 1) {b : ℝ} {E : Ω → Prop}
    (event : ∀ ω, E ω → b*T.card ≤ t * ∑ z ∈ T, F ω z) :
    chance p E ≤ exp ((t*μ + (t*K)^2 - b)*T.card) := by
  apply le_of_mul_le_mul_left _ (exp_pos (b*T.card))
  rw [← avg_indicator,← exp_add]
  refine (avg_mono h.nn ?_).trans ((h.scaled sub bound mean small).trans_eq ?_)
  · intro ω
    split
    · next hw => exact exp_le_exp.mpr (event ω hw)
    · exact (exp_pos _).le
  exact congrArg exp (by ring)

end
end ABSS.Draw
