import Conjectures.UlamLowEstimate

namespace Ulam.Low
open Finset Function PCF Moment
open scoped Classical
noncomputable section

variable {n k : ℕ} {S : Fin k → Side n} {u v w : Fin k → ℝ}

theorem favorable {Ω : Type} [Fintype Ω] [Nonempty Ω] (Z D : Ω → ℝ)
    {m c : ℝ} (hm : 0 < m) (hc : 0 < c) (hd : ∀ ω, 0 ≤ D ω)
    (first : m ≤ avg Z) (second : avg D ≤ m^2*c) :
    ∃ ω, 0 < Z ω ∧ D ω ≤ Z ω ^ 2 * c := by
  obtain ⟨ω,h⟩ := Embed.at_least (fun x => 2*m*c * Z x + - D x)
  rw [avg_add,avg_mul,avg_neg] at h
  have j : m^2*c ≤ 2*m*c*Z ω - D ω := by
    linarith only [h,second,mul_le_mul_of_nonneg_left first (by positivity : 0 ≤ 2*m*c)]
  refine ⟨ω,?_,?_⟩
  · exact pos_of_mul_pos_right (show 0 < 2*m*c*Z ω from by
      linarith only [j,hd ω,show 0 < m^2*c by positivity]) (by positivity)
  linarith only [j,mul_nonneg (sq_nonneg (m-Z ω)) hc.le]

theorem outcome (hk : 0 < k) (hn : 8 ≤ n) (c : Caps S u v w) :
    ∃ ω, 0 < (winners S ω).card ∧
      ∑ i, collisions (winners S ω) i ≤ ((winners S ω).card:ℝ)^2 * rate S u v w := by
  have _ := c.inhabited
  have hc := c.rate_pos hk
  have p := scale_pos hn k
  have m : (0:ℝ) < Fintype.card (Tuple S) := by positivity
  have d (ω) : 0 ≤ scale n k^2 * ∑ i, collisions (winners S ω) i :=
    mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨ω,a,b⟩ := favorable _ _ m hc d (first hn hk S) (second c hn)
  refine ⟨ω,?_,?_⟩
  · exact_mod_cast pos_of_mul_pos_right a p.le
  rw [mul_pow,mul_assoc] at b
  exact le_of_mul_le_mul_left b (pow_pos p _)

end
end Ulam.Low
