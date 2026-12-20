import Conjectures.UlamEmbedLocal

namespace Ulam.Embed
open Finset Function PCF Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {R : System V} {U D : Finset V}
    {N t L z W b : ℝ}

structure Spread (R : System V) (U : Finset V) (N t z b : ℝ) : Prop where
  pairs : Pairs R
  small : ∀ x, (degree R x:ℝ) ≤ N^690
  many : N^970 ≤ (U.card:ℝ)
  long : ∀ x ∈ U, b*t^2/z^2 ≤ degree R x

theorem Spread.expect [Nonempty V] (a : Spread R U N t z b)
    (s : Scale V N t L z W b) (hl : L = log (Fintype.card V))
    (low : b*t/L ≤ D.card) (high : (D.card:ℝ) ≤ t) :
    N^960 ≤ avg (fun f =>
      ((candidates R U D (quota t L W b D.card) f).card:ℝ)) := by
  have hn := s.pos
  unfold candidates
  rw [avg_filter U (fun f : V → V => fun x =>
    quota t L W b D.card ≤ (hits D (nbr R x) f).card)]
  calc
    _ = N^970*(1/N^10) := by field_simp
    _ ≤ U.card*(1/N^10) := mul_le_mul_of_nonneg_right a.many (by positivity)
    _ = ∑ _ ∈ U, 1/N^10 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun x hx =>
      s.hit_probability hl low high (by rw [a.pairs.nbr_card]; exact a.long x hx)

omit [DecidableEq V] in
theorem Scale.exp_small (s : Scale V N t L z W b) :
    exp (1 - (1/N^900)*N^940) ≤ 1/8 := by
  have hn := s.pos
  rw [show 1 - (1/N^900)*N^940 = -(N^40-1) by field_simp; ring,
    exp_neg,inv_eq_one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have h : N ≤ N^40 := by simpa using s.pow (by decide : 1 ≤ 40)
  linarith only [h,s.big,add_one_le_exp (N^40-1)]

theorem Scale.exp_cost (s : Scale V N t L z W b) (high : (D.card:ℝ) ≤ t) :
    (1/N^900)^2 * ∑ x, (if x ∈ D then N^690 else 0)^2 ≤ 1 := by
  have hn := s.pos
  have eq : (∑ x, (if x ∈ D then N^690 else 0)^2) = D.card * (N^690)^2 := by
    simp [ite_pow]
  rw [eq]
  calc
    _ ≤ (1/N^900)^2 * (N^334*(N^690)^2) := by
      gcongr
      exact high.trans s.high
    _ = 1/N^86 := by field_simp
    _ ≤ 1 := div_le_self zero_le_one (one_le_pow₀ s.one)

end
end Ulam.Embed
