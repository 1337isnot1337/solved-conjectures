import Conjectures.UlamEmbedExpect

namespace Ulam.Embed
open Finset Function PCF Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {R : System V} {U D : Finset V}
    {N t L z W b : ℝ}

theorem Spread.enough (a : Spread R U N t z b)
    (s : Scale V N t L z W b) (hl : L = log (Fintype.card V))
    (low : b*t/L ≤ D.card) (high : (D.card:ℝ) ≤ t) :
    prob (fun f : V → V =>
      ((candidates R U D (quota t L W b D.card) f).card:ℝ) < 2*N^940) ≤ 1/8 := by
  let r := quota t L W b D.card
  let F (f : V → V) := ((candidates R U D r f).card:ℝ)
  have m : N^960 ≤ avg F := a.expect s hl low high
  have hn := s.pos
  have h : ∀ x, (1/N^900)*(if x ∈ D then N^690 else 0) ≤ 1 := by
    intro x
    split
    · rw [one_div,inv_mul_le_iff₀ (by positivity : 0 < N^900),mul_one]
      exact s.pow (by decide)
    · simp
  have e := avg_exp (candidate_changes a.pairs a.small U D r)
    (by positivity : 0 ≤ 1/N^900) h
  have e' : avg (fun ω => exp ((1/N^900)*(-F ω))) ≤ exp ((1/N^900)*avg (fun ω => -F ω)+1) :=
    e.trans (exp_le_exp.mpr (add_le_add le_rfl (s.exp_cost high)))
  refine le_trans (prob_mono ?_) ((prob_exp (b:=N^940) (by positivity) e').trans s.exp_small)
  intro ω bad
  rw [avg_neg]
  change F ω < 2*N^940 at bad
  linarith only [bad,m,s.room (by decide : 940 < 960),pow_pos hn 940]

end
end Ulam.Embed
