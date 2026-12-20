import Conjectures.UlamEmbedConflict

namespace Ulam.Embed
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {R : System V}
    {T D : Finset V} {labels : Finset V → Finset V} {N t L z W b : ℝ}

theorem inj_probability (s : Scale V N t L z W b) (size : (T.card:ℝ) ≤ N^336) :
    prob (fun f : V → V => ¬ Set.InjOn f ↑T) ≤ 1/8 := by
  have hp := s.pos
  refine (collision_bound _ T (fun x => {x}) (zero_le_one : (0:ℝ) ≤ 1)
    (by simp) ?_).trans ?_
  · intro f h
    by_contra! a
    exact h fun i hi j hj e => by
      by_contra ne
      exact a i hi j hj ne (mem_singleton.mpr e.symm)
  · rw [mul_one,s.card,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    have a := pow_le_pow_left₀ (Nat.cast_nonneg T.card) size 2
    rw [← pow_mul] at a
    rw [mul_comm]
    exact (mul_le_mul (by norm_num : (8:ℝ) ≤ 100) a (by positivity) (by norm_num)).trans
      (s.room (by omega))
end
end Ulam.Embed
