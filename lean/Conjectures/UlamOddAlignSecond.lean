import Conjectures.UlamOddAlignLocal

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V]

def both (R : System V) (p q : Trial V) :=
  prob (fun f => occurs R p f ∧ occurs R q f)

theorem both_nn (R : System V) (p q : Trial V) : 0 ≤ both R p q :=
  prob_nonneg _

theorem mark_pair (R : System V) (p q : Trial V) (x : V) :
    avg (fun f => mark R x p f * mark R x q f) =
      if x ∈ p.2 ∩ q.2 then both R p q else 0 := by
  by_cases a : x ∈ p.2
  · by_cases b : x ∈ q.2
    · rw [ite_eq_left (mem_inter.mpr ⟨a,b⟩),both,prob]
      congr 1
      funext f
      by_cases m : occurs R p f <;> by_cases n : occurs R q f <;> simp [mark,a,b,m,n,bit]
    simp [mark,b,avg_eq]
  simp [mark,a,avg_eq]

theorem pair_sum (R : System V) (p q : Trial V) :
    ∑ x, avg (fun f => mark R x p f * mark R x q f) =
      ((p.2 ∩ q.2).card:ℝ)*both R p q := by
  simp only [mark_pair,← sum_filter]
  rw [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]

theorem influence_eq (A R : System V) (U : Finset V) :
    ∑ x, avg (fun f => influence A R U x f ^ 2) =
      ∑ p ∈ U ×ˢ A, ∑ q ∈ U ×ˢ A, ((p.2 ∩ q.2).card:ℝ)*both R p q := by
  have e (x) (f : V → V) :
      influence A R U x f ^ 2 = ∑ p ∈ U ×ˢ A, ∑ q ∈ U ×ˢ A, mark R x p f * mark R x q f := by
    rw [influence,sq,sum_mul]
    exact sum_congr rfl fun p _ => mul_sum _ _ _
  simp only [e,avg_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun q _ => pair_sum R p q

end
end Ulam.Odd.Align
