import Conjectures.PathPairDistant
import Conjectures.PathPairLength
import Conjectures.PathPairExtend

/-! A path-pairable graph of maximum degree at most d has fewer than
8 d^d vertices. A matching across two fixed equal halves avoids the need
for a Hamiltonicity theorem. -/

namespace PathPair
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}

theorem size_bound (he : Even (Fintype.card V)) (h : PathPairable G)
    (hd : 2 ≤ d) (cap : G.maxDegree ≤ d) : Fintype.card V < 8*d^d := by
  obtain ⟨n,hn⟩ := he
  by_contra! large
  have l : 4*d^d ≤ n := by omega
  obtain ⟨x,y,inj,far⟩ := distant hn hd cap l
  obtain ⟨p,path,dis⟩ := h (Fin n) x y inj
  have need : n*(d+1) ≤ G.edgeFinset.card := by
    have len (i : Fin n) : d+1 ≤ (p i).length :=
      Nat.lt_of_not_ge fun short => far i (mem_ball.mpr ⟨p i,short⟩)
    simpa using (sum_le_sum (s:=univ) (fun i _ => len i)).trans (path_budget p path dis)
  have cost := (edge_budget G).trans (Nat.mul_le_mul_left _ cap)
  have pn : 0 < n := lt_of_lt_of_le (by positivity) l
  rw [hn] at cost
  nlinarith only [need,cost,pn]

theorem log_size (he : Even (Fintype.card V)) (h : PathPairable G)
    (hd : 2 ≤ d) (cap : G.maxDegree ≤ d) :
    Real.log (Fintype.card V) ≤ Real.log 8 + d*Real.log d := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with zero|pos
  · rw [zero,Nat.cast_zero,Real.log_zero]
    exact add_nonneg (Real.log_nonneg (by norm_num))
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))))
  have bound : (Fintype.card V:ℝ) ≤ 8*(d:ℝ)^d := by
    exact_mod_cast (size_bound he h hd cap).le
  exact (Real.log_le_log (by positivity) bound).trans_eq (by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow])

end
end PathPair
