import Conjectures.PostageDraw
import Conjectures.PostageLastDigit

namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


def remote (e f : G.Edge) (ω : G.Ω) :=
  ¬Meet (G.P.team e.1) (G.P.team f.1) ∧ G.value ω f = G.value ω e

variable [Fintype T]

theorem remote_pair (e f : G.Edge) :
    num (G.remote e f) * G.V^h ≤
      ∑ ω, num (fun z => G.total f.1 z = G.value ω e) := by
  by_cases h0 : Meet (G.P.team e.1) (G.P.team f.1)
  · rw [num_none (fun _ he => he.1 h0),zero_mul]
    exact Nat.zero_le _
  have hc : Fintype.card (Fin h → G.Digit) = G.V^h := by simp [G.cardDigit]
  rw [← hc,average _ (G.draw f)]
  apply sum_le_sum
  intro ω _
  rw [← shift_num (fun z => G.total f.1 z = G.value ω e) (G.points ω f)]
  apply num_mono
  intro z hz
  have he := hz.2
  unfold value at he
  rw [G.draw_at,G.draw_away e f h0] at he
  exact he

theorem remote_row (hh : 0 < h) (e : G.Edge) (x : G.Row) :
    (∑ u : S, num (G.remote e (u,x))) * G.V^h ≤
      Fintype.card G.Ω * (G.V^(h-1) * G.P.K) := by
  rw [sum_mul]
  refine (sum_le_sum (s:=univ) fun u _ => G.remote_pair e (u,x)).trans ?_
  rw [sum_comm]
  exact sum_max (fun ω => G.full_bound hh (G.value ω e))

theorem remote_bound (hh : 0 < h) (e : G.Edge) :
    (∑ ω, num (fun f => G.remote e f ω)) ≤ Fintype.card G.Ω * G.P.K := by
  rw [← num_comm (G.remote e),Fintype.sum_prod_type,sum_comm]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos G.neV h)
  rw [sum_mul]
  refine (sum_max (G.remote_row hh e)).trans ?_
  have hl : Fintype.card G.Row ≤ G.V := by
    simpa [Row,L] using G.L_le.trans G.b_le
  refine (Nat.mul_le_mul_right _ hl).trans_eq ?_
  calc
    _ = Fintype.card G.Ω * G.P.K * (G.V * G.V^(h-1)) := by ring
    _ = _ := by rw [← pow_succ',Nat.sub_add_cancel hh]

end
end Postage.Place.Stage
