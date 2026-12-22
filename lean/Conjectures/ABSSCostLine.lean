import Conjectures.ABSSPayLine

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)

theorem pay_cell {a : Cell V} (v : S.allowed a) :
    A.m * (S.w a * A.hz a) ≤ 16 * ∑ c ∈ S.clash a, S.w a*S.w c := by
  rw [hz,A.M.risk_eq,mul_sum,mul_sum,mul_sum]
  apply sum_le_sum
  intro c hc
  have u := A.M.cap _ _ (S.mem_clash.mp hc).1
  change A.m * (S.w a * A.P c.1 c.2) ≤ _
  linarith only [mul_le_mul_of_nonneg_left u (A.weight v).1]

theorem pay_score {b : Bool} {x : V} (hx : x ∈ S.live b) :
    A.m * (∑ i ∈ S.line b x, S.w (cell b x i)*A.hz (cell b x i)) ≤
      16*S.score b x := by
  rw [State.score,State.arcs,sum_sigma,mul_sum,mul_sum]
  apply sum_le_sum
  exact fun i hi => A.pay_cell (S.valid.mpr ⟨hx,hi⟩)

theorem pay_line {b : Bool} {x : V} (hx : x ∈ S.live b) :
    (1-A.θ)*S.energy A.K b x -
      (32*A.θ/(Real.log A.K*A.m))*S.score b x - 4*A.B*A.delta^2*A.K ≤
      (A.strength b x).expected A := by
  apply le_trans _ (A.energy_cost hx)
  apply sub_le_sub
  · apply sub_le_sub_left
    have pk := zero_lt_one.trans_le A.kh
    field_simp [A.pm]
    linarith only [mul_le_mul_of_nonneg_left (A.pay_score hx) A.ht.le]
  · linarith only [mul_le_mul_of_nonneg_right (S.line_size A.sh b x)
      (mul_nonneg (sq_nonneg A.delta) A.pk.le)]

end Round

end
end ABSS
