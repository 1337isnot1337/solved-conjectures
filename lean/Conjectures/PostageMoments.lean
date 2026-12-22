import Conjectures.PostageSupply
import Conjectures.PostageCollision
import Conjectures.PostageHistogram

namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


def place (ω : G.Ω) (e : G.Edge) : Fin G.U := ⟨G.value ω e,G.below ω e⟩
def use (ω : G.Ω) (i : Fin G.U) (e : G.Edge) :=
  G.Clean ω e ∧ G.place ω e = i
def Y (ω : G.Ω) (i : Fin G.U) := num (G.use ω i)

theorem total_Y (ω : G.Ω) : ∑ i, G.Y ω i = num (G.Clean ω) :=
  (num_fixed (G.Clean ω) (G.place ω)).symm

theorem square_Y (ω : G.Ω) : (∑ i, G.Y ω i ^ 2) ≤
    ∑ e, num (fun f => G.value ω f = G.value ω e) := by
  refine (square_clean (G.Clean ω) (G.place ω)).trans_eq ?_
  apply sum_congr rfl
  intro e _
  exact num_congr (fun _ => Fin.ext_iff)

theorem edges_le : Fintype.card G.Edge ≤ n*G.P.K*G.b^h := by
  rw [G.cardEdge]
  exact Nat.mul_le_mul (Nat.le.intro G.P.size) G.L_le

theorem shortfall (ht : G.Tight) :
    n*G.P.K*G.b^h ≤ Fintype.card G.Edge + (G.P.d+1)*G.P.K*G.b^h := by
  calc
    _ = G.P.K * (n*G.b^h) := by ring
    _ ≤ G.P.K * (n*G.L + G.b^h) := Nat.mul_le_mul_left _ (G.tight_L ht)
    _ = (Fintype.card S + G.P.d*G.P.K)*G.L + G.P.K * G.b^h := by
      rw [G.P.size];ring
    _ ≤ Fintype.card S*G.L + G.P.d*G.P.K*G.b^h + G.P.K * G.b^h := by
      rw [add_mul]
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ G.L_le) _) _
    _ = _ := by rw [G.cardEdge];ring

variable [Fintype T]

theorem second (hh : 0 < h) :
    (∑ ω, ∑ i, G.Y ω i ^ 2) ≤ Fintype.card G.Ω * ((n+1)*G.P.K^2*G.b^h) := by
  refine (sum_le_sum (s:=univ) fun ω _ => G.square_Y ω).trans ?_
  rw [sum_comm]
  refine (sum_max (G.collision hh)).trans ?_
  refine (Nat.mul_le_mul_right _ G.edges_le).trans ?_
  calc
    _ = (n*(G.P.K+G.P.O))*(Fintype.card G.Ω*G.P.K*G.b^h) := by ring
    _ ≤ ((n+1)*G.P.K)*(Fintype.card G.Ω*G.P.K*G.b^h) := by
      apply Nat.mul_le_mul_right
      rw [mul_add,add_mul,one_mul]
      exact Nat.add_le_add_left G.P.scarce _
    _ = _ := by ring

end
end Postage.Place.Stage
