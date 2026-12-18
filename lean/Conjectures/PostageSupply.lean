import Conjectures.PostageSecondDeletion

namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


def Tight := (n+h) * G.V ≤ (n+h+1) * G.L

theorem tight (hm : (3*(n+h)+2)*G.M.q ≤ (3*(n+h)+2+1)*m^h)
    (ha : G.A.Dense (3*(n+h)+2)) : G.Tight := by
  let R := 3*(n+h)+2
  have hp : 0 < R^2 := pow_pos (by dsimp [R];omega) _
  apply Nat.le_of_mul_le_mul_left _ hp
  change R^2*((n+h)*(G.M.q*G.A.q)) ≤ R^2*((n+h+1)*(m^h*G.A.good.card))
  calc
    _ = (n+h)*(R*G.M.q*(R*G.A.q)) := by ring
    _ ≤ (n+h)*((R+1)*m^h*((R+1)*G.A.good.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hm ha)
    _ = (n+h)*(R+1)^2*(m^h*G.A.good.card) := by ring
    _ ≤ (n+h+1)*R^2*(m^h*G.A.good.card) := Nat.mul_le_mul_right _ (Code.cost _)
    _ = _ := by ring

theorem tight_L (ht : G.Tight) : n*G.b^h ≤ n*G.L + G.b^h := by
  have hu := (Nat.mul_le_mul_left (n+h) G.b_le).trans ht
  have hv := Nat.mul_le_mul_left h G.L_le
  rw [add_mul,add_mul,add_mul,one_mul] at hu
  have := G.L_le
  omega

theorem tight_U (ht : G.Tight) : G.U ≤ (n+h+1)*G.b^h :=
  ht.trans (Nat.mul_le_mul_left _ G.L_le)

theorem lower_U : n*G.b^h ≤ G.U :=
  Nat.mul_le_mul (Nat.le_add_right _ _) G.b_le

variable [Fintype T]

theorem supply (hd : Dirichlet) (hh : 0 < h) (P : Plan pos h n S T) :
    ∃ (m : ℕ) (X : Type) (_ : Fintype X) (G : Stage pos h n m S T X),
      G.P = P ∧ G.Tight ∧ G.RoomOne ∧ G.RoomTwo := by
  let R := n * (Fintype.card S * (h^2 * n^2))
  obtain ⟨m,M,hm,hq⟩ := Low.tiles T h n (3*(n+h)+2) R
  obtain ⟨Y,fY,A,ha,hs⟩ := Joint.joint hd hh (T × Fin m) (3*(n+h)+2) (quota h n m T)
  let H : Stage pos h n m S T Y := ⟨P,M,A⟩
  refine ⟨m,Y,fY,H,rfl,H.tight hq ha,?_,hs⟩
  calc
    _ = R * m^(h-1) := by dsimp [R];ring
    _ ≤ m * m^(h-1) := Nat.mul_le_mul_right _ hm
    _ = m^h := by rw [← pow_succ',Nat.sub_add_cancel hh]
    _ ≤ H.M.q := M.lower

end
end Postage.Place.Stage
