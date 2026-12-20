import Conjectures.ABSSRiskEdge

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

def sameTest (G : Board V) (a c z : Cell V) :=
  (G.edge a z ∨ G.edge c z) ∨ atIndex false a.1 z

def lineTest (G : Board V) (b : Bool) (a z : Cell V) :=
  G.edge a z ∨ atIndex (!b) (side (!b) a) z

namespace Round

variable {S : State G} (A : Round S)

def both (a c : Cell V) := risk A.P fun z => G.edge a z ∧ G.edge c z

theorem same_test {a c : Cell V} (va : S.allowed a) (vc : S.allowed c) :
    A.hz a + A.hz c + 1 - (2*A.θ + A.both a c) ≤ risk A.P (sameTest G a c) ∧
    risk A.P (sameTest G a c) ≤ A.hz a + A.hz c + 1 := by
  have h := A.add_index (b:=false) (A.joined (E:=G.edge a) (F:=G.edge c) rfl rfl le_rfl)
    (show a.1 ∈ S.live false from va.1) (A.risk_flags va vc _ _)
  unfold hz both sameTest
  exact ⟨by linarith only [h.1],h.2⟩

theorem line_test {a : Cell V} (va : S.allowed a) (b : Bool) :
    risk A.P (lineTest G b a) ≤ A.hz a + 1 := by
  have ha : side (!b) a ∈ S.live (!b) := by cases b; exact va.2.1; exact va.1
  exact (A.M.risk_union _ _).trans_eq (congrArg (_ + ·) (A.M.risk_index ha))

end Round

end
end ABSS
