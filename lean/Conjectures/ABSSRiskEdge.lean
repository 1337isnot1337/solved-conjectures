import Conjectures.ABSSRiskUnion

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

def edgeTest (G : Board V) (b : Bool) (a c z : Cell V) :=
  (((G.edge a z ∨ G.edge c z) ∨ atIndex (!b) (side (!b) a) z) ∨
    atIndex false c.1 z) ∨ atIndex true c.2 z

namespace Round
variable {S : State G} (A : Round S)

theorem add_index {E : Cell V → Prop} {u v l : ℝ} {b : Bool} {x : V}
    (prev : u ≤ risk A.P E ∧ risk A.P E ≤ v) (hx : x ∈ S.live b)
    (h : risk A.P (fun z => E z ∧ atIndex b x z) ≤ l) :
    u+1-l ≤ risk A.P (fun z => E z ∨ atIndex b x z) ∧
    risk A.P (fun z => E z ∨ atIndex b x z) ≤ v+1 := by
  have r := A.joined rfl (A.M.risk_index hx) h
  exact ⟨by linarith [prev.1,r.1],by linarith [prev.2,r.2]⟩

theorem risk_flags {a c : Cell V} (va : S.allowed a) (vc : S.allowed c)
    (b : Bool) (x : V) :
    risk A.P (fun z => (G.edge a z ∨ G.edge c z) ∧ atIndex b x z) ≤ 2*A.θ :=
  (A.M.risk_overlap _ _ _).trans
    ((add_le_add (A.tiny_index va _ _) (A.tiny_index vc _ _)).trans_eq (two_mul _).symm)

theorem edge_test {a c : Cell V} (va : S.allowed a) (vc : S.allowed c)
    (e : G.edge a c) (b : Bool) :
    A.hz a + A.hz c + 3 - 9*A.θ ≤ risk A.P (edgeTest G b a c) ∧
      risk A.P (edgeTest G b a c) ≤ A.hz a + A.hz c + 3 := by
  have ha : side (!b) a ∈ S.live (!b) := by cases b; exact va.2.1; exact va.1
  have diff (t : Bool) : (!b) = t → side (!b) a ≠ side t c := by
    rintro rfl
    have i : a.2 ≠ c.2 := fun eq => G.li _ (eq ▸ e.2)
    have x : a.1 ≠ c.1 := fun eq => G.ri _ (eq ▸ e.1)
    cases b; exact i; exact x
  have h1 := A.add_index (And.intro (A.disjoint_risk e).ge (A.disjoint_risk e).le)
    ha (A.risk_flags va vc _ _)
  have h2 := A.add_index (b:=false) h1 (show c.1 ∈ S.live false from vc.1)
    ((A.M.risk_overlap _ _ _).trans (add_le_add (A.risk_flags va vc _ _) (A.index_joint _ _ _ _ (diff false))))
  have h3 := A.add_index (b:=true) h2 (show c.2 ∈ S.live true from vc.2.1)
    ((A.M.risk_overlap _ _ _).trans (add_le_add ((A.M.risk_overlap _ _ _).trans
      (add_le_add (A.risk_flags va vc _ _) (A.index_joint _ _ _ _ (diff true))))
      (A.index_joint _ _ _ _ (by simp))))
  unfold edgeTest
  exact ⟨by linarith only [h3.1],by linarith only [h3.2]⟩

end Round

end
end ABSS
