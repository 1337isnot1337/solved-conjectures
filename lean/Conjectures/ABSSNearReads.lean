import Conjectures.ABSSNearGroup

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}

theorem State.group_side {a : Cell V} (va : S.allowed a) (b : Bool) :
    G.g (side b a) = G.g a.1 := by
  cases b
  · rfl
  · exact va.2.2.symm

theorem State.group_index {a : Cell V} (va : S.allowed a) {b : Bool} {x : V}
    (e : atIndex b x a) : G.g a.1 = G.g x :=
  (State.group_side va b).symm.trans (congrArg G.g e)

namespace Board

theorem across {x y : V} (edge : G.R x y) : G.linked (G.g x) (G.g y) :=
  ⟨x,G.mem_group.mpr rfl,y,G.mem_group.mpr rfl,edge⟩

theorem edge_reach {a c : Cell V} (e : G.edge a c) : G.reach 1 (G.g a.1) (G.g c.1) :=
  reach_linked (across e.1)

theorem block_reach {a c : Cell V} (va : S.allowed a) (vc : S.allowed c)
    (e : G.block a c) : G.reach 1 (G.g a.1) (G.g c.1) := by
  rcases e with e | e
  · exact edge_reach e
  rw [va.2.2,vc.2.2,e]
  exact G.reach_refl _ _

def Agrees (G : Board V) (C : V) (ω η : V → Option V) :=
  ∀ z, G.reach 3 C (G.g z) → ω z = η z

theorem Agrees.symm {C : V} {ω η : V → Option V} (e : G.Agrees C ω η) :
    G.Agrees C η ω := fun z hz => (e z hz).symm

end Board

namespace Round
variable (A : Round S) {C : V} {ω η : V → Option V}

theorem probed_local {E : Cell V → Prop}
    (sub : ∀ a, S.allowed a → E a → G.reach 3 C (G.g a.1))
    (eq : G.Agrees C ω η) : probed A.P E ω ↔ probed A.P E η := by
  have transfer {x y : V → Option V} (same : G.Agrees C x y) :
      probed A.P E x → probed A.P E y := by
    rintro ⟨z,i,h,e⟩
    refine ⟨z,i,?_,e⟩
    rw [← same z (sub _ (A.M.supp z i h.2) e)]
    exact h
  exact ⟨transfer eq,transfer eq.symm⟩

theorem trial_local {I : Type} (D : Trial V I)
    (sub : ∀ i ∈ D.T, ∀ a, S.allowed a → D.E i a → G.reach 3 C (G.g a.1))
    {γ : ℝ} (eq : G.Agrees C ω η) :
    D.near A γ ω ↔ D.near A γ η := by
  have e : D.total A ω = D.total A η := by
    refine sum_congr rfl fun i hi => ?_
    simp only [A.probed_local (sub i hi) eq]
  simp only [Trial.near,e]

end Round

end
end ABSS
