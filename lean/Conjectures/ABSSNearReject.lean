import Conjectures.ABSSNearReads

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
namespace Round
variable (A : Round S) {τ γ t r : ℝ} {b : Bool} {x i j C D : V}
variable {ω η : V → Option V}

theorem accept_local {a : Cell V} (near : G.reach 1 C (G.g a.1)) (eq : G.Agrees C ω η)
    (h : A.accept ω a) : A.accept η a := by
  refine ⟨?_,?_⟩
  · rw [← eq _ (Board.reach_mono near (by decide))]
    exact h.1
  rintro ⟨_,c,ne,e,pc⟩
  have step := Board.block_reach (A.legal ω h) (A.M.supp _ _ pc.2) e
  refine h.2 ⟨h.1,c,ne,e,?_⟩
  rw [eq _ (Board.reach_mono (Board.reach_trans near step) (by decide))]
  exact pc

theorem avail_local (near : G.reach 1 C (G.g x)) (eq : G.Agrees C ω η) (b : Bool) :
    A.avail ω b x ↔ A.avail η b x := by
  have transfer {ξ ζ : V → Option V} (same : G.Agrees C ξ ζ)
      (h : A.avail ξ b x) : A.avail ζ b x := by
    intro a ha e
    have n : G.reach 1 C (G.g a.1) := by
      rw [State.group_index (A.legal ζ ha) (b:=b) (x:=x) e]
      exact near
    exact h a (A.accept_local n same.symm ha) e
  exact ⟨transfer eq,transfer eq.symm⟩

theorem track_local (b : Bool) {U : Finset V} {u : ℝ}
    (near : ∀ x ∈ U, G.reach 1 C (G.g x)) (eq : G.Agrees C ω η) :
    A.track γ b U u ω ↔ A.track γ b U u η := by
  have sub (x) (hx : x ∈ U) (a : Cell V) (va : S.allowed a) (e : atIndex b x a) :
      G.reach 3 C (G.g a.1) := by
    rw [State.group_index va e]
    exact Board.reach_mono (near x hx) (by decide)
  have same : A.back ω b U = A.back η b U := by
    refine filter_congr fun x hx => ?_
    exact and_congr (A.avail_local (near x hx) eq b) (A.probed_local (sub x hx) eq)
  exact and_congr (A.trial_local _ sub eq) (by simp only [few,same])

end Round

end
end ABSS
