import Conjectures.ABSSRejectResult
import Conjectures.ABSSGain
import Conjectures.ABSSExtend

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

def Board.block (G : Board V) (a c : Cell V) := G.edge a c ∨ c.2 = a.2

theorem Board.block_symm {a c : Cell V} (e : G.block a c) : G.block c a :=
  e.imp G.symm Eq.symm

namespace Round

variable {S : State G} (A : Round S) (ω : V → Option V)

def accept (a : Cell V) := picked A.P a (ω a.1) ∧ ¬ rejected A.P G.block a ω

def avail (b : Bool) (x : V) := ∀ a, A.accept ω a → side b a ≠ x

def next (b : Bool) := (S.live b).filter (A.avail ω b)

def update : State G where
  X := A.next ω false
  I := A.next ω true
  w a := if ¬probed A.P (G.edge a) ω then A.clip a else 0

theorem keep {x : V} {b : Bool} :
    x ∈ (A.update ω).live b ↔ x ∈ S.live b ∧ A.avail ω b x := by
  cases b <;> exact mem_filter

theorem update_sub (b : Bool) : (A.update ω).live b ⊆ S.live b :=
  fun _ h => (A.keep ω |>.mp h).1

theorem update_valid {a : Cell V} (h : (A.update ω).allowed a) : S.allowed a :=
  ⟨A.update_sub ω false h.1,A.update_sub ω true h.2.1,h.2.2⟩

theorem legal {a : Cell V} (h : A.accept ω a) : S.allowed a := A.M.supp _ _ h.1.2

theorem accept_sep {a c : Cell V} (ha : A.accept ω a) (hc : A.accept ω c)
    (e : G.block a c) : c.1 = a.1 := by
  by_contra n
  exact ha.2 ⟨ha.1,c,n,e,hc.1⟩

def chosen (x : V) := (ω x).getD x
def fixed := S.X.filter fun x => A.accept ω (x,chosen ω x)

theorem on_fixed {x : V} (h : x ∈ A.fixed ω) : A.accept ω (x,chosen ω x) :=
  (mem_filter.mp h).2

theorem accepted {a : Cell V} (h : A.accept ω a) :
    a.1 ∈ A.fixed ω ∧ chosen ω a.1 = a.2 := by
  have e : chosen ω a.1 = a.2 := by rw [chosen,h.1.1]; rfl
  refine ⟨mem_filter.mpr ⟨(A.legal ω h).1,?_⟩,e⟩
  rw [e]
  exact h

theorem fits : S.Fits (A.fixed ω) (chosen ω) := by
  refine ⟨filter_subset _ _,fun x hx => (A.legal ω (A.on_fixed ω hx)).2.1,?_,?_,?_⟩
  · intro x hx y hy e
    exact A.accept_sep ω (A.on_fixed ω hy) (A.on_fixed ω hx) (.inr e)
  · intro x hx
    have h := A.on_fixed ω hx
    exact ⟨(A.legal ω h).2.2.symm,A.M.positive A.pm _ _ h.1.2⟩
  · intro x hx y hy r l
    have eq : y = x := A.accept_sep ω (A.on_fixed ω hx) (A.on_fixed ω hy) (.inl ⟨r,l⟩)
    exact G.ri _ (eq ▸ r)

end Round

end
end ABSS
