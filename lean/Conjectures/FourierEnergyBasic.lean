import Conjectures.FourierCircuitSample
import Conjectures.FourierPairsGood

/-! The ordered graph of four-term relations through a given element.
The endpoints of an edge are distinct and both avoid that element. -/

namespace FourierDim.Energy
open Finset Module
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G]

def r (S : Finset G) (d : G) : ℕ := (S.filter fun x => x+d ∈ S).card

def E (S : Finset G) (a : G) : ℕ := ∑ x ∈ S.erase a, r S (a+x)

def R (S : Finset G) (a : G) : Finset (G × G) :=
  (S.erase a ×ˢ S.erase a).filter fun e => e.1 ≠ e.2 ∧ a+e.1+e.2 ∈ S

variable {S : Finset G} {a x y : G}

theorem mem_R :
    (x,y) ∈ R S a ↔ x ∈ S.erase a ∧ y ∈ S.erase a ∧ x ≠ y ∧ a+x+y ∈ S := by
  simp only [R,mem_filter,mem_product,and_assoc]

theorem loop (S : Finset G) (a : G) : ∀ e ∈ R S a, e.1 ≠ e.2 :=
  fun _ he => (mem_filter.mp he).2.1

theorem symm (S : Finset G) (a : G) : ∀ e ∈ R S a, e.swap ∈ R S a := by
  rintro ⟨x,y⟩ h
  obtain ⟨u,v,ne,ok⟩ := mem_R.mp h
  exact mem_R.mpr ⟨v,u,ne.symm,by rwa [Pairs.swap]⟩

variable [Module (ZMod 2) G]

def Gain (S : Finset G) (A : ℝ) :=
  ∀ D : Submodule (ZMod 2) G, (S.card:ℝ) - (S.image D.mkQ).card ≤
    A * finrank (ZMod 2) D

def collided (S : Finset G) (D : Submodule (ZMod 2) G) :=
  S.filter fun x => ∃ y ∈ S, y ≠ x ∧ D.mkQ y = D.mkQ x

end
end FourierDim.Energy
