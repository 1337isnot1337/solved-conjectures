import Conjectures.YanPengCorePair

/-! Symmetrization via a label map to the original host. Concentration
counts ordered pairs with equal labels, including diagonal pairs. -/

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t q : ℕ}
  {G : Graph V} {F : Graph (Fin t)} {p p' : V → V} {W U e : Finset V} {x y : V}

def BL (r : ℕ) (U : Finset V) (G : Graph V) (p : V → V) : Graph V :=
  (U.powersetCard r).filter fun e => e.image p ∈ G

def Admissible (U : Finset V) (p : V → V) : Prop := ∀ x ∈ U, p x ∈ U

def Saturated (G : Graph V) (W : Finset V) (p : V → V) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, p x ≠ p y → Covered G (p x) (p y)

def labelSize (U : Finset V) (p : V → V) (x : V) :=
  (U.filter fun y => p y = p x).card

def concentration (U : Finset V) (p : V → V) := ∑ x ∈ U, labelSize U p x

def Improves (r : ℕ) (U : Finset V) (G : Graph V) (p p' : V → V) : Prop :=
  (BL r U G p).card ≤ (BL r U G p').card ∧
    ((BL r U G p).card = (BL r U G p').card → concentration U p < concentration U p')

theorem mem_BL : e ∈ BL r U G p ↔ e ⊆ U ∧ e.card = r ∧ e.image p ∈ G := by
  simp only [BL,mem_filter,mem_powersetCard,and_assoc]

theorem BL_uniform (r : ℕ) (U : Finset V) (G : Graph V) (p : V → V) :
    IsUniform r (BL r U G p) := fun _ h => (mem_BL.mp h).2.1

theorem BL_on (r : ℕ) (U : Finset V) (G : Graph V) (p : V → V) :
    On (BL r U G p) U := fun _ h => (mem_BL.mp h).1

theorem BL_id (ug : IsUniform r G) (onG : On G U) : BL r U G id = G := by
  ext D
  rw [mem_BL,image_id]
  exact ⟨fun h => h.2.2,fun h => ⟨onG _ h,ug _ h,h⟩⟩

omit [DecidableEq V] in
theorem Saturated.mono (sat : Saturated G U p) (sub : W ⊆ U) : Saturated G W p :=
  fun x hx y hy => sat x (sub hx) y (sub hy)

end
end YanPengSparsePerfection.Turan
