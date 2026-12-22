import Conjectures.FourierProjectCharacter

/-! Frequencies of the address function. The data bits are indexed
by addresses, which are linear functionals on the first factor. -/

namespace FourierDim.Address
open Project
open scoped Classical
noncomputable section

abbrev Space (A : Type) [AddCommGroup A] [Module (ZMod 2) A] :=
  A × (Input A → ZMod 2)

variable {A : Type} [AddCommGroup A] [Module (ZMod 2) A]

def row (p : A × Input A) : Space A := (p.1, Pi.single p.2 1)

theorem row_injective : Function.Injective (row (A:=A)) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  have e : a = b := congrArg Prod.fst h
  have eq := congrArg Prod.snd h
  have f : x = y := by
    by_contra ne
    have c := congrFun eq x
    simp [row,ne] at c
  exact Prod.ext e f

variable [Fintype A]

def coeff (z : Space A) : ℝ :=
  if h : ∃ p, row p = z then sign h.choose.2 h.choose.1 / Fintype.card A else 0

theorem coeff_row (p : A × Input A) :
    coeff (row p) = sign p.2 p.1 / Fintype.card A := by
  have h : ∃ q, row q = row p := ⟨p,rfl⟩
  rw [coeff,dite_eq_left h,row_injective h.choose_spec]

end
end FourierDim.Address
