import Conjectures.FourierAddressBasic
import Conjectures.FourierSignBasic

namespace FourierDim.Address
open Finset Project
open scoped Classical

variable {A : Type} [AddCommGroup A] [Module (ZMod 2) A] [Fintype A] [Fintype (Input A)]

theorem row_mem (p : A × Input A) : row p ∈ Pairs.support coeff := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [coeff_row]
  exact div_ne_zero (sign_ne _ _) (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

theorem support_eq (A : Type) [AddCommGroup A] [Module (ZMod 2) A]
    [Fintype A] [Fintype (Input A)] :
    Pairs.support (coeff (A:=A)) = univ.image row := by
  ext z
  constructor
  · intro hz
    by_cases h : ∃ p, row p = z
    · obtain ⟨p,rfl⟩ := h
      exact mem_image_of_mem _ (mem_univ p)
    · exact ((mem_filter.mp hz).2 (by rw [coeff,dite_eq_right h])).elim
  · intro hz
    obtain ⟨p,_,rfl⟩ := mem_image.mp hz
    exact row_mem p

theorem count (A : Type) [AddCommGroup A] [Module (ZMod 2) A]
    [Fintype A] [Fintype (Input A)] :
    (Pairs.support (coeff (A:=A))).card = Fintype.card A ^ 2 := by
  rw [support_eq,card_image_of_injective _ row_injective,card_univ,
    Fintype.card_prod,input_card A,sq]

end FourierDim.Address
