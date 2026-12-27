import WildTenCounts
import Mathlib.Data.Fintype.Option

/-!
# Completing a row with a dummy column

An empty row uses seven distinct colours missing from the seven-set O.
Complete that row to a bijection by putting the eighth colour in a
dummy column, represented by none.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C]
    (F : Factorization V C) {O : Finset V} {e : V}

/-- Complete a row to a bijection by choosing its unused colour. -/
theorem ten_row (size : O.card = 7) (eight : (F.missing O).card = 8)
    (he : F.TenEmpty O e) :
    ∃ p : Option ↥O ≃ ↥(F.missing O),
      ∀ x : ↥O, (p (some x)).val = F.colour e x.val := by
  classical
  let r (x : ↥O) : ↥(F.missing O) :=
    ⟨F.colour e x.val, mem_filter.mpr ⟨mem_univ _, he.2 _ x.property⟩⟩
  have diff (x : ↥O) : e ≠ x.val := fun h => he.1 (h.symm ▸ x.property)
  have inj : Function.Injective r := fun x y h =>
    Subtype.ext (F.colour_inj (diff x) (diff y) (congrArg Subtype.val h))
  have lt : (univ.image r).card < (univ : Finset ↥(F.missing O)).card := by
    rw [card_image_of_injective _ inj, card_univ, card_univ, Fintype.card_coe,
      Fintype.card_coe, size, eight]
    decide
  obtain ⟨c, _, miss⟩ := exists_mem_notMem_of_card_lt_card lt
  let p (x : Option ↥O) := x.elim c r
  have bij : Function.Bijective p := by
    apply (Fintype.bijective_iff_injective_and_card p).mpr
    refine ⟨?_, by rw [Fintype.card_option, Fintype.card_coe, Fintype.card_coe, size, eight]⟩
    rintro (_ | x) (_ | y) h
    · rfl
    · exact (miss (mem_image.mpr ⟨y, mem_univ _, h.symm⟩)).elim
    · exact (miss (mem_image.mpr ⟨x, mem_univ _, h⟩)).elim
    exact congrArg some (inj h)
  exact ⟨Equiv.ofBijective p bij, fun _ => rfl⟩

variable {p : Option ↥O ≃ ↥(F.missing O)}

/-- The dummy entry gives the colour that does not match e into O. -/
theorem ten_row_none (rp : ∀ x : ↥O, (p (some x)).val = F.colour e x.val) :
    F.mate (p none).val e ∉ O := by
  intro hit
  let x : ↥O := ⟨F.mate (p none).val e, hit⟩
  have eq : p (some x) = p none := Subtype.ext ((rp x).trans (F.mate_colour _ _))
  exact Option.some_ne_none _ (p.injective eq)

/-- The colour omitted by an empty row gives an edge to another exterior vertex. -/
theorem ten_empty_mate (nc : Fintype.card C = 15) (size : O.card = 7)
    (full : F.TenFull O) (he : F.TenEmpty O e) :
    ∃ f ∉ O, e ≠ f ∧ (F.ends O (F.colour e f)).card = 0 := by
  obtain ⟨p, rp⟩ := F.ten_row size (F.ten_missing nc size full) he
  exact ⟨_, F.ten_row_none rp, (F.ne _ _).symm, by
    rw [F.mate_colour]
    exact (mem_filter.mp (p none).property).2⟩

end WildFour.Factorization
