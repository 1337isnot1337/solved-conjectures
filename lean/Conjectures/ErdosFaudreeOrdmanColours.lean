import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Basic

/-! Colour occurrences of a base edge by field elements. The
difference of offsets in the two endpoint coordinates records
the colour, so reversing the edge just negates the label. -/

namespace ErdosFaudreeOrdmanRectangle.Lift
open Finset
open scoped Classical
noncomputable section

variable {V A F : Type} [Fintype A] [Field F] [Fintype F]

def fibre (K : A → Finset V) (u v : V) := univ.filter fun a => u ∈ K a ∧ v ∈ K a

theorem mem_fibre (K : A → Finset V) {u v : V} {a : A} :
    a ∈ fibre K u v ↔ u ∈ K a ∧ v ∈ K a := by simp [fibre]

theorem fibre_swap (K : A → Finset V) (u v : V) : fibre K u v = fibre K v u := by
  ext a
  simp [fibre,and_comm]

def offset [LinearOrder V] (K : A → Finset V) (a : A) (u v : V) : F :=
  if u < v then
    if h : (fibre K u v).card = Fintype.card F then
      if ha : a ∈ fibre K u v then
        Fintype.equivOfCardEq (by rw [Fintype.card_coe,h] : Fintype.card (↥(fibre K u v)) =
          Fintype.card F) ⟨a,ha⟩
      else 0
    else 0
  else 0

theorem ordered_offset [LinearOrder V] (K : A → Finset V) {u v : V} (lt : u < v)
    (size : (fibre K u v).card = Fintype.card F) (t : F) :
    ∃! a, (u ∈ K a ∧ v ∈ K a) ∧ offset K a u v - offset K a v u = t := by
  let e : ↥(fibre K u v) ≃ F := Fintype.equivOfCardEq (by rw [Fintype.card_coe,size])
  have val (a : ↥(fibre K u v)) : (offset K a u v - offset K a v u : F) = e a := by
    simp [offset,lt,not_lt_of_ge lt.le,size,a.property,e]
  refine ⟨(e.symm t).val,⟨(mem_fibre K).mp (e.symm t).property,
    (val _).trans (e.apply_symm_apply t)⟩,?_⟩
  rintro a ⟨ha,eq⟩
  let b : ↥(fibre K u v) := ⟨a,(mem_fibre K).mpr ha⟩
  exact congrArg Subtype.val (show b = e.symm t from
    e.injective ((val b).symm.trans (eq.trans (e.apply_symm_apply t).symm)))

theorem colour [LinearOrder V] (K : A → Finset V) {u v : V} (ne : u ≠ v)
    (size : (fibre K u v).card = Fintype.card F) (t : F) :
    ∃! a, (u ∈ K a ∧ v ∈ K a) ∧ offset K a u v - offset K a v u = t := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ordered_offset K lt size t
  rw [fibre_swap] at size
  obtain ⟨a,⟨ha,eq⟩,uniq⟩ := ordered_offset K gt size (-t)
  refine ⟨a,⟨ha.symm,?_⟩,?_⟩
  · rw [← neg_sub,eq,neg_neg]
  rintro b ⟨hb,h⟩
  exact uniq b ⟨hb.symm,by rw [← neg_sub,h]⟩

end
end ErdosFaudreeOrdmanRectangle.Lift
