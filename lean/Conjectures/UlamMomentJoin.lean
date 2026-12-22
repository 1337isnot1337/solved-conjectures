import Conjectures.UlamMomentPermute
import Conjectures.UlamMomentRow

namespace Ulam.Moment
open Finset Function
open scoped Classical
noncomputable section

variable {n r K k : ℕ}

open UnavoidablePartite UnavoidableBranching

variable {D : Finset (Fin n)} {m : Fin n → ℕ}

abbrev Slot (D : Finset (Fin n)) (m : Fin n → ℕ) := Σ y : ↥D, Fin (m y.val)

theorem slot_card (D : Finset (Fin n)) (m : Fin n → ℕ) :
    Fintype.card (Slot D m) = ∑ y ∈ D, m y := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact sum_attach D m

def source (a : ∀ y : ↥D, Sample n (m y.val)) (e : Slot D m) : Fin 3 → Fin n :=
  ![(a e.1 e.2).1, e.1.val, (a e.1 e.2).2]

theorem source_inj (a : ∀ y : ↥D, Sample n (m y.val)) (ord : ∀ y, Ordered (a y)) :
    Injective (source (m:=m) a) := by
  rintro ⟨y,i⟩ ⟨z,j⟩ h
  have same : y = z := Subtype.ext (congrFun h 1)
  subst z
  have eq : i = j := (ord y).1 (congrFun h 0)
  subst j
  rfl

theorem source_card {S : Finset (Fin 3 → Fin n)} (part : Partite S)
    (a : ∀ y : ↥D, Sample n (m y.val)) (ord : ∀ y, Ordered (a y))
    (src : ∀ e, source (m:=m) a e ∈ S) :
    (univ.image (fun e => edge (source (m:=m) a e))).card = ∑ y ∈ D, m y := by
  have one : Injective (fun e => edge (source (m:=m) a e)) := by
    intro e f eq
    exact source_inj (m:=m) a ord (Pairs.edge_inj part (src e) (src f) eq)
  rw [card_image_of_injective _ one,card_univ,slot_card]

end
end Ulam.Moment
