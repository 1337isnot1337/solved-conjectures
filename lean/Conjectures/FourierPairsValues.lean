import Conjectures.FourierPairsCount
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FinCases

/-! Each four-element set contributes at most twenty-four orderings. -/

namespace FourierDim
open Finset
open scoped Classical
noncomputable section

variable {G : Type} (L : Finset G) (w : G → G → ℝ)

def position (q : Quad G) : Fin 4 → G
  | 0 => q.1
  | 1 => q.2.1
  | 2 => q.2.2.1
  | 3 => q.2.2.2

theorem position_inj {q : Quad G} (sep : separate q) : Function.Injective (position q) := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := sep
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [position] at h ⊢ <;> grind

variable [DecidableEq G]

theorem position_mem (q : Quad G) (j : Fin 4) : position q j ∈ underlying q := by
  fin_cases j <;> simp [position,underlying]

theorem orderings (Q : Finset G) (hq : Q ∈ good L w) :
    ((ordered L w).filter fun q => underlying q = Q).card ≤ 24 := by
  let U := (ordered L w).filter fun q => underlying q = Q
  have eq (q : U) : underlying q.val = Q := (mem_filter.mp q.property).2
  let f : U → (Fin 4 ↪ ↥Q) := fun q =>
    ⟨fun j => ⟨position q.val j, (eq q) ▸ position_mem q.val j⟩,
      fun _ _ h => position_inj (mem_filter.mp (mem_filter.mp q.property).1).2
        (congrArg Subtype.val h)⟩
  have inj : Function.Injective f := by
    intro q t h
    have hpos (i) : position q.val i = position t.val i :=
      congrArg (fun p : Fin 4 ↪ ↥Q => (p i).val) h
    exact Subtype.ext (Prod.ext (hpos 0)
      (Prod.ext (hpos 1) (Prod.ext (hpos 2) (hpos 3))))
  have r := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_embedding_eq,Fintype.card_coe,
    Fintype.card_fin,(good_mem L w hq).2.1] at r
  exact r

end
end FourierDim
