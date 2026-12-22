import Conjectures.MubayiBlock
import Mathlib.Data.Fintype.Sigma

/-! The parent triples for vertices in different blocks.  Orient each pair
once according to a fixed numbering of the blocks. -/

namespace LiuMubayiNonjump.Canopy

open scoped Classical
open Finset
noncomputable section

variable {I : Type} [Fintype I] (B : I → Block)

abbrev Body {I : Type} (B : I → Block) := Σ i, (B i).V
abbrev Peak {I : Type} (B : I → Block) := Option (Body B)

def crossing : Finset (Body B × Body B) :=
  univ.filter fun p => Fintype.equivFin I p.1.1 < Fintype.equivFin I p.2.1

variable {B} {p q : Body B × Body B}

theorem crossing_lt (hp : p ∈ crossing B) :
    Fintype.equivFin I p.1.1 < Fintype.equivFin I p.2.1 := (mem_filter.mp hp).2

theorem crossing_ne (hp : p ∈ crossing B) : p.1.1 ≠ p.2.1 :=
  fun e => (crossing_lt hp).ne (congrArg _ e)

theorem corners_ne (hp : p ∈ crossing B) : some p.1 ≠ some p.2 :=
  fun e => crossing_ne hp (congrArg Sigma.fst (Option.some.inj e))

theorem crossing_inj (hp : p ∈ crossing B) (hq : q ∈ crossing B)
    (e : ({none, some p.1, some p.2} : Finset (Peak B)) = {none, some q.1, some q.2}) : p = q := by
  have a : some p.1 ∈ ({none, some q.1, some q.2} : Finset (Peak B)) := by rw [← e]; simp
  have b : some p.2 ∈ ({none, some q.1, some q.2} : Finset (Peak B)) := by rw [← e]; simp
  simp at a b
  have ne : p.1 ≠ p.2 := fun eq => crossing_ne hp (congrArg Sigma.fst eq)
  rcases a with a|a <;> rcases b with b|b
  · exact (ne (a.trans b.symm)).elim
  · exact Prod.ext a b
  · have lt := crossing_lt hp
    rw [a,b] at lt
    exact (lt.asymm (crossing_lt hq)).elim
  · exact (ne (a.trans b.symm)).elim

variable (B)

def across : Finset (Finset (Peak B)) :=
  (crossing B).image fun p => {none, some p.1, some p.2}

theorem across_uniform : Unif3 (across B) :=
  Unif3_image_triple (crossing B) (fun _ => none) (fun p => some p.1)
    (fun p => some p.2) (by simp) (by simp) (fun _ h => corners_ne h)

end

end LiuMubayiNonjump.Canopy
