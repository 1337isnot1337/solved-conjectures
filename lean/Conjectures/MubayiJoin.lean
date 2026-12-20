import Conjectures.MubayiRoot

/-! The finite graph at an internal vertex.  The two branches keep their
edges. New edges contain the parent and one of three kinds of pairs. -/

namespace LiuMubayiNonjump.Canopy

open Finset

abbrev Fork (A B : Rooted) := Option (A.V ⊕ B.V)
abbrev PairAt (A B : Rooted) := (A.V × B.V) ⊕
  ({x : A.V // x ≠ A.top} ⊕ {y : B.V // y ≠ B.top})

def leftIn (A B : Rooted) : A.V ↪ Fork A B :=
  ⟨fun x => some (.inl x), fun _ _ e => Sum.inl.inj (Option.some.inj e)⟩

def rightIn (A B : Rooted) : B.V ↪ Fork A B :=
  ⟨fun y => some (.inr y), fun _ _ e => Sum.inr.inj (Option.some.inj e)⟩

variable (A B : Rooted)

def firstEnd : PairAt A B → Fork A B
  | .inl p => some (.inl p.1)
  | .inr (.inl _) => some (.inl A.top)
  | .inr (.inr _) => some (.inr B.top)

def lastEnd : PairAt A B → Fork A B
  | .inl p => some (.inr p.2)
  | .inr (.inl x) => some (.inl x.val)
  | .inr (.inr y) => some (.inr y.val)

theorem first_some (p : PairAt A B) : none ≠ firstEnd A B p := by
  rcases p with p | x | y <;> simp [firstEnd]

theorem last_some (p : PairAt A B) : none ≠ lastEnd A B p := by
  rcases p with p | x | y <;> simp [lastEnd]

theorem ends_ne (p : PairAt A B) : firstEnd A B p ≠ lastEnd A B p := by
  rcases p with p | x | y
  · simp [firstEnd, lastEnd]
  · simp [firstEnd, lastEnd, x.property.symm]
  · simp [firstEnd, lastEnd, y.property.symm]

def crown : Finset (Finset (Fork A B)) :=
  univ.image fun p => {none, firstEnd A B p, lastEnd A B p}

theorem edge_inj (p q : PairAt A B)
    (e : ({none, firstEnd A B p, lastEnd A B p} : Finset (Fork A B)) =
      {none, firstEnd A B q, lastEnd A B q}) : p = q := by
  have a : firstEnd A B p ∈ ({none, firstEnd A B q, lastEnd A B q} : Finset (Fork A B)) :=
    by rw [← e]; simp
  have b : lastEnd A B p ∈ ({none, firstEnd A B q, lastEnd A B q} : Finset (Fork A B)) :=
    by rw [← e]; simp
  clear e
  rcases p with ⟨p,x⟩ | ⟨u,hu⟩ | ⟨v,hv⟩ <;>
    rcases q with ⟨q,y⟩ | ⟨w,hw⟩ | ⟨z,hz⟩ <;>
    simp [firstEnd, lastEnd] at a b ⊢ <;> grind

/-- Realize a binary branching vertex by a new root on two disjoint graphs. -/
def graft : Rooted where
  V := Fork A B
  ft := inferInstance
  de := inferInstance
  top := none
  edges := (A.edges.map (liftE (leftIn A B)) ∪ B.edges.map (liftE (rightIn A B))) ∪ crown A B
  uniform := Unif3_union (Unif3_union (Unif3_map _ A.uniform) (Unif3_map _ B.uniform))
    (Unif3_image_triple univ (fun _ => none) (firstEnd A B) (lastEnd A B)
      (fun p _ => first_some A B p) (fun p _ => last_some A B p) (fun p _ => ends_ne A B p))

end LiuMubayiNonjump.Canopy
