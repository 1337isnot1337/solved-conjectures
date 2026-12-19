import Conjectures.Asides.Xkcd2529Slots
import Conjectures.Asides.Xkcd2529Variables

/-! # A box in which either guarded path can be inserted

The perimeter is traversed between two adjacent points on its right.
Two interior connectors let us use the pattern in a fixed orientation,
regardless of the order of the entry and exit points on the perimeter.
-/

namespace MarbleWalk.Patterns
open Finset Slots

def box : Finset Point := Icc (-2:ℤ) 7 ×ˢ Icc (-2:ℤ) 5

def border : Path :=
  [(7,1),(7,0),(7,-1),(7,-2),(6,-2),(5,-2),(4,-2),(3,-2),(2,-2),(1,-2),
   (0,-2),(-1,-2),(-2,-2),(-2,-1),(-2,0),(-2,1),(-2,2),(-2,3),(-2,4),(-2,5),
   (-1,5),(0,5),(1,5),(2,5),(3,5),(4,5),(5,5),(6,5),(7,5),(7,4),
   (7,3),(7,2)]

def across (f : Bool) : Path :=
  [(6,1),(5,1)] ++ shape f ++ [(5,2),(6,2)]

def around (f : Bool) : Path :=
  [(6,2),(5,2),(5,1)] ++ shape f ++
  [(4,3),(4,4),(3,4),(2,4),(1,4),(0,4),(-1,4),(-1,3),(-1,2),(-1,1),
   (-1,0),(-1,-1),(0,-1),(1,-1),(2,-1),(3,-1),(4,-1),(5,-1),(6,-1),(6,0),
   (6,1)]

private instance adjDec : DecidableRel Adj := fun p q => by unfold Adj; infer_instance

theorem boundary {p q : Point} (hp : p ∈ box) (hq : q ∉ box) (ha : Adj p q) : p ∈ border := by
  obtain ⟨x,y⟩ := p
  simp only [box,mem_product,mem_Icc] at hp hq
  simp only [Adj] at ha
  have e : x = -2 ∨ x = 7 ∨ y = -2 ∨ y = 5 := by omega
  simp only [border,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  rcases e with e|e|e|e <;> subst_vars <;> norm_num <;> omega

def Has (f : Bool) (w : Path) := ∃ x, slot f x <:+: w

theorem shape_has (f : Bool) : Has f (shape f) := by
  refine ⟨0,?_⟩
  simp [slot, shift]

theorem Has.lift {f : Bool} {w v : Path} (h : Has f w) (he : w <:+: v) : Has f v := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,hx.trans he⟩

theorem Has.shifted {f : Bool} {w : Path} (h : Has f w) (z : Point) : Has f (shift z w) := by
  obtain ⟨x,a,b,e⟩ := h
  refine ⟨z+x,shift z a,shift z b,?_⟩
  rw [← e]
  simp [shift,slot,List.map_map,Function.comp_def,add_assoc]

theorem Has.unshifted {f : Bool} {w : Path} {z : Point} (h : Has f (shift z w)) : Has f w :=
  by simpa using h.shifted (-z)

def Fit (r v : Path) :=
  r.IsChain Adj ∧ (r ++ v).Nodup ∧ v.IsChain Adj ∧ v ≠ [] ∧
  (∀ x ∈ r.head?, ∀ y ∈ v.head?, Adj x y) ∧
  (∀ x ∈ v.getLast?, ∀ y ∈ r.getLast?, Adj x y) ∧
  (∀ z ∈ r ++ v, z ∈ box) ∧ r.length + v.length ≤ 96

set_option maxRecDepth 4096 in
theorem fit_across (f : Bool) : Fit border (across f) := by
  unfold Fit
  cases f <;> decide +kernel

set_option maxRecDepth 4096 in
theorem fit_around (f : Bool) : Fit border.reverse (around f) := by
  unfold Fit
  cases f <;> decide +kernel

end MarbleWalk.Patterns
