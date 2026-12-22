import Conjectures.MubayiRoot

/-! An internal 3-graph together with its contribution to the apex link. -/

namespace LiuMubayiNonjump.Canopy

open Finset

structure Block extends Rooted where
  link : Finset (Finset V)
  pair : ∀ e ∈ link, e.card = 2

/-- The two parts of the tree consist of its root and all other vertices. -/
def treeBlock (R : Rooted) : Block where
  toRooted := R
  link := (univ.erase R.top).image fun v => {R.top, v}
  pair := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact card_pair (mem_erase.mp hv).1.symm

def triple : Block where
  V := Fin 3
  ft := inferInstance
  de := inferInstance
  top := 0
  edges := {univ}
  uniform := by intro e he; simp at he; simp [he]
  link := {{0,1}, {0,2}, {1,2}}
  pair := by decide

def single : Block where
  V := Unit
  ft := inferInstance
  de := inferInstance
  top := ()
  edges := ∅
  uniform := by simp [Unif3]
  link := ∅
  pair := by simp

end LiuMubayiNonjump.Canopy
