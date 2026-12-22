import Conjectures.MubayiInternal
import Conjectures.MubayiCross

/-! All blocks share exactly one apex. Their lifted edge sets are disjoint
from each other and from the triples connecting two different blocks. -/

namespace LiuMubayiNonjump.Canopy

open scoped Classical
open Finset
noncomputable section

variable {I : Type} (B : I → Block)

def place (i : I) : Option (B i).V ↪ Peak B where
  toFun := fun x => x.map (fun y => ⟨i,y⟩)
  inj' := by
    rintro (_|x) (_|y) <;> simp

def layer (i : I) := (internal (B i)).map (liftE (place B i))

theorem layer_uniform (i : I) : Unif3 (layer B i) :=
  Unif3_map _ (internal_uniform (B i))

private theorem layer_index {i : I} {e : Finset (Peak B)} {v : Body B}
    (he : e ∈ layer B i) (hv : some v ∈ e) : v.1 = i := by
  obtain ⟨f, _, rfl⟩ := mem_map.mp he
  obtain ⟨u, _, eq⟩ := mem_map.mp hv
  cases u with
  | none => contradiction
  | some y =>
    change some (⟨i,y⟩ : Body B) = some v at eq
    exact congrArg Sigma.fst (Option.some.inj eq.symm)

variable [Fintype I]

theorem layers_disjoint : ((univ : Finset I) : Set I).PairwiseDisjoint (layer B) := by
  intro i _ j _ neq
  apply disjoint_left.mpr
  intro e hi hj
  have ex : ∃ v, some v ∈ e := by
    by_contra hn
    have sub : e ⊆ {none} := by
      rintro (_|v) hv
      · simp
      · exact (hn ⟨v,hv⟩).elim
    have := card_le_card sub
    rw [layer_uniform B i e hi, card_singleton] at this
    omega
  obtain ⟨v,hv⟩ := ex
  exact neq ((layer_index B hi hv).symm.trans (layer_index B hj hv))

theorem across_disjoint : Disjoint (across B) (univ.biUnion (layer B)) := by
  rw [disjoint_left]
  intro e a b
  obtain ⟨p,hp,rfl⟩ := mem_image.mp a
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp b
  exact crossing_ne hp ((layer_index B hi (by simp : some p.1 ∈ _)).trans
    (layer_index B hi (by simp : some p.2 ∈ _)).symm)

def cone : Rooted where
  V := Peak B
  ft := inferInstance
  de := inferInstance
  top := none
  edges := across B ∪ univ.biUnion (layer B)
  uniform := Unif3_union (across_uniform B) (by
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact layer_uniform B i e hi)

end

end LiuMubayiNonjump.Canopy
