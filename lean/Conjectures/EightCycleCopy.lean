import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Conjectures.EightCyclePartition
import Conjectures.EightCycleBipartite

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X Y : Type} {G : SimpleGraph X} {H : SimpleGraph Y} {i j k l n m h : ℕ}

namespace Repeat

abbrev Site (X : Type) (k l : ℕ) := (Fin k × X) ⊕ Fin l

def entry (l : ℕ) (i : Fin k) (x : X) : Site X k l := .inl (i,x)

def tag : Site X k l → Option (Fin k)
  | .inl p => some p.1
  | .inr _ => none

def read [Nonempty X] : Site X k l → X
  | .inl p => p.2
  | .inr _ => Classical.choice inferInstance

def bank (G : SimpleGraph X) (k l : ℕ) : SimpleGraph (Site X k l) where
  Adj u v := ∃ i : Fin k, ∃ x y, G.Adj x y ∧ u = entry l i x ∧ v = entry l i y
  symm := ⟨by
    rintro u v ⟨i,x,y,h,rfl,rfl⟩
    exact ⟨i,y,x,h.symm,rfl,rfl⟩⟩
  loopless := ⟨by
    rintro u ⟨i,x,y,h,rfl,eq⟩
    exact h.ne (by simpa [entry] using eq)⟩

theorem at_entry {i : Fin k} {x y : X} :
    (bank G k l).Adj (entry l i x) (entry l i y) ↔ G.Adj x y := by
  constructor
  · rintro ⟨j,a,b,h,u,v⟩
    have ax : x = a := (Prod.mk.inj (Sum.inl.inj u)).2
    have by' : y = b := (Prod.mk.inj (Sum.inl.inj v)).2
    rwa [ax,by']
  · exact fun h => ⟨i,x,y,h,rfl,rfl⟩

theorem color [Fintype X] (B : Bipartite G) (k l : ℕ) : Bipartite (bank G k l) := by
  obtain ⟨A,D,hd,good⟩ := B
  let C (S : Finset X) := univ.filter fun z : Site X k l => ∃ i x, z = entry l i x ∧ x ∈ S
  have char {S : Finset X} {z : Site X k l} :
      z ∈ C S ↔ ∃ i x, z = entry l i x ∧ x ∈ S :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have mem {S : Finset X} {i : Fin k} {x : X} :
      entry l i x ∈ C S ↔ x ∈ S := by rw [char]; simp [entry]
  refine ⟨C A,C D,?_,?_⟩
  · apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨i,x,rfl,hx⟩ := char.mp hu
    exact disjoint_left.mp hd hx (mem.mp hv)
  · rintro u v ⟨i,x,y,h,rfl,rfl⟩
    simpa only [mem] using good h

variable {J : SimpleGraph (Site X k l)}

theorem one_copy [Nonempty X] (hle : J ≤ bank G k l) (o : Ordinary J)
    {u : Site X k l} (hu : live J u) :
    ∃ i : Fin k, ∀ v, live J v → entry l i (read v) = v := by
  obtain ⟨v,hv⟩ := hu
  obtain ⟨i,x,y,_,rfl,rfl⟩ := hle hv
  have same : ∀ ⦃z w⦄, J.Adj z w → tag z = tag w := by
    intro z w he
    obtain ⟨_,_,_,_,rfl,rfl⟩ := hle he
    rfl
  refine ⟨i,?_⟩
  intro z hz
  have e : tag z = some i := live_tag tag same o hz ⟨_,hv⟩
  rcases z with ⟨j,u⟩|w
  · have : j = i := Option.some.inj e
    subst j
    rfl
  · contradiction

end Repeat

end
end EightCycle
