import Conjectures.EightCycleRecorded

namespace EightCycle.Net
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
open Base Shifts Copies
variable {Z I O : Type*} {N A Q : ℕ}
variable [Field F] [AddCommGroup M] [Module F M] [Fintype M]
  (P : Net C Z F M I O K D R) {z r₀ : Z} {i j h h' : C} {x y w : M × M} {u v : I}
  {a a' d d' e e' s s' : Node Z M O} {c : K} {H : SimpleGraph (Node Z M O)}

variable {P} [Fintype C]

theorem overlap (hle : H ≤ P.graph c) (ho : Ordinary H) (hc : P.B.Center Node.root H z)
    (hm : many (P.turns H z) R) (hw : P.MainTag H z w)
    (hu : P.Used H z w i u) (hv : P.Used H z w j v) (hne : i ≠ j) :
    ∃ x y, x ≠ y ∧ P.rel u x ∧ P.rel v x ∧ P.rel u y ∧ P.rel v y := by
  obtain ⟨h,a,d,ha,hd,ht⟩ := hu
  obtain ⟨h',a',e,ha',he,ht'⟩ := hv
  obtain ⟨s,s',hs,hs',hn,_⟩ := meet hle ho hc hm ha ha' hne hd he
  have hw₁ := hs.unique hle ha ha' hne hd he hw
  have hw₂ := hs'.unique hle ha ha' hne hd he hw
  have hh := hs.common hle hw₁ ht ht'
  exact ⟨s.copy,s'.copy,fun h => hn (Node.eq (hs.1.trans hs'.1.symm)
    (hw₁.trans hw₂.symm) h),hh.1,hh.2,hs'.common hle hw₂ ht ht'⟩

variable [Fintype I]

def both (P : Net C Z F M I O K D R) (H : SimpleGraph (Node Z M O)) (z : Z) (w : M × M) :=
  event fun u => ∃ i j, i ≠ j ∧ P.Used H z w i u ∧ P.Used H z w j u

def occurrences (P : Net C Z F M I O K D R) (H : SimpleGraph (Node Z M O)) (z : Z) (w : M × M) :=
  event fun e : C × I => P.Used H z w e.1 e.2

theorem in_occurrences {p : C × I} : p ∈ P.occurrences H z w ↔ P.Used H z w p.1 p.2 := mem_event

theorem twice (hle : H ≤ P.graph c) (ho : Ordinary H) (hc : P.B.Center Node.root H z)
    (hm : many (P.turns H z) R) (hw : P.MainTag H z w) : Twice P.rel (P.both H z w) := by
  intro u hu v hv _
  obtain ⟨i,_,_,hi,_⟩ := mem_event.mp hu
  obtain ⟨j,k,hne,hj,hk⟩ := mem_event.mp hv
  by_cases h : i = j
  · subst j
    exact overlap hle ho hc hm hw hi hk hne
  · exact overlap hle ho hc hm hw hi hj h

theorem occurrence_bound (P : Net C Z F M I O K D R) (H : SimpleGraph (Node Z M O))
    (z : Z) (w : M × M) : #(P.occurrences H z w) ≤
    Fintype.card I + Fintype.card C * #(P.both H z w) := by
  let Q := fun e : C × I => e.2 ∉ P.both H z w
  rw [← card_filter_add_card_filter_not Q]
  apply Nat.add_le_add
  · refine pack_univ Prod.snd ?_
    intro x hx y hy he
    obtain ⟨hx,hxn⟩ := mem_filter.mp hx
    obtain ⟨hy,_⟩ := mem_filter.mp hy
    apply Prod.ext _ he
    by_contra hn
    apply hxn
    have hu : P.Used H z w y.1 y.2 := in_occurrences.mp hy
    rw [← he] at hu
    exact mem_event.mpr ⟨x.1,y.1,hn,in_occurrences.mp hx,hu⟩
  · rw [← card_univ,← card_product]
    exact card_le_card fun _ he => mem_product.mpr ⟨mem_univ _,not_not.mp (mem_filter.mp he).2⟩

end
end EightCycle.Net
