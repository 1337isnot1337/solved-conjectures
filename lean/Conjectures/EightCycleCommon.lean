import Conjectures.EightCycleJoint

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

def MainTag (H : SimpleGraph (Node Z M O)) (z : Z) (w : M × M) :=
  ∀ ⦃i h a d⦄, P.endAt H z i h a → H.Adj a d → P.S.proj i w = P.S.proj i d.tag

variable {P}

theorem Joint.unique (hs : P.Joint z H i j d e s) (hle : H ≤ P.graph c)
    (ha : P.endAt H z i h a) (ha' : P.endAt H z j h' a') (hne : i ≠ j)
    (hd : H.Adj a d) (he : H.Adj a' e) (hw : P.MainTag H z w) : s.tag = w := by
  obtain ⟨h₁,h₂⟩ := hs.lines hle
  exact System.recover hne ((System.across h₁).trans (hw ha hd).symm)
    ((System.across h₂).trans (hw ha' he).symm)

variable [Fintype C]

theorem pick_leaf (hi : arm (P.turns H z) i) : ∃ h a d, P.endAt H z i h a ∧ H.Adj a d := by
  obtain ⟨h,hh⟩ := hi
  obtain ⟨a,ha⟩ := mem_turns.mp hh
  obtain ⟨d,hd⟩ := ha.1
  exact ⟨h,a,d,ha,hd⟩

theorem main_tag (hle : H ≤ P.graph c) (ho : Ordinary H)
    (hc : P.B.Center Node.root H z) (hm : many (P.turns H z) R) :
    ∃ w, P.MainTag H z w := by
  have hv (i : C) : ∃ v, ∀ d, P.level H z i d → P.S.proj i d.tag = v := by
    by_cases ht : ∃ d, P.level H z i d
    · obtain ⟨d,hd⟩ := ht
      exact ⟨_,fun _ hd' => hd'.const hd hle ho hm⟩
    · exact ⟨0,fun d hd => (ht ⟨d,hd⟩).elim⟩
  let f := fun i => (hv i).choose
  have hf {i h : C} {a d : Node Z M O} (ha : P.endAt H z i h a) (hd : H.Adj a d) :
      P.S.proj i d.tag = f i :=
    (hv i).choose_spec d (ha.level_of hle hc hd)
  have hm' : ∀ i, arm (P.turns H z) i → ∃ y, ∀ j, arm (P.turns H z) j →
      f j - P.S.proj j y ∈ P.S.U i := by
    intro i hi
    obtain ⟨h,a,d,ha,hd⟩ := pick_leaf hi
    refine ⟨d.tag,?_⟩
    intro j hj
    by_cases hn : i = j
    · subst j
      rw [hf ha hd,sub_self]
      exact (P.S.U i).zero_mem
    obtain ⟨h',a',e,ha',he⟩ := pick_leaf hj
    obtain ⟨s,_,hs,_⟩ := meet hle ho hc hm ha ha' hn hd he
    obtain ⟨h₁,h₂⟩ := hs.lines hle
    rw [← hf ha' he,← System.across h₂]
    exact System.projected h₁ j
  obtain ⟨w,hw⟩ := System.common_center hm f hm'
  exact ⟨w,fun _ _ _ _ ha hd =>
    (hw _ ⟨_,mem_turns.mpr ⟨_,ha⟩⟩).trans (hf ha hd).symm⟩

end
end EightCycle.Net
