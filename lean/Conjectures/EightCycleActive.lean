import Conjectures.EightCycleNet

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

def level (H : SimpleGraph (Node Z M O)) (z : Z) (i : C) (d : Node Z M O) :=
  live H d ∧ d.root = P.B.step i z

def endAt (H : SimpleGraph (Node Z M O)) (z : Z) (i h : C) (a : Node Z M O) :=
  live H a ∧ P.B.leaf z i h a.root

def turns [Fintype C] (H : SimpleGraph (Node Z M O)) (z : Z) :=
  event fun p : C × C => ∃ a, P.endAt H z p.1 p.2 a

variable {P}

theorem endAt.level_of (ha : P.endAt H z i h a) (hle : H ≤ P.graph c)
    (hc : P.B.Center Node.root H z) (had : H.Adj a d) : P.level H z i d :=
  ⟨⟨_,had.symm⟩,((projections hle).parent hc ha.2 had).2⟩

theorem endAt.distant (ha : P.endAt H z i h a) (hb : P.endAt H z j h' a')
    (hne : i ≠ j) (hle : H ≤ P.graph c) : ¬ Close H a a' :=
  (projections hle).far ha.2 hb.2 hne

theorem to_end (hle : H ≤ P.graph c) (ho : Ordinary H)
    (hd : P.level H z i d) (ha : P.endAt H z j h a) (hne : i ≠ j) :
    P.S.route i j h d.tag a.tag := by
  have he : P.B.step h (P.B.step j (P.B.step i d.root)) = a.root := by
    rw [hd.2,P.B.turn,ha.2.2]
  obtain ⟨e,e',h₁,h₂,h₃,hi,hj,hh⟩ := (projections hle).three ho hd.1 ha.1 hne ha.2.1 he
  exact ⟨_,_,within hle h₁ hi,within hle h₂ hj,within hle h₃ hh⟩

variable [Fintype C]

theorem mem_turns : (i,h) ∈ P.turns H z ↔ ∃ a, P.endAt H z i h a := mem_event

theorem level.const (hd : P.level H z i d) (hd' : P.level H z i d')
    (hle : H ≤ P.graph c) (ho : Ordinary H) (hm : many (P.turns H z) R) :
    P.S.proj i d.tag = P.S.proj i d'.tag := by
  refine System.common_projection hm ?_
  intro j h ht hne
  obtain ⟨a,ha⟩ := mem_turns.mp ht
  exact ⟨a.tag,to_end hle ho hd ha hne,to_end hle ho hd' ha hne⟩

theorem same_tag (hle : H ≤ P.graph c) (ho : Ordinary H) (hc : P.B.Center Node.root H z)
    (hm : many (P.turns H z) R) (ha : P.endAt H z i h a)
    (had : H.Adj a d) (had' : H.Adj a d') : d.tag = d'.tag := by
  have hp := projections hle
  have hu := within hle had (hp.parent hc ha.2 had).1
  have hv := within hle had' (hp.parent hc ha.2 had').1
  exact System.pin ha.2.1
    ((ha.level_of hle hc had).const (ha.level_of hle hc had') hle ho hm)
    (System.chain (System.reverse hu) hv)

end
end EightCycle.Net
