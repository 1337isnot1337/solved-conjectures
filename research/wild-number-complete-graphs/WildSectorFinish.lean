import WildSectorCover9
import WildSectorCover19
import WildSectorCover29
import WildSectorCover39
import WildSectorCover45
import WildSectorCover50
import WildSectorReindex
import WildSectorRecover
import WildSectorRequired
import WildRepairDistance
import WildExchangeSharp

/-! # Winning pairs of exchanges for all compatible schedules -/

namespace WildExchange.Sectors.Rows
open Cyclic WildFour Finset

private theorem all_references (j : Idx) : Covered j := by
  fin_cases j
  · exact covered0
  · exact covered1
  · exact covered2
  · exact covered3
  · exact covered4
  · exact covered5
  · exact covered6
  · exact covered7
  · exact covered8
  · exact covered9
  · exact covered10
  · exact covered11
  · exact covered12
  · exact covered13
  · exact covered14
  · exact covered15
  · exact covered16
  · exact covered17
  · exact covered18
  · exact covered19
  · exact covered20
  · exact covered21
  · exact covered22
  · exact covered23
  · exact covered24
  · exact covered25
  · exact covered26
  · exact covered27
  · exact covered28
  · exact covered29
  · exact covered30
  · exact covered31
  · exact covered32
  · exact covered33
  · exact covered34
  · exact covered35
  · exact covered36
  · exact covered37
  · exact covered38
  · exact covered39
  · exact covered40
  · exact covered41
  · exact covered42
  · exact covered43
  · exact covered44
  · exact covered45
  · exact covered46
  · exact covered47
  · exact covered48
  · exact covered49
  · exact covered50

variable {C : Type*} [Fintype C] {b c : Row} (h : Compatible b c)

include h in
theorem schedules : Good C (origins b c) := sufficient all_references h

open scoped Classical in
def Conclusion (F : Factorization Point C) :=
    (∃ P : Line, P none = none ∧ bad F P = ∅ ∧
      ∃ L : Finset Line, 100 ≤ (L.image Double.together).card ∧
        ∀ Q ∈ L, Double.square F P Q) ∧
    (∃ L : Finset Line, 100 ≤ (L.image Double.together).card ∧
      ∀ Q ∈ L, Q none = none ∧ bad F Q ≠ ∅ ∧ ¬ Double.immediate F Q ∧
        ∃ u v, Double.separated u v ∧ bad F (change (change Q u) v) = ∅ ∧
          change (change Q u) v = change (change Q v) u) ∧
    HasWildNumber F.colour 22 ∧
    HasWildNumber (fun x y => F.colour (some x) (some y)) 22

private theorem agree {L : Finset Line} {d e : DecidableEq (Point → Point → Prop)}
    (h : 100 ≤ (@image _ _ d Double.together L).card) :
    100 ≤ (@image _ _ e Double.together L).card := by
  rwa [Subsingleton.elim e d]

include h in
theorem finish (F : Factorization Point C) (nc : Fintype.card C = 33)
    (uses : ∀ p, ∃ i f, F.mate p = column (point b c i) f) :
    Conclusion F := by
  have ok (p) : ∃ v ∈ origins b c, ∃ f, F.mate p = column v f := by
    obtain ⟨i,f,e⟩ := uses p
    exact ⟨_,⟨i,rfl⟩,f,e⟩
  obtain ⟨P,root,won⟩ := schedules h F nc ok
  obtain ⟨L,ln,all⟩ := Double.one_hundred F P won
  obtain ⟨M,mn,more⟩ := Double.at_distance_two F P won
  refine ⟨⟨P,root,won,L,agree ln,all⟩,⟨M,agree mn,?_⟩,
    sharp_both (U := Port) F (Equiv.refl Point) (by simp [Port,Block]) nc P root won⟩
  intro Q hQ
  obtain ⟨r,z⟩ := (more Q hQ).1
  exact ⟨r.trans root,z⟩

theorem eleven (F : Factorization Point C) (nc : Fintype.card C = 33)
    (v : Block → Pairs.Vector3) (uses : ∀ p, ∃ i f, F.mate p = column (v i) f) :
    Conclusion F := by
  obtain ⟨b,c,ok,maps⟩ := necessary F v uses
  exact finish ok F nc maps

theorem every_plan (g : Plan) : Conclusion (palette h g) :=
  finish h _ (by simp [Port,Block]) fun p => ⟨p.1,select g p,rfl⟩

end WildExchange.Sectors.Rows
