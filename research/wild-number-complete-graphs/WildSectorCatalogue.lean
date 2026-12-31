import WildSectorData5
import WildSectorData10
import WildSectorData15
import WildSectorData20
import WildSectorData25
import WildSectorData30
import WildSectorBasis
import WildSectorOrigins
import WildSectorChange

/-!
# Recognizing a schedule

The second search uses the first row as reference. A successful
leaf carries a 15-bit hint naming a catalogue entry, a permutation
of teams, a multiplier and a centre, in radix (30,6,10,11).
Each of its eleven transformed origins must actually appear in
that catalogue entry.
-/

namespace WildExchange.Sectors.Rows
open Finset WildFour Cyclic Pairs

abbrev Case := Fin 30

def entries (i : Case) : List Vector3 :=
  [V1,V2,V3,V4,V5,V6,V7,V8,V9,V10,
   V11,V12,V13,V14,V15,V16,V17,V18,V19,V20,
   V21,V22,V23,V24,V25,V26,V27,V28,V29,V30][i.val]?.getD []

private theorem catalogue (i : Case) : ∃ R, Works R (entries i) := by
  fin_cases i
  · exact ⟨R1,works1⟩
  · exact ⟨R2,works2⟩
  · exact ⟨R3,works3⟩
  · exact ⟨R4,works4⟩
  · exact ⟨R5,works5⟩
  · exact ⟨R6,works6⟩
  · exact ⟨R7,works7⟩
  · exact ⟨R8,works8⟩
  · exact ⟨R9,works9⟩
  · exact ⟨R10,works10⟩
  · exact ⟨R11,works11⟩
  · exact ⟨R12,works12⟩
  · exact ⟨R13,works13⟩
  · exact ⟨R14,works14⟩
  · exact ⟨R15,works15⟩
  · exact ⟨R16,works16⟩
  · exact ⟨R17,works17⟩
  · exact ⟨R18,works18⟩
  · exact ⟨R19,works19⟩
  · exact ⟨R20,works20⟩
  · exact ⟨R21,works21⟩
  · exact ⟨R22,works22⟩
  · exact ⟨R23,works23⟩
  · exact ⟨R24,works24⟩
  · exact ⟨R25,works25⟩
  · exact ⟨R26,works26⟩
  · exact ⟨R27,works27⟩
  · exact ⟨R28,works28⟩
  · exact ⟨R29,works29⟩
  · exact ⟨R30,works30⟩

private def entryNo (n : ℕ) : Case := ⟨(n/660)%30,Nat.mod_lt _ (by decide)⟩

private def action (b c : Row) (w : ℕ) : Choice :=
  let a := point b c (centre w)
  let h : Layer := ⟨(w/110)%3,Nat.mod_lt _ (by decide)⟩
  let back := decide ((w/110)%6 ≥ 3)
  (back,h,factor w,tab fun k => get a (sign back (k+h)))

def secondTest (j : Idx) (c : Row) (w : ℕ) : Bool :=
  (List.finRange 11).all fun t =>
    decide (site (action (rep j) c w) (point (rep j) c t) ∈ entries (entryNo w))

def Covered (j : Idx) := ∀ c, Legal (rep j) c → ∃ w, secondTest j c w = true

theorem certified {j : Idx} (z : Block → ℕ)
    (h : ∀ k, run (rep j) 15 (secondTest j) k (z k) ≠ 0) : Covered j :=
  fun _ ok => sound ok _ _ z h

theorem last {C : Type*} [Fintype C] {j : Idx} {c : Row}
    (ok : Covered j) (legal : Legal (rep j) c) :
    Good C (origins (rep j) c) := by
  obtain ⟨w,h⟩ := ok c legal
  obtain ⟨r,a⟩ := catalogue (entryNo w)
  apply inherit_good (action (rep j) c w) (good_list a)
  rintro _ ⟨t,rfl⟩
  have e := List.all_eq_true.mp h t (List.mem_finRange _)
  simp only [decide_eq_true_eq] at e
  exact e

end WildExchange.Sectors.Rows
