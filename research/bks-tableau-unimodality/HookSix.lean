import HookSixSign
import HookFive

/-!
# Classification with at most six cells outside a row or column

Each case specifies the remaining hooks, six numerator shifts,
the smallest admissible leading row, and its exceptional lengths.
The two finite certificates in each case check the base range and
the final few differences near the middle.
-/

namespace HookAudit.Six
open Sporadic Cells

def p6 : Case := ⟨⟨b6,-5,2,3,4,5,6⟩,6,[6,8,10,12,14,16,18,20,22]⟩

private theorem base6 : base p6 := by decide +kernel
private theorem tip6 : tip p6.t := by decide +kernel

private theorem ready6 : Ready p6 :=
  ⟨certified6,by decide,base6,tip6⟩

def p51 : Case := ⟨⟨b51,-4,1,3,4,5,6⟩,5,[]⟩

private theorem base51 : base p51 := by decide +kernel
private theorem tip51 : tip p51.t := by decide +kernel

private theorem ready51 : Ready p51 :=
  ⟨certified51,by decide,base51,tip51⟩

def p42 : Case := ⟨⟨b42,-3,0,3,4,5,6⟩,4,[4]⟩

private theorem base42 : base p42 := by decide +kernel
private theorem tip42 : tip p42.t := by decide +kernel

private theorem ready42 : Ready p42 :=
  ⟨certified42,by decide,base42,tip42⟩

def p411 : Case := ⟨⟨b411,-3,1,2,4,5,6⟩,4,[4]⟩

private theorem base411 : base p411 := by decide +kernel
private theorem tip411 : tip p411.t := by decide +kernel

private theorem ready411 : Ready p411 :=
  ⟨certified411,by decide,base411,tip411⟩

def p33 : Case := ⟨⟨b33,-2,-1,3,4,5,6⟩,3,[3,5,7]⟩

private theorem base33 : base p33 := by decide +kernel
private theorem tip33 : tip p33.t := by decide +kernel

private theorem ready33 : Ready p33 :=
  ⟨certified33,by decide,base33,tip33⟩

def p321 : Case := ⟨⟨b321,-2,0,2,4,5,6⟩,3,[]⟩

private theorem base321 : base p321 := by decide +kernel
private theorem tip321 : tip p321.t := by decide +kernel

private theorem ready321 : Ready p321 :=
  ⟨certified321,by decide,base321,tip321⟩

def p3111 : Case := ⟨⟨b411,-2,1,2,3,5,6⟩,3,[]⟩

private theorem base3111 : base p3111 := by decide +kernel
private theorem tip3111 : tip p3111.t := by decide +kernel

private theorem ready3111 : Ready p3111 :=
  ⟨certified411,by decide,base3111,tip3111⟩

def p222 : Case := ⟨⟨b33,-1,0,1,4,5,6⟩,2,[2,4]⟩

private theorem base222 : base p222 := by decide +kernel
private theorem tip222 : tip p222.t := by decide +kernel

private theorem ready222 : Ready p222 :=
  ⟨certified33,by decide,base222,tip222⟩

def p2211 : Case := ⟨⟨b42,-1,0,2,3,5,6⟩,2,[]⟩

private theorem base2211 : base p2211 := by decide +kernel
private theorem tip2211 : tip p2211.t := by decide +kernel

private theorem ready2211 : Ready p2211 :=
  ⟨certified42,by decide,base2211,tip2211⟩

def p21111 : Case := ⟨⟨b51,-1,1,2,3,4,6⟩,2,[2,4,6]⟩

private theorem base21111 : base p21111 := by decide +kernel
private theorem tip21111 : tip p21111.t := by decide +kernel

private theorem ready21111 : Ready p21111 :=
  ⟨certified51,by decide,base21111,tip21111⟩

def p111111 : Case := ⟨⟨b6,0,1,2,3,4,5⟩,1,[]⟩

private theorem base111111 : base p111111 := by decide +kernel
private theorem tip111111 : tip p111111.t := by decide +kernel

private theorem ready111111 : Ready p111111 :=
  ⟨certified6,by decide,base111111,tip111111⟩

private theorem up6 (L : ℕ) (lo : 6 ≤ L) (pass : L ∉ [6,8,10,12,14,16,18,20,22]) :
    Unimodal (limit [L,6]) (distribution (diagram [L,6])) := by
  have eq := Thin.pad_nil [L,6] 5
  rw [← eq]
  change Unimodal (limit [L,6,0,0,0,0,0]) (distribution (diagram [L,6,0,0,0,0,0]))
  refine Formula.pass (D := 6*L-6) (N := [L-5,L+2,L+3,L+4,L+5,L+6]) (H := 1::b6.H)
    (by simp; omega) (by decide) ?_ (by decide +kernel) (by simp; omega)
    (by simp [b6]; omega)
    (increasing ready6 L (L-5) (L+2) (L+3) (L+4) (L+5) (L+6) _ lo pass
      (by simp [agrees,p6]; omega) rfl (by simp [p6,b6]; omega)
      (by simp [p6,Curve.s,b6]; omega) (by omega) (by omega))
  change [L+1-6,L+2-0,L+3-0,L+4-0,L+5-0,L+6-0] = _
  simp

private theorem up51 (L : ℕ) (lo : 5 ≤ L) (pass : L ∉ []) :
    Unimodal (limit [L,5,1]) (distribution (diagram [L,5,1])) := by
  have eq := Thin.pad_nil [L,5,1] 4
  rw [← eq]
  change Unimodal (limit [L,5,1,0,0,0,0]) (distribution (diagram [L,5,1,0,0,0,0]))
  refine Formula.pass (D := 6*L-2) (N := [L-4,L+1,L+3,L+4,L+5,L+6]) (H := 1::b51.H)
    (by simp; omega) (by decide) ?_ (by decide +kernel) (by simp; omega)
    (by simp [b51]; omega)
    (increasing ready51 L (L-4) (L+1) (L+3) (L+4) (L+5) (L+6) _ lo pass
      (by simp [agrees,p51]; omega) rfl (by simp [p51,b51]; omega)
      (by simp [p51,Curve.s,b51]; omega) (by omega) (by omega))
  change [L+1-5,L+2-1,L+3-0,L+4-0,L+5-0,L+6-0] = _
  simp

private theorem up42 (L : ℕ) (lo : 4 ≤ L) (pass : L ∉ [4]) :
    Unimodal (limit [L,4,2]) (distribution (diagram [L,4,2])) := by
  have eq := Thin.pad_nil [L,4,2] 4
  rw [← eq]
  change Unimodal (limit [L,4,2,0,0,0,0]) (distribution (diagram [L,4,2,0,0,0,0]))
  refine Formula.pass (D := 6*L) (N := [L-3,L,L+3,L+4,L+5,L+6]) (H := 1::b42.H)
    (by simp; omega) (by decide) ?_ (by decide +kernel) (by simp; omega)
    (by simp [b42]; omega)
    (increasing ready42 L (L-3) (L) (L+3) (L+4) (L+5) (L+6) _ lo pass
      (by simp [agrees,p42]; omega) rfl (by simp [p42,b42]; omega)
      (by simp [p42,Curve.s,b42]; omega) (by omega) (by omega))
  change [L+1-4,L+2-2,L+3-0,L+4-0,L+5-0,L+6-0] = _
  simp

private theorem up411 (L : ℕ) (lo : 4 ≤ L) (pass : L ∉ [4]) :
    Unimodal (limit [L,4,1,1]) (distribution (diagram [L,4,1,1])) := by
  have eq := Thin.pad_nil [L,4,1,1] 3
  rw [← eq]
  change Unimodal (limit [L,4,1,1,0,0,0]) (distribution (diagram [L,4,1,1,0,0,0]))
  refine Formula.pass (D := 6*L) (N := [L-3,L+1,L+2,L+4,L+5,L+6]) (H := 1::b411.H)
    (by simp; omega) (by decide) ?_ (by decide +kernel) (by simp; omega)
    (by simp [b411]; omega)
    (increasing ready411 L (L-3) (L+1) (L+2) (L+4) (L+5) (L+6) _ lo pass
      (by simp [agrees,p411]; omega) rfl (by simp [p411,b411]; omega)
      (by simp [p411,Curve.s,b411]; omega) (by omega) (by omega))
  change [L+1-4,L+2-1,L+3-1,L+4-0,L+5-0,L+6-0] = _
  simp

private theorem up33 (L : ℕ) (lo : 3 ≤ L) (pass : L ∉ [3,5,7]) :
    Unimodal (limit [L,3,3]) (distribution (diagram [L,3,3])) := by
  have eq := Thin.pad_nil [L,3,3] 4
  rw [← eq]
  change Unimodal (limit [L,3,3,0,0,0,0]) (distribution (diagram [L,3,3,0,0,0,0]))
  refine Formula.pass (D := 6*L) (N := [L-2,L-1,L+3,L+4,L+5,L+6]) (H := 1::b33.H)
    (by simp; omega) (by decide) ?_ (by decide +kernel) (by simp; omega)
    (by simp [b33]; omega)
    (increasing ready33 L (L-2) (L-1) (L+3) (L+4) (L+5) (L+6) _ lo pass
      (by simp [agrees,p33]; omega) rfl (by simp [p33,b33]; omega)
      (by simp [p33,Curve.s,b33]; omega) (by omega) (by omega))
  change [L+1-3,L+2-3,L+3-0,L+4-0,L+5-0,L+6-0] = _
  simp

private theorem up321 (L : ℕ) (lo : 3 ≤ L) (pass : L ∉ []) :
    Unimodal (limit [L,3,2,1]) (distribution (diagram [L,3,2,1])) := by
  have eq := Thin.pad_nil [L,3,2,1] 3
  rw [← eq]
  change Unimodal (limit [L,3,2,1,0,0,0]) (distribution (diagram [L,3,2,1,0,0,0]))
  refine Formula.pass (D := 6*L+1) (N := [L-2,L,L+2,L+4,L+5,L+6]) (H := 1::b321.H)
    (by simp; omega) (by decide) ?_ (by decide +kernel) (by simp; omega)
    (by simp [b321]; omega)
    (increasing ready321 L (L-2) (L) (L+2) (L+4) (L+5) (L+6) _ lo pass
      (by simp [agrees,p321]; omega) rfl (by simp [p321,b321]; omega)
      (by simp [p321,Curve.s,b321]; omega) (by omega) (by omega))
  change [L+1-3,L+2-2,L+3-1,L+4-0,L+5-0,L+6-0] = _
  simp

private theorem up3111 (L : ℕ) (lo : 3 ≤ L) (pass : L ∉ []) :
    Unimodal (limit [L,3,1,1,1]) (distribution (diagram [L,3,1,1,1])) := by
  have eq := Thin.pad_nil [L,3,1,1,1] 2
  rw [← eq]
  change Unimodal (limit [L,3,1,1,1,0,0]) (distribution (diagram [L,3,1,1,1,0,0]))
  refine Formula.pass (D := 6*L) (N := [L-2,L+1,L+2,L+3,L+5,L+6]) (H := 1::b411.H)
    (by simp; omega) (by decide) ?_ (by decide +kernel) (by simp; omega)
    (by simp [b411]; omega)
    (increasing ready3111 L (L-2) (L+1) (L+2) (L+3) (L+5) (L+6) _ lo pass
      (by simp [agrees,p3111]; omega) rfl (by simp [p3111,b411]; omega)
      (by simp [p3111,Curve.s,b411]; omega) (by omega) (by omega))
  change [L+1-3,L+2-1,L+3-1,L+4-1,L+5-0,L+6-0] = _
  simp

private theorem up222 (L : ℕ) (lo : 2 ≤ L) (pass : L ∉ [2,4]) :
    Unimodal (limit [L,2,2,2]) (distribution (diagram [L,2,2,2])) := by
  have eq := Thin.pad_nil [L,2,2,2] 3
  rw [← eq]
  change Unimodal (limit [L,2,2,2,0,0,0]) (distribution (diagram [L,2,2,2,0,0,0]))
  refine Formula.pass (D := 6*L) (N := [L-1,L,L+1,L+4,L+5,L+6]) (H := 1::b33.H)
    (by simp; omega) (by decide) ?_ (by decide +kernel) (by simp; omega)
    (by simp [b33]; omega)
    (increasing ready222 L (L-1) (L) (L+1) (L+4) (L+5) (L+6) _ lo pass
      (by simp [agrees,p222]; omega) rfl (by simp [p222,b33]; omega)
      (by simp [p222,Curve.s,b33]; omega) (by omega) (by omega))
  change [L+1-2,L+2-2,L+3-2,L+4-0,L+5-0,L+6-0] = _
  simp

private theorem up2211 (L : ℕ) (lo : 2 ≤ L) (pass : L ∉ []) :
    Unimodal (limit [L,2,2,1,1]) (distribution (diagram [L,2,2,1,1])) := by
  have eq := Thin.pad_nil [L,2,2,1,1] 2
  rw [← eq]
  change Unimodal (limit [L,2,2,1,1,0,0]) (distribution (diagram [L,2,2,1,1,0,0]))
  refine Formula.pass (D := 6*L) (N := [L-1,L,L+2,L+3,L+5,L+6]) (H := 1::b42.H)
    (by simp; omega) (by decide) ?_ (by decide +kernel) (by simp; omega)
    (by simp [b42]; omega)
    (increasing ready2211 L (L-1) (L) (L+2) (L+3) (L+5) (L+6) _ lo pass
      (by simp [agrees,p2211]; omega) rfl (by simp [p2211,b42]; omega)
      (by simp [p2211,Curve.s,b42]; omega) (by omega) (by omega))
  change [L+1-2,L+2-2,L+3-1,L+4-1,L+5-0,L+6-0] = _
  simp

private theorem up21111 (L : ℕ) (lo : 2 ≤ L) (pass : L ∉ [2,4,6]) :
    Unimodal (limit [L,2,1,1,1,1]) (distribution (diagram [L,2,1,1,1,1])) := by
  have eq := Thin.pad_nil [L,2,1,1,1,1] 1
  rw [← eq]
  change Unimodal (limit [L,2,1,1,1,1,0]) (distribution (diagram [L,2,1,1,1,1,0]))
  refine Formula.pass (D := 6*L-2) (N := [L-1,L+1,L+2,L+3,L+4,L+6]) (H := 1::b51.H)
    (by simp; omega) (by decide) ?_ (by decide +kernel) (by simp; omega)
    (by simp [b51]; omega)
    (increasing ready21111 L (L-1) (L+1) (L+2) (L+3) (L+4) (L+6) _ lo pass
      (by simp [agrees,p21111]; omega) rfl (by simp [p21111,b51]; omega)
      (by simp [p21111,Curve.s,b51]; omega) (by omega) (by omega))
  change [L+1-2,L+2-1,L+3-1,L+4-1,L+5-1,L+6-0] = _
  simp

private theorem up111111 (L : ℕ) (lo : 1 ≤ L) (pass : L ∉ []) :
    Unimodal (limit [L,1,1,1,1,1,1]) (distribution (diagram [L,1,1,1,1,1,1])) := by
  refine Formula.pass (D := 6*L-6) (N := [L,L+1,L+2,L+3,L+4,L+5]) (H := 1::b6.H)
    (by simp; omega) (by decide) ?_ (by decide +kernel) (by simp; omega)
    (by simp [b6]; omega)
    (increasing ready111111 L (L) (L+1) (L+2) (L+3) (L+4) (L+5) _ lo pass
      (by simp [agrees,p111111]) rfl (by simp [p111111,b6]; omega)
      (by simp [p111111,Curve.s,b6]; omega) (by omega) (by omega))
  change [L+1-1,L+2-1,L+3-1,L+4-1,L+5-1,L+6-1] = _
  simp

def listed (L : ℕ) (t : Shape) :=
  (t = [6] ∧ L ∈ [6,8,10,12,14,16,18,20,22]) ∨
  (t = [4,2] ∧ L ∈ [4]) ∨
  (t = [4,1,1] ∧ L ∈ [4]) ∨
  (t = [3,3] ∧ L ∈ [3,5,7]) ∨
  (t = [2,2,2] ∧ L ∈ [2,4]) ∨
  (t = [2,1,1,1,1] ∧ L ∈ [2,4,6])

private theorem cases6 (t : Shape) (eq : t.sum = 6) (pos : ∀ i ∈ t, 0 < i)
    (shape : t.Pairwise (· ≥ ·)) :
    t = [6] ∨ t = [5,1] ∨ t = [4,2] ∨ t = [4,1,1] ∨
    t = [3,3] ∨ t = [3,2,1] ∨ t = [3,1,1,1] ∨ t = [2,2,2] ∨
    t = [2,2,1,1] ∨ t = [2,1,1,1,1] ∨ t = [1,1,1,1,1,1] := by
  rcases t with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,_ | ⟨g,l⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at eq pos shape ⊢ <;> omega

private theorem exception (L : ℕ) (t : Shape) (h : listed L t) :
    ¬Unimodal (limit (L::t)) (distribution (diagram (L::t))) := by
  simp only [listed,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with ⟨rfl,rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl|rfl|rfl⟩ |
    ⟨rfl,rfl|rfl⟩ |
    ⟨rfl,rfl|rfl|rfl⟩ <;>
    first
    | exact Cells.exceptions.2.2 _ (by decide +kernel)
    | rw [Formula.check (by decide) (Limits.Range.small (by decide))]; decide +kernel

private theorem test (L : ℕ) (t : Shape) (eq : t.sum = 6) (pos : ∀ i ∈ t, 0 < i)
    (p : (L::t).Pairwise (· ≥ ·)) :
    Unimodal (limit (L::t)) (distribution (diagram (L::t))) ↔ ¬listed L t := by
  refine ⟨fun a b => exception L t b a,?_⟩
  intro h
  rcases cases6 t eq pos (List.pairwise_cons.mp p).2 with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact up6 L (by simp at p; omega) (by simpa [listed] using h)
  · exact up51 L (by simp at p; omega) (by simp)
  · exact up42 L (by simp at p; omega) (by simpa [listed] using h)
  · exact up411 L (by simp at p; omega) (by simpa [listed] using h)
  · exact up33 L (by simp at p; omega) (by simpa [listed] using h)
  · exact up321 L (by simp at p; omega) (by simp)
  · exact up3111 L (by simp at p; omega) (by simp)
  · exact up222 L (by simp at p; omega) (by simpa [listed] using h)
  · exact up2211 L (by simp at p; omega) (by simp)
  · exact up21111 L (by simp at p; omega) (by simpa [listed] using h)
  · exact up111111 L (by simp at p; omega) (by simp)

/-- Both directions of the classification, in every size, with up to
six cells outside a row or column. The hypotheses do not require
the leading row to be longer than the first column. -/
theorem classification (L : ℕ) (lo : 1 ≤ L) (t : Shape) (small : t.sum ≤ 6)
    (pos : ∀ i ∈ t, 0 < i) (shape : (L::t).Pairwise (· ≥ ·)) :
    (Unimodal (limit (L :: t)) (distribution (diagram (L :: t))) ↔
      ¬((Thin.listedTail L t ∨ Five.listed L t) ∨ listed L t)) ∧
    (Unimodal (limit (L :: t)) (distribution (transposed (diagram (L :: t)))) ↔
      ¬((Thin.listedTail L t ∨ Five.listed L t) ∨ listed L t)) := by
  rw [Thin.mirror _ shape,and_self]
  by_cases few : t.sum ≤ 5
  · have h : ¬listed L t := by
      rintro (⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩) <;> simp at few
    rw [or_iff_left h]
    exact (Five.classification L lo t few pos shape).1
  have h : ¬(Thin.listedTail L t ∨ Five.listed L t) := by
    rintro ((⟨_,rfl⟩|⟨rfl,_⟩|⟨_,rfl|rfl|rfl⟩)|(⟨rfl,_⟩|⟨_,rfl|rfl⟩)) <;> simp at few
  rw [or_iff_right h]
  exact test L t (by omega) pos shape

end HookAudit.Six
