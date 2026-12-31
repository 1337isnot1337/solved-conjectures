import HookFiveSign
import HookThin

/-!
# BKS 8.1 with at most five cells outside the first row or column

The small cases use the sign check. The uniform result for the
seven tails of size five uses the cubic bounds and exact signs.
-/

namespace HookAudit.Five
open Sporadic Cells

def p5 : Case := ⟨⟨b5,-6,0,1,2,3⟩,5,[5,7,11,15]⟩

private theorem base5 : base p5 := by decide +kernel
private theorem tip5 : tip p5.t := by decide +kernel

private theorem ready5 : Ready p5 :=
  ⟨certified5,by decide,base5,tip5⟩

def p41 : Case := ⟨⟨b41,-5,-1,1,2,3⟩,4,[]⟩

private theorem base41 : base p41 := by decide +kernel
private theorem tip41 : tip p41.t := by decide +kernel

private theorem ready41 : Ready p41 :=
  ⟨certified41,by decide,base41,tip41⟩

def p32 : Case := ⟨⟨b32,-4,-2,1,2,3⟩,3,[3]⟩

private theorem base32 : base p32 := by decide +kernel
private theorem tip32 : tip p32.t := by decide +kernel

private theorem ready32 : Ready p32 :=
  ⟨certified32,by decide,base32,tip32⟩

def p311 : Case := ⟨⟨b311,-4,-1,0,2,3⟩,3,[3]⟩

private theorem base311 : base p311 := by decide +kernel
private theorem tip311 : tip p311.t := by decide +kernel

private theorem ready311 : Ready p311 :=
  ⟨certified311,by decide,base311,tip311⟩

def p221 : Case := ⟨⟨b32,-3,-2,0,2,3⟩,2,[]⟩

private theorem base221 : base p221 := by decide +kernel
private theorem tip221 : tip p221.t := by decide +kernel

private theorem ready221 : Ready p221 :=
  ⟨certified32,by decide,base221,tip221⟩

def p2111 : Case := ⟨⟨b41,-3,-1,0,1,3⟩,2,[]⟩

private theorem base2111 : base p2111 := by decide +kernel
private theorem tip2111 : tip p2111.t := by decide +kernel

private theorem ready2111 : Ready p2111 :=
  ⟨certified41,by decide,base2111,tip2111⟩

def p11111 : Case := ⟨⟨b5,-2,-1,0,1,2⟩,1,[]⟩

private theorem base11111 : base p11111 := by decide +kernel
private theorem tip11111 : tip p11111.t := by decide +kernel

private theorem ready11111 : Ready p11111 :=
  ⟨certified5,by decide,base11111,tip11111⟩

private theorem up5 (L : ℕ) (lo : 5 ≤ L) (pass : L ∉ [5,7,11,15]) :
    Unimodal (limit [L,5]) (distribution (diagram [L,5])) := by
  have eq := Thin.pad_nil [L,5] 4
  rw [← eq]
  change Unimodal (limit [L,5,0,0,0,0]) (distribution (diagram [L,5,0,0,0,0]))
  refine Formula.pass (D := 5*L-5) (N := [L-4,L+2,L+3,L+4,L+5]) (H := 1::b5.H)
    (by simp; omega) (by decide) ?_ (by decide +kernel) (by simp; omega)
    (by simp [b5]; omega)
    (increasing ready5 L (L-4) (L+2) (L+3) (L+4) (L+5) _ lo pass
      (by simp [agrees,p5]; omega) rfl (by simp [p5,b5]; omega)
      (by simp [p5,Curve.s,b5]; omega) (by omega))
  change [L+1-5,L+2-0,L+3-0,L+4-0,L+5-0] = _
  simp

private theorem up41 (L : ℕ) (lo : 4 ≤ L) (pass : L ∉ []) :
    Unimodal (limit [L,4,1]) (distribution (diagram [L,4,1])) := by
  have eq := Thin.pad_nil [L,4,1] 3
  rw [← eq]
  change Unimodal (limit [L,4,1,0,0,0]) (distribution (diagram [L,4,1,0,0,0]))
  refine Formula.pass (D := 5*L-2) (N := [L-3,L+1,L+3,L+4,L+5]) (H := 1::b41.H)
    (by simp; omega) (by decide) ?_ (by decide +kernel) (by simp; omega)
    (by simp [b41]; omega)
    (increasing ready41 L (L-3) (L+1) (L+3) (L+4) (L+5) _ lo pass
      (by simp [agrees,p41]; omega) rfl (by simp [p41,b41]; omega)
      (by simp [p41,Curve.s,b41]; omega) (by omega))
  change [L+1-4,L+2-1,L+3-0,L+4-0,L+5-0] = _
  simp

private theorem up32 (L : ℕ) (lo : 3 ≤ L) (pass : L ∉ [3]) :
    Unimodal (limit [L,3,2]) (distribution (diagram [L,3,2])) := by
  have eq := Thin.pad_nil [L,3,2] 3
  rw [← eq]
  change Unimodal (limit [L,3,2,0,0,0]) (distribution (diagram [L,3,2,0,0,0]))
  refine Formula.pass (D := 5*L-1) (N := [L-2,L,L+3,L+4,L+5]) (H := 1::b32.H)
    (by simp; omega) (by decide) ?_ (by decide +kernel) (by simp; omega)
    (by simp [b32]; omega)
    (increasing ready32 L (L-2) (L) (L+3) (L+4) (L+5) _ lo pass
      (by simp [agrees,p32]; omega) rfl (by simp [p32,b32]; omega)
      (by simp [p32,Curve.s,b32]; omega) (by omega))
  change [L+1-3,L+2-2,L+3-0,L+4-0,L+5-0] = _
  simp

private theorem up311 (L : ℕ) (lo : 3 ≤ L) (pass : L ∉ [3]) :
    Unimodal (limit [L,3,1,1]) (distribution (diagram [L,3,1,1])) := by
  have eq := Thin.pad_nil [L,3,1,1] 2
  rw [← eq]
  change Unimodal (limit [L,3,1,1,0,0]) (distribution (diagram [L,3,1,1,0,0]))
  refine Formula.pass (D := 5*L-1) (N := [L-2,L+1,L+2,L+4,L+5]) (H := 1::b311.H)
    (by simp; omega) (by decide) ?_ (by decide +kernel) (by simp; omega)
    (by simp [b311]; omega)
    (increasing ready311 L (L-2) (L+1) (L+2) (L+4) (L+5) _ lo pass
      (by simp [agrees,p311]; omega) rfl (by simp [p311,b311]; omega)
      (by simp [p311,Curve.s,b311]; omega) (by omega))
  change [L+1-3,L+2-1,L+3-1,L+4-0,L+5-0] = _
  simp

private theorem up221 (L : ℕ) (lo : 2 ≤ L) (pass : L ∉ []) :
    Unimodal (limit [L,2,2,1]) (distribution (diagram [L,2,2,1])) := by
  have eq := Thin.pad_nil [L,2,2,1] 2
  rw [← eq]
  change Unimodal (limit [L,2,2,1,0,0]) (distribution (diagram [L,2,2,1,0,0]))
  refine Formula.pass (D := 5*L-1) (N := [L-1,L,L+2,L+4,L+5]) (H := 1::b32.H)
    (by simp; omega) (by decide) ?_ (by decide +kernel) (by simp; omega)
    (by simp [b32]; omega)
    (increasing ready221 L (L-1) (L) (L+2) (L+4) (L+5) _ lo pass
      (by simp [agrees,p221]; omega) rfl (by simp [p221,b32]; omega)
      (by simp [p221,Curve.s,b32]; omega) (by omega))
  change [L+1-2,L+2-2,L+3-1,L+4-0,L+5-0] = _
  simp

private theorem up2111 (L : ℕ) (lo : 2 ≤ L) (pass : L ∉ []) :
    Unimodal (limit [L,2,1,1,1]) (distribution (diagram [L,2,1,1,1])) := by
  have eq := Thin.pad_nil [L,2,1,1,1] 1
  rw [← eq]
  change Unimodal (limit [L,2,1,1,1,0]) (distribution (diagram [L,2,1,1,1,0]))
  refine Formula.pass (D := 5*L-2) (N := [L-1,L+1,L+2,L+3,L+5]) (H := 1::b41.H)
    (by simp; omega) (by decide) ?_ (by decide +kernel) (by simp; omega)
    (by simp [b41]; omega)
    (increasing ready2111 L (L-1) (L+1) (L+2) (L+3) (L+5) _ lo pass
      (by simp [agrees,p2111]; omega) rfl (by simp [p2111,b41]; omega)
      (by simp [p2111,Curve.s,b41]; omega) (by omega))
  change [L+1-2,L+2-1,L+3-1,L+4-1,L+5-0] = _
  simp

private theorem up11111 (L : ℕ) (lo : 1 ≤ L) (pass : L ∉ []) :
    Unimodal (limit [L,1,1,1,1,1]) (distribution (diagram [L,1,1,1,1,1])) := by
  refine Formula.pass (D := 5*L-5) (N := [L,L+1,L+2,L+3,L+4]) (H := 1::b5.H)
    (by simp; omega) (by decide) ?_ (by decide +kernel) (by simp; omega)
    (by simp [b5]; omega)
    (increasing ready11111 L (L) (L+1) (L+2) (L+3) (L+4) _ lo pass
      (by simp [agrees,p11111]; omega) rfl (by simp [p11111,b5]; omega)
      (by simp [p11111,Curve.s,b5]; omega) (by omega))
  change [L+1-1,L+2-1,L+3-1,L+4-1,L+5-1] = _
  simp

def listed (L : ℕ) (t : Shape) :=
  (t = [5] ∧ L ∈ [5,7,11,15]) ∨ (L = 3 ∧ (t = [3,2] ∨ t = [3,1,1]))

private theorem cases5 (t : Shape) (eq : t.sum = 5) (pos : ∀ i ∈ t, 0 < i)
    (shape : t.Pairwise (· ≥ ·)) :
    t = [5] ∨ t = [4,1] ∨ t = [3,2] ∨ t = [3,1,1] ∨
      t = [2,2,1] ∨ t = [2,1,1,1] ∨ t = [1,1,1,1,1] := by
  rcases t with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,l⟩⟩⟩⟩⟩⟩ <;>
    simp at eq pos shape ⊢ <;> omega

private theorem exception (L : ℕ) (t : Shape) (h : listed L t) :
    ¬Unimodal (limit (L::t)) (distribution (diagram (L::t))) := by
  simp only [listed,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with ⟨rfl,rfl|rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩ <;>
    rw [Formula.check (by decide) (Limits.Range.small (by decide))] <;> decide +kernel

private theorem test (L : ℕ) (t : Shape) (eq : t.sum = 5) (pos : ∀ i ∈ t, 0 < i)
    (p : (L::t).Pairwise (· ≥ ·)) :
    Unimodal (limit (L::t)) (distribution (diagram (L::t))) ↔ ¬listed L t := by
  refine ⟨fun a b => exception L t b a,?_⟩
  intro h
  rcases cases5 t eq pos (List.pairwise_cons.mp p).2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact up5 L (by simp at p; omega) (by simpa [listed] using h)
  · exact up41 L (by simp at p; omega) (by simp)
  · exact up32 L (by simp at p; omega) (by simpa [listed] using h)
  · exact up311 L (by simp at p; omega) (by simpa [listed] using h)
  · exact up221 L (by simp at p; omega) (by simp)
  · exact up2111 L (by simp at p; omega) (by simp)
  · exact up11111 L (by simp at p; omega) (by simp)

/-- Complete classification for every partition with at most five
cells outside the first row, together with all their transposes. -/
theorem classification (L : ℕ) (lo : 1 ≤ L) (t : Shape) (small : t.sum ≤ 5)
    (pos : ∀ i ∈ t, 0 < i) (shape : (L::t).Pairwise (· ≥ ·)) :
    (Unimodal (limit (L :: t)) (distribution (diagram (L :: t))) ↔
      ¬(Thin.listedTail L t ∨ listed L t)) ∧
    (Unimodal (limit (L :: t)) (distribution (transposed (diagram (L :: t)))) ↔
      ¬(Thin.listedTail L t ∨ listed L t)) := by
  rw [Thin.mirror _ shape,and_self]
  by_cases few : t.sum ≤ 4
  · have h : ¬listed L t := by
      rintro (⟨rfl,_⟩|⟨_,rfl|rfl⟩) <;> simp at few
    rw [or_iff_left h]
    exact (Thin.classification L lo t few pos shape).1
  have h : ¬Thin.listedTail L t := by
    rintro (⟨_,rfl⟩|⟨rfl,_⟩|⟨_,rfl|rfl|rfl⟩) <;> simp at few
  rw [or_iff_right h]
  exact test L t (by omega) pos shape

end HookAudit.Five
