import Conjectures.Erdos1032MoveDefs

namespace Erdos1032
open Finset Function
open scoped Classical
noncomputable section

open Table Vertex
variable {k H R m : ℕ} {a : Address k H R m} {w : Width H m}
    {t : Slots (Digit k) H} {F : World k → Vertex k R w → Hue}

theorem special_fire {s : World k} {p : Pad} {y : Fin H × Fin m}
    (eq : p.1 = target a w s (.inr p,true) y) :
    fire a w s (.inr p,true) y ∧ s.2.1 = .inr p := by
  let b : Kind := .inr p
  have lr : p.1 ≠ Family.z (b,true) := Tint.sep b.tint false
  have lc : p.1 ≠ Family.c (b,true) := Tint.away b.tint false
  unfold target at eq
  simp only [and_true] at eq
  by_cases r : fire a w s (.inr p,true) y
  · rw [ite_eq_left r] at eq
    by_cases z : s.2.1.special = true
    · exact ⟨r,extraordinary r.1 z⟩
    rw [ite_eq_right z] at eq
    exact (lc eq).elim
  rw [ite_eq_right r] at eq
  exact (lr eq).elim

theorem Witness.sole (ok : Witness a w t F) (s : World k) {u v : Vertex k R w}
    (M : Mark w t u v) (eq : F s u = F s v) : (u,v) = pinpoint a w t s := by
  cases M with
  | box i b r c x y =>
    by_cases hi : i = s.1+1
    · subst i
      obtain ⟨j,rfl⟩ := a.onto c
      rw [ok.leftT,ok.rightT] at eq
      obtain ⟨l,z,g⟩ := ordinary_fire eq
      have addr : (r,x) = a.left s := l.2
      have col : a.col j = a.col (a.right s).1 := z.2.1
      have pos : y = (a.right s).2 := z.2.2
      simp only [pinpoint,g,← addr,← col,← pos]
    exact (ok.boxOther s i b r c x y hi eq).elim
  | pad a' x y =>
    obtain ⟨i,p,r⟩ := a'
    by_cases hi : i = s.1+1
    · subst i
      obtain ⟨j,rfl⟩ := w.onto _ x
      rw [ok.smallT,ok.fixedT] at eq
      obtain ⟨l,z,g⟩ := ordinary_fire eq
      have right : (r,y) = ((a.left s).1,(a.right s).2) := z.2
      have pos : y = (a.right s).2 := congrArg Prod.snd right
      have pair : r = (a.left s).1 ∧
          w.fold (s.1+1,p,r) j = w.fold (s.1+1,p,r) (a.left s).2 := by
        apply Or.resolve_left l.2
        rw [g]
        exact Bool.false_ne_true
      rw [pair.2]
      obtain ⟨row,_⟩ := pair
      subst r
      simp only [pinpoint,g,← pos]
    exact (ok.padOther s i p r x y hi eq).elim
  | extra i p r y =>
    by_cases hi : i = s.1+1
    · subst i
      have add (i : Copy) : i+1-i = 1 := by decide +revert
      rw [ok.light,ok.fixedT,t.target _ _ _ _ (add _)] at eq
      obtain ⟨z,g⟩ := special_fire eq
      have right : (r,y) = ((a.left s).1,(a.right s).2) := z.2
      have row : r = (a.left s).1 := congrArg Prod.fst right
      have pos : y = (a.right s).2 := congrArg Prod.snd right
      simp only [pinpoint,g,← row,← pos]
    exact (ok.extraOther s i p r y hi eq).elim
end
end Erdos1032
