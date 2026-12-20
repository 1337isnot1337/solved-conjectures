import Conjectures.Erdos1032Witness

namespace Erdos1032
open Finset Function
open scoped Classical
noncomputable section

open Table Vertex
variable {k H R m : ℕ} {a : Address k H R m} {w : Width H m}
    {t : Slots (Digit k) H} {F : World k → Vertex k R w → Hue}

/-- The ordered pair of vertices selected by the copy, mode and two words.
For an ordinary pad the left entry is folded to the shortened row. -/
def pinpoint (a : Address k H R m) (w : Width H m) (t : Slots (Digit k) H)
    (s : World k) : Vertex k R w × Vertex k R w :=
  let i := s.1+1
  let r := (a.left s).1
  let c := a.col (a.right s).1
  let x := (a.left s).2
  let y := (a.right s).2
  match s.2.1 with
  | .inl (.inl b) => (left i b r c x,right i b r c y)
  | .inl (.inr p) => (small (i,p,r) (w.fold _ x),fixed (i,p,r) y)
  | .inr p => (lamp (t.atSlot i p r),fixed (i,p,r) y)

theorem ordinary {u : Mode} {b : Kind} (dest : u.dest = b)
    (normal : u.special = false) : u = .inl b := by
  cases u with
  | inl x => exact congrArg Sum.inl dest
  | inr _ => contradiction

theorem extraordinary {u : Mode} {p : Pad} (dest : u.dest = .inr p)
    (special : u.special = true) : u = .inr p := by
  cases u with
  | inl _ => contradiction
  | inr _ => exact congrArg Sum.inr (Sum.inr.inj dest)

/-- Two ordinary vertices agree only when both positions were addressed. -/
theorem ordinary_fire {s : World k} {b : Kind} {x y : Fin H × Fin m}
    (eq : target a w s (b,false) x = target a w s (b,true) y) :
    fire a w s (b,false) x ∧ fire a w s (b,true) y ∧ s.2.1 = .inl b := by
  have lr : Family.z (b,false) ≠ Family.z (b,true) := Tint.sep _ false
  have lc : Family.z (b,false) ≠ Family.c (b,true) := Tint.away _ false
  have rc : Family.z (b,true) ≠ Family.c (b,false) := Tint.away _ true
  unfold target at eq
  simp only [Bool.false_eq_true,and_false,ite_false,and_true] at eq
  by_cases l : fire a w s (b,false) x
  · rw [ite_eq_left l] at eq
    by_cases r : fire a w s (b,true) y
    · rw [ite_eq_left r] at eq
      refine ⟨l,r,ordinary l.1 ?_⟩
      cases h : s.2.1.special
      · rfl
      rw [ite_eq_left h] at eq
      exact (lc eq.symm).elim
    rw [ite_eq_right r] at eq
    exact (rc eq.symm).elim
  rw [ite_eq_right l] at eq
  by_cases r : fire a w s (b,true) y
  · rw [ite_eq_left r] at eq
    by_cases z : s.2.1.special = true
    · rw [ite_eq_left z] at eq
      have bad := r.1
      cases h : s.2.1 with
      | inl _ => rw [h] at z; contradiction
      | inr p =>
        rw [h] at bad
        change Sum.inr p = b at bad
        subst b
        exact (l ⟨r.1,Or.inl z⟩).elim
    rw [ite_eq_right z] at eq
    exact (lc eq).elim
  rw [ite_eq_right r] at eq
  exact (lr eq).elim
end
end Erdos1032
