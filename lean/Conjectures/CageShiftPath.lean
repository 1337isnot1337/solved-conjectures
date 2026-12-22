import Conjectures.CageShiftBound

namespace MooreGap.Cage.Shift
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d r j : ℕ} {x y : V} {D : Matrix V V ℝ}

theorem common (hd : 3 ≤ d) (reg : G.IsRegularOfDegree d)
    (x y z : V) : ∃ w, G.Adj w x ∧ y ≠ w ∧ z ≠ w := by
  let S := ((G.neighborFinset x).erase y).erase z
  have enough : d-2 ≤ S.card := by
    rw [← reg x,← card_neighborFinset_eq_degree,show 2 = 1+1 from rfl,← Nat.sub_sub]
    apply le_trans _ pred_card_le_card_erase
    exact Nat.sub_le_sub_right pred_card_le_card_erase _
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨nz,hw⟩ := mem_erase.mp hw
  obtain ⟨ny,h⟩ := mem_erase.mp hw
  exact ⟨w,((G.mem_neighborFinset _ _).mp h).symm,ny.symm,nz.symm⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem cut {k : ℕ} {p : G.Walk x y} (len : p.length = k+1) :
    ∃ (z : V) (q : G.Walk x z) (e : G.Adj z y), p = q.concat e ∧ q.length = k := by
  cases p with
  | nil => simp at len
  | cons h p =>
    obtain ⟨z,q,e,eq⟩ := p.exists_cons_eq_concat h
    rw [eq,SimpleGraph.Walk.length_concat] at len
    exact ⟨z,q,e,eq,Nat.succ.inj len⟩

omit [DecidableRel G.Adj] in
theorem pull (hg : Long G r) (le : j+1 ≤ r)
    {w a z : V} (t : G.Walk w x) (p : G.Walk x y) (e : G.Adj y z)
    (len : t.length + (p.concat e).length = j)
    (red : Walk.Reduced (t.append (p.concat e))) (edge : G.Adj a w)
    (ne : (t.append (p.concat e)).snd ≠ a) (good : a ∉ bad G r D j) :
    D w z = D a y ∧ Walk.Reduced ((t.cons edge).append p) := by
  let u := (t.append (p.concat e)).cons edge
  have eq : u = ((t.cons edge).append p).concat e := by
    rw [← SimpleGraph.Walk.append_concat,SimpleGraph.Walk.cons_append]
  have h : Walk.Reduced u := ⟨ne,red⟩
  have l : u.length = j+1 := by
    unfold u
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append,len]
  have path := hg.path (l.trans_le le) h
  have start : toward G r a z = w :=
    (hg.turn (l.trans_le le) h).trans (SimpleGraph.Walk.snd_cons _ _)
  have finish : toward G r z a = y := by
    rw [hg.turn (u.length_reverse.trans_le (l.trans_le le)) (Walk.reduced_path path.reverse),
      eq,SimpleGraph.Walk.reverse_concat,SimpleGraph.Walk.snd_cons]
  have hD := shift_eq good (show Segment G (j+1) a z from ⟨u,l,h⟩)
  rw [start,finish] at hD
  rw [eq,SimpleGraph.Walk.concat_eq_append] at path
  exact ⟨hD,Walk.reduced_path path.of_append_left⟩
end
end MooreGap.Cage.Shift
