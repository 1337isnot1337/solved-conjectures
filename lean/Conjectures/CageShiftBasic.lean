import Conjectures.MooreWalkPath
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

namespace MooreGap.Cage.Shift
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {r j : ℕ} {x y a : V}

def Long (G : SimpleGraph V) (r : ℕ) := ↑(2*r+1:ℕ) ≤ G.egirth

def Segment (G : SimpleGraph V) (j : ℕ) (x y : V) : Prop :=
  ∃ p : G.Walk x y, p.length = j ∧ Walk.Reduced p

def toward (G : SimpleGraph V) (r : ℕ) (x y : V) : V :=
  if h : ∃ p : G.Walk x y, p.length ≤ r ∧ Walk.Reduced p then h.choose.snd else x

theorem Long.path (hg : Long G r) {p : G.Walk x y} (le : p.length ≤ r)
    (red : Walk.Reduced p) : p.IsPath :=
  Walk.reduced_is_path red ((Nat.cast_lt.mpr (by omega)).trans_le hg)

theorem Long.unique (hg : Long G r) {p q : G.Walk x y} (lp : p.length ≤ r)
    (lq : q.length ≤ r) (rp : Walk.Reduced p) (rq : Walk.Reduced q) : p = q :=
  Walk.unique_paths (hg.path lp rp) (hg.path lq rq)
    ((Nat.cast_lt.mpr (by omega)).trans_le hg)

theorem Long.turn (hg : Long G r) {p : G.Walk x y}
    (le : p.length ≤ r) (red : Walk.Reduced p) : toward G r x y = p.snd := by
  have h : ∃ q : G.Walk x y, q.length ≤ r ∧ Walk.Reduced q := ⟨p,le,red⟩
  rw [toward,dite_eq_left h]
  exact congrArg SimpleGraph.Walk.snd
    (hg.unique h.choose_spec.1 le h.choose_spec.2 red)

theorem Segment.rev (p : Segment G j x y) (hg : Long G r) (le : j ≤ r) :
    Segment G j y x := by
  obtain ⟨p,len,red⟩ := p
  exact ⟨p.reverse,p.length_reverse.trans len,
    Walk.reduced_path (hg.path (len.trans_le le) red).reverse⟩

theorem Segment.adj (p : Segment G (j+1) x y) (hg : Long G r) (le : j+1 ≤ r) :
    G.Adj x (toward G r x y) := by
  obtain ⟨p,len,red⟩ := p
  rw [hg.turn (len.trans_le le) red]
  exact SimpleGraph.Walk.adj_snd (SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega))

theorem Segment.raise (p : Segment G (j+1) x y) (hg : Long G r) (le : j+2 ≤ r)
    (e : G.Adj x a) (ne : a ≠ toward G r x y) :
    Segment G (j+2) a y ∧ toward G r a y = x ∧ toward G r y a = toward G r y x := by
  obtain ⟨p,len,red⟩ := p
  have lp : p.length ≤ r := by omega
  rw [hg.turn lp red] at ne
  have red' : Walk.Reduced (p.cons e.symm) := ⟨ne.symm,red⟩
  have len' : (p.cons e.symm).length = j+2 := congrArg Nat.succ len
  refine ⟨⟨_,len',red'⟩,(hg.turn (len'.trans_le le) red').trans
    (SimpleGraph.Walk.snd_cons _ _),?_⟩
  rw [hg.turn ((p.cons e.symm).length_reverse.trans_le (len'.trans_le le))
      (Walk.reduced_path (hg.path (len'.trans_le le) red').reverse),
    hg.turn (p.length_reverse.trans_le lp) (Walk.reduced_path (hg.path lp red).reverse),
    SimpleGraph.Walk.reverse_cons]
  simp only [SimpleGraph.Walk.snd,SimpleGraph.Walk.getVert_append',
    ite_eq_left (show 1 ≤ p.reverse.length by rw [p.length_reverse,len]; omega)]
end
end MooreGap.Cage.Shift
