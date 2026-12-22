import Conjectures.Asides.Xkcd2529Pairs
import Conjectures.Asides.Xkcd2529Formulas

/-! # Occupied sites of an interval between consecutive marbles -/

namespace MarbleWalk.Sweep
open Finset

def mass : Tile →+ ℕ where
  toFun t := (raw t).card
  map_zero' := rfl
  map_add' t u := Multiset.card_add t u

def ink (a : Path) : Tile := if a.Nodup then mono a.toFinset else 0

theorem ink_ok {a : Path} (h : a.Nodup) : ink a = mono a.toFinset := by simp [ink,h]
theorem ink_bad {a : Path} (h : ¬a.Nodup) : ink a = 0 := by simp [ink,h]
@[simp] theorem mass_ink {a : Path} (h : a.Nodup) : mass (ink a) = 1 := by rw [ink_ok h];rfl
@[simp] theorem ink_nil : ink [] = 1 := rfl

theorem ink_append (a b : Path) : ink (a++b) = ink a * ink b := by
  by_cases ha : a.Nodup
  · by_cases hb : b.Nodup
    · rw [ink_ok ha,ink_ok hb,mono_mul,ink,List.toFinset_append]
      have h : (a++b).Nodup ↔ Disjoint a.toFinset b.toFinset := by
        simp only [List.nodup_append,ha,hb,true_and,disjoint_left,List.mem_toFinset]
        exact ⟨fun t _ hx hy => t _ hx _ hy rfl,fun t _ hx _ hy h => t hx (h ▸ hy)⟩
      simp only [h]
    · rw [ink_bad hb,mul_zero,ink_bad (fun h => hb h.of_append_right)]
  · rw [ink_bad ha,zero_mul,ink_bad (fun h => ha h.of_append_left)]

theorem ink_cons (p : Point) (a : Path) : ink (p :: a) = ink [p] * ink a :=
  ink_append [p] a

theorem ink_kill {p : Point} {a : Path} (h : p ∈ a) : ink a * ink [p] = 0 := by
  rw [mul_comm,← ink_cons,ink_bad (by simp [h])]

theorem ink_reverse (a : Path) : ink a.reverse = ink a := by
  simp only [ink,List.nodup_reverse,List.toFinset_reverse]

theorem shift_shift (p q : Point) (a : Path) : shift p (shift q a) = shift (p+q) a := by
  simp [shift,Function.comp_def,add_assoc]
theorem shift_append (p : Point) (a b : Path) :
    shift p (a++b) = shift p a ++ shift p b := List.map_append

def guts (a : Path) := a.dropLast.tail

theorem guts_turn (a : Path) :
    guts (turn a) = shift (-tip a) (guts a).reverse := by
  simp only [turn,shift,guts,← List.map_dropLast,← List.map_tail,List.dropLast_reverse,
    List.tail_reverse,List.tail_dropLast]

theorem body {a : Path} {N : ℕ} (hN : 0 < N) (h : SAW N a) :
    a.dropLast = tip a :: guts a := by
  unfold guts
  generalize hd : a.dropLast = b
  have t := h.recover
  have e := h.body_length
  rw [hd] at t e
  cases b with
  | nil => simp at e;omega
  | cons x b =>
    rw [← t]
    rfl

def fromTo (N : ℕ) (p q : Point) := (space N).filter fun w => p + tip w = q
def interiors (N : ℕ) (p q : Point) : Tile :=
  ∑ w ∈ fromTo N p q, ink (shift p (guts w))

theorem fromTo_mem {N : ℕ} {p q : Point} {w : Path} :
    w ∈ fromTo N p q ↔ SAW N w ∧ p + tip w = q := by simp [fromTo,mem_space]

theorem reverse_mem {N : ℕ} {p q : Point} {w : Path} (h : w ∈ fromTo N p q) :
    turn w ∈ fromTo N q p := by
  obtain ⟨hw,rfl⟩ := fromTo_mem.mp h
  exact fromTo_mem.mpr ⟨hw.turn_saw,by rw [hw.turn_tip,add_neg_cancel_right]⟩

theorem interiors_symm (N : ℕ) (p q : Point) : interiors N p q = interiors N q p := by
  apply sum_nbij' turn turn (fun _ => reverse_mem) (fun _ => reverse_mem)
    (fun _ h => (fromTo_mem.mp h).1.turn_turn) (fun _ h => (fromTo_mem.mp h).1.turn_turn)
  intro w h
  obtain ⟨_,rfl⟩ := fromTo_mem.mp h
  rw [guts_turn,shift_shift,add_neg_cancel_right]
  exact (ink_reverse (shift p (guts w))).symm.trans (by simp [shift])

theorem ink_join {N : ℕ} (hN : 0 < N) {a b : Path} (hb : SAW N b)
    (p q : Point) (ht : p + tip b = q) :
    ink (shift (q-tip (join a b)) (join a b)) =
    ink [q] * (ink (shift p (guts b)) * ink (shift (p-tip a) a)) := by
  rw [join_tip _ hb,show q-(tip a + tip b) = p-tip a from by rw [← ht];abel,
    join,shift_append,shift_shift,sub_add_cancel,body hN hb]
  change ink (((p+tip b) :: shift p (guts b)) ++ _) = _
  rw [ht,List.cons_append,ink_cons,ink_append]

end MarbleWalk.Sweep
