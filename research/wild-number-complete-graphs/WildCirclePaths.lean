import WildCircleMoves
import Mathlib.Tactic.FinCases

/-!
# Putting two winning partitions one exchange away

The middle layout depends on the two successful indices. Six
specified triples stay completely untouched. Their first two
places contain residents of the corresponding row.
-/

namespace WildExchange.Cyclic
open WildFour Finset

def firstStep (i j : Fin 5) : Move :=
  if i = 0 then ((seat j).1,((seat j).2.1,(seat j).2.2+1)) else seat i

def middle (i j : Fin 5) :=
  if i = 0 then change centre (firstStep i j) else centre

def anchors : Finset Block := {0,1,5,6,7,9}

theorem six_anchors : anchors.card = 6 := by decide +kernel

def ordinary (i : Block) (s : Move) := s.1.1 ≠ i ∧ s.2.1 ≠ i

def simple (s : Move) := s.1.1 < s.2.1

def setAside (P : Line) (i : Block) :=
  ∃ r t : Layer, P (some (i,0)) = some (i,r) ∧ P (some (i,1)) = some (i,t)

theorem middle_ok : ∀ i j, i < j →
    (middle i j) none = none ∧ simple (firstStep i j) ∧ simple (seat j) ∧
    ∀ b ∈ anchors, ordinary b (firstStep i j) ∧ ordinary b (seat j) ∧ setAside (middle i j) b := by
  unfold simple ordinary setAside
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem neighbours : ∀ i j, i < j → ∀ x,
    name (change (middle i j) (firstStep i j)) x = name (outcome i) x ∧
    name (change (middle i j) (seat j)) x = name (outcome j) x := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem different : ∀ i j, i < j → ∃ x y,
    name (outcome i) x = name (outcome i) y ∧ name (outcome j) x ≠ name (outcome j) y := by
  decide +kernel
private theorem transfer {C : Type*} [Fintype C] (F : Factorization Point C)
    (P Q : Line) (e : Equiv.Perm Point) (same : ∀ x, name P x = name Q x)
    (ok : bad F (Q.trans e) = ∅) : bad F (P.trans e) = ∅ := by
  classical
  apply eq_empty_of_forall_notMem
  intro c hc
  obtain ⟨S,ne,nt,closed⟩ := (mem_bad _ _ _).mp hc
  have h : c ∈ bad F (Q.trans e) := by
    refine (mem_bad _ _ _).mpr ⟨S,ne,nt,?_⟩
    intro p hp
    have sameAt : name P (Q p) ∈ S := by rw [same]; simpa [name] using hp
    have eq := closed (P.symm (Q p)) sameAt
    change name Q (e.symm (F.mate c (e (Q p)))) ∈ S
    rw [← same]
    simpa only [name,Equiv.trans_apply,Equiv.symm_trans_apply,Equiv.apply_symm_apply] using eq
  rw [ok] at h
  exact notMem_empty _ h

theorem nearby {C : Type*} [Fintype C] (F : Factorization Point C)
    (e : Equiv.Perm Point) {i j} (lt : i < j)
    (left : bad F ((outcome i).trans e) = ∅)
    (right : bad F ((outcome j).trans e) = ∅) :
    let P := (middle i j).trans e
    let Q := change P (firstStep i j)
    let R := change P (seat j)
    bad F Q = ∅ ∧ bad F R = ∅ ∧ ∃ x y, name Q x = name Q y ∧ name R x ≠ name R y := by
  have eq := neighbours i j lt
  refine ⟨transfer F (change (middle i j) (firstStep i j)) _ e (fun x => (eq x).1) left,
          transfer F (change (middle i j) (seat j)) _ e (fun x => (eq x).2) right,?_⟩
  obtain ⟨x,y,h,k⟩ := different i j lt
  refine ⟨e x,e y,?_⟩
  change name (change (middle i j) (firstStep i j)) (e.symm (e x)) =
      name (change (middle i j) (firstStep i j)) (e.symm (e y)) ∧
    name (change (middle i j) (seat j)) (e.symm (e x)) ≠
      name (change (middle i j) (seat j)) (e.symm (e y))
  rw [e.symm_apply_apply,e.symm_apply_apply,(eq x).1,(eq y).1,(eq x).2,(eq y).2]
  exact ⟨h,k⟩
end WildExchange.Cyclic
