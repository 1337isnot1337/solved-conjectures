import WildNearLabels
import WildExchangeCuts
import WildSupportApply

/-!
# An explicit two-exchange repair at support 310

The actual winning layout and the two starting layouts below need
no probabilistic hypothesis. Use the matching cut test of
WildExchangeCuts and the obstruction from WildRepairWitness.
-/

namespace WildExchange.Boundary
open Finset WildFour Double

private def order : List (Fin 34) :=
  [26,27,3, 8,10,23, 6,28,24, 22,29,16, 19,15,0, 17,21,2,
   14,9,4, 5,18,7, 25,11,12, 30,32,13, 20,31,1]

private def pos (n : ℕ) : Port :=
  (⟨n / 3 % 11, Nat.mod_lt _ (by decide)⟩, ⟨n % 3, Nat.mod_lt _ (by decide)⟩)

def finish : Layout (Fin 34) where
  toFun
    | none => 33
    | some (b,j) => (order[3*b.val+j.val]?).getD 33
  invFun x := if x = 33 then none else some (pos (order.idxOf x))
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem won : bad palette finish = ∅ := by
  have ok : ∀ c, failedTest palette finish c = false := by decide +kernel
  apply eq_empty_iff_forall_notMem.mpr
  intro c h
  have e := (failedTest_iff _ _ _).mpr ((mem_bad _ _ _).mp h)
  exact Bool.false_ne_true ((ok c).symm.trans e)

theorem sharp :
    HasWildNumber palette.colour 22 ∧
    HasWildNumber (fun x y : Port => palette.colour (finish (some x)) (finish (some y))) 22 :=
  sharp_both palette finish (by simp [Port,Block]) (by simp) finish rfl won

def first : Move := (pos 0,pos 5)
def second : Move := (pos 7,pos 20)
def start := change (change finish second) first

theorem trapped : guarded palette start {1,6} := by
  refine ⟨pos 3,pos 20,8,28,by decide,by decide,by decide,by decide,?_,?_⟩ <;>
    unfold frozen <;> decide +kernel

private theorem obstruction : ∀ i j : Fin 3,
    failedTest palette (change start ((1,i),(6,j))) 10 = true ∧
    failedTest palette (change start ((6,i),(1,j))) 10 = true := by
  decide +kernel

theorem no_single : ¬ immediate palette start := by
  rintro ⟨⟨⟨a,i⟩,⟨b,j⟩⟩,w⟩
  obtain ⟨u,v,d⟩ := hits _ _ _ trapped w
  change a ∈ ({1,6} : Finset Block) at u
  change b ∈ ({1,6} : Finset Block) at v
  change a ≠ b at d
  have f : 10 ∈ bad palette (change start ((a,i),(b,j))) := by
    rw [mem_bad,← failedTest_iff]
    simp only [mem_insert,mem_singleton] at u v
    have t := obstruction i j
    rcases u with rfl|rfl <;> rcases v with rfl|rfl
    · exact (d rfl).elim
    · exact t.1
    · exact t.2
    · exact (d rfl).elim
  rw [w] at f
  exact notMem_empty _ f

theorem repaired :
    change (change start first) second = finish ∧
    change (change start second) first = finish := by
  have sep : separated first second := by unfold separated; decide +kernel
  rw [← commute start first second sep,start,undo,undo]
  exact ⟨rfl,rfl⟩

theorem two : distance_two palette finish start :=
  ⟨by rw [start,change_root,change_root],guard_bad _ _ _ trapped,no_single,
    first,second,by unfold separated; decide +kernel,by rw [repaired.1,won],
    repaired.1.trans repaired.2.symm⟩

/-- A second preimage of the same winning layout. Every one of the
four blocks touched by the two moves starts isolated in a colour. -/
def leftMove : Move := (pos 0,pos 12)
def rightMove : Move := (pos 9,pos 32)
def four := change (change finish rightMove) leftMove

theorem four_frozen :
    frozen palette four (0,1) 27 ∧ frozen palette four (3,0) 1 ∧
    frozen palette four (4,1) 15 ∧ frozen palette four (10,0) 20 := by
  unfold frozen
  decide +kernel

theorem four_repaired :
    change (change four leftMove) rightMove = finish ∧
    change (change four rightMove) leftMove = finish := by
  have sep : separated leftMove rightMove := by unfold separated; decide +kernel
  rw [← commute four leftMove rightMove sep,four,undo,undo]
  exact ⟨rfl,rfl⟩

theorem four_two : distance_two palette finish four := by
  obtain ⟨p,q,r,_⟩ := four_frozen
  have h : guarded palette four {0,3} :=
    ⟨(0,1),(3,0),27,1,by decide,by decide,by decide,by decide,p,q⟩
  exact ⟨by rw [four,change_root,change_root],guard_bad _ _ _ h,
    blocked _ _ _ h (by decide) r,leftMove,rightMove,by unfold separated; decide +kernel,
    by rw [four_repaired.1,won],four_repaired.1.trans four_repaired.2.symm⟩

end WildExchange.Boundary
