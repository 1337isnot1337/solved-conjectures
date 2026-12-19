import Conjectures.EightCycleCover

namespace EightCycle.Shifts
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}

variable [Fintype K] [Field F]

abbrev Mat (K F : Type*) := Option K × Option K → F

def dot (a : Option K → F) (x : K → F) := a none + ∑ i, a (some i) * x i

def pairing (A : Mat K F) (x y : K → F) :=
  dot (fun j => dot (fun i => A (i,j)) x) y

theorem solve {a : Option K → F} {x y : K → F} {i : K} (hx : dot a x = 0)
    (hy : dot a y = 0) (ha : a (some i) ≠ 0) (he : ∀ j ≠ i, x j = y j) : x = y := by
  have hs : (∑ j ∈ univ.erase i, a (some j) * x j) =
      ∑ j ∈ univ.erase i, a (some j) * y j :=
    sum_congr rfl fun j hj => by rw [he j (mem_erase.mp hj).1]
  have h := add_left_cancel (show a none + (∑ j, a (some j) * x j) =
    a none + (∑ j, a (some j) * y j) from hx.trans hy.symm)
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j => a (some j) * y j)
    (mem_univ i),hs] at h
  funext j
  by_cases hd : j = i
  · subst j
    exact mul_left_cancel₀ ha (add_left_cancel h)
  · exact he j hd

variable [DecidableEq K] [Fintype F]

theorem dot_bound {a : Option K → F} (ha : a ≠ 0) :
    Fintype.card F * #(event fun x => dot a x = 0) ≤ Fintype.card (K → F) := by
  by_cases hi : ∃ i, a (some i) ≠ 0
  · obtain ⟨i,hi⟩ := hi
    let g : F × (K → F) → K → F := fun w => update w.2 i w.1
    have hg : Set.InjOn g
        (↑((univ : Finset F) ×ˢ event fun x => dot a x = 0) : Set _) := by
      rintro ⟨s,x⟩ hx ⟨t,y⟩ hy h
      change update x i s = update y i t at h
      apply Prod.ext
      · simpa only [update_self] using congrFun h i
      · have hx' : dot a x = 0 := (mem_event (P:=fun x => dot a x = 0)).mp (mem_product.mp hx).2
        have hy' : dot a y = 0 := (mem_event (P:=fun x => dot a x = 0)).mp (mem_product.mp hy).2
        change x = y
        apply solve hx' hy' hi
        intro j hj
        simpa only [update_of_ne hj] using congrFun h j
    simpa only [card_product,card_univ] using card_le_card_of_injOn g (fun _ _ => mem_univ _) hg
  · push Not at hi
    have hn : a none ≠ 0 := fun h => ha (by funext i; cases i with
      | none => exact h
      | some i => exact hi i)
    simp [event,dot,hi,hn]

end
end EightCycle.Shifts
