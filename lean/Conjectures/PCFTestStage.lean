import Conjectures.PCFTestNear

/-! The first round needs radius one. Each later round adds two
steps, even when both the schedules and permutations are changed
outside the specified radius. -/

namespace PCF
open Finset
open scoped Classical
noncomputable section

variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {B : Finset (Finset V)} {S : Finset V}
  {draw : V → W → Option C} {R r J : ℕ} {u v : V → Bundle V C W R} {x y : V}

theorem resultColor_reads (A : V → Finset C) (draw : V → W → Option C)
    (eq : ∀ x ∈ reach N B (2*r+1) S, u x = v x) (hx : x ∈ S) :
    resultColor N A draw r u x = resultColor N A draw r v x := by
  induction r generalizing S x with
  | zero => exact first_near draw (B:=B) eq hx
  | succ r ih =>
    let Z := near N B S
    let f (w : V → Bundle V C W R) := keep N (proposals draw (fun y => (w y).1))
    let U (w : V → Bundle V C W R) := slot (f w) (fun y => (w y).2.1) r univ
    let p (w : V → Bundle V C W R) :=
      bids N A (resultColor N A draw r w) (U w) (fun y => (w y).2.2)
    have eq' : ∀ y ∈ reach N B (2*r+1) (near N B Z), u y = v y := by
      unfold Z
      rw [reach_near,reach_near]
      rw [show 2*(r+1)+1 = 2*r+1+1+1 by omega,reach,reach] at eq
      exact eq
    have old : ∀ y ∈ near N B Z, resultColor N A draw r u y = resultColor N A draw r v y :=
      fun _ hy => ih eq' hy
    have e : ∀ y ∈ near N B Z, u y = v y := fun _ hy => eq' _ (subset_reach _ _ _ _ hy)
    have slot_eq (y : V) (hy : y ∈ Z) : y ∈ U u ↔ y ∈ U v := by
      have first : f u y = f v y := first_near draw e hy
      simp only [U,slot,mem_filter,first,e _ (subset_near _ _ _ hy)]
    have bid_eq (y : V) (hy : y ∈ Z) : p u y = p v y := by
      simp only [p,bids,slot_eq _ hy,spare_near A old hy,e _ (subset_near _ _ _ hy)]
    have here : x ∈ Z := subset_near _ _ _ hx
    change (if x ∈ U u then keep N (p u) x else resultColor N A draw r u x) =
      (if x ∈ U v then keep N (p v) x else resultColor N A draw r v x)
    simp only [slot_eq _ here,keep_near (B:=B) bid_eq hx,old _ (subset_near _ _ _ here)]

end
end PCF
