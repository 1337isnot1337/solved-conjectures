import Conjectures.PCFTestDefs
import Conjectures.PCFLocalGraph

/-! Keeping a proposal needs one neighborhood. Computing bids
needs the available lists from one neighborhood as well. -/

namespace PCF
open Finset
open scoped Classical
noncomputable section

variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {B : Finset (Finset V)} {S : Finset V}
  {draw : V → W → Option C} {R r J : ℕ} {u v : V → Bundle V C W R} {x y : V}

omit [Fintype V] in
theorem test_neighbor (B : Finset (Finset V)) (hx : x ∈ S) (hy : y ∈ N x) :
    y ∈ near N B S :=
  mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨x,hx,hy⟩))

omit [Fintype V] [Fintype C] in
theorem keep_near {f g : V → Option C}
    (eq : ∀ x ∈ near N B S, f x = g x) (hx : x ∈ S) :
    keep N f x = keep N g x := by
  have fx := eq _ (subset_near _ _ _ hx)
  have h : (∀ y ∈ N x, f y ≠ f x) ↔ ∀ y ∈ N x, g y ≠ g x := by
    refine forall_congr' fun y => forall_congr' fun hy => ?_
    rw [fx,eq _ (test_neighbor B hx hy)]
  simp only [keep,h]
  rw [fx]

omit [Fintype V] [Fintype C] in
theorem spare_near (A : V → Finset C) {f g : V → Option C}
    (eq : ∀ x ∈ near N B S, f x = g x) (hx : x ∈ S) :
    spare N A f x = spare N A g x := by
  have e : used (A x) f (N x) = used (A x) g (N x) := by
    refine filter_congr fun c _ => ?_
    exact ⟨fun ⟨y,hy,fy⟩ => ⟨y,hy,(eq _ (test_neighbor B hx hy)).symm.trans fy⟩,
      fun ⟨y,hy,gy⟩ => ⟨y,hy,(eq _ (test_neighbor B hx hy)).trans gy⟩⟩
  rw [spare,spare,e]

omit [Fintype V] [Fintype C] in
theorem first_near (draw : V → W → Option C)
    (eq : ∀ x ∈ near N B S, u x = v x) (hx : x ∈ S) :
    keep N (proposals draw (fun x => (u x).1)) x =
      keep N (proposals draw (fun x => (v x).1)) x := by
  apply keep_near (B:=B) _ hx
  intro y hy
  simp [proposals,eq _ hy]

end
end PCF
