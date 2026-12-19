import Conjectures.PostageCopies

namespace Postage.Place
open Finset
noncomputable section

variable {h n m k K O d t s Q : ℕ} {pos : Bool} {A : Finset ℤ}
  {S T X Y : Type} [Fintype S] [Fintype T] [Fintype X] [Fintype Y]


theorem meets_bound (x : Fin h → Fin t) :
    num (fun y : Fin h → Fin t => Meet x y) ≤ h^2 * t^(h-1) := by
  let g (y : Fin h → Fin t) (p : Fin h × Fin h) := y p.2 = x p.1
  have hh (p : Fin h × Fin h) : num (fun y => g y p) ≤ t^(h-1) := by
    simpa [g] using fixed_num p.2 (x p.1)
  refine (num_mono (q:=fun y => ∃ p, g y p) ?_).trans ((num_ex g).trans ?_)
  · rintro y ⟨i,j,he⟩
    exact ⟨(i,j),he.symm⟩
  simpa [sq] using sum_max hh

theorem join_overlap (C : Seed pos h n A) (u : Copies C t) :
    num (fun v => Meet (join C u) (join C v)) ≤ n * (h^2 * t^(h-1)) := by
  have hn : Fintype.card (Index C) ≤ n := Nat.le.intro (index_size C)
  rw [num_pair]
  refine le_trans (sum_max (b:=h^2*t^(h-1)) ?_) (Nat.mul_le_mul_right _ hn)
  intro w
  refine (num_mono ?_).trans (meets_bound u.2)
  rintro y ⟨i,j,he⟩
  exact ⟨i,j,congrArg Prod.snd he⟩

theorem scarce (hh : 0 < h) (ht : n*(n*h^2) ≤ t) :
    n*(n*(h^2*t^(h-1))) ≤ t^h := by
  rw [← mul_assoc n (h^2),← mul_assoc]
  exact (Nat.mul_le_mul_right _ ht).trans_eq
    (by rw [← pow_succ',Nat.sub_add_cancel hh])

def plan (C : Seed pos h n A) (hh : 0 < h) (ht : n*(n*h^2) ≤ t) (ht' : 0 < t) :
    Plan pos h n (Copies C t) (Labels A t) where
  K := t^h
  O := n*(h^2*t^(h-1))
  d := C.bad.card
  posK := pow_pos ht' _
  mark := initial
  team := join C
  score u := u.1.val.val
  allowed hp a := C.allowed hp _ a.1.property
  size := copies_size C t
  scarce := scarce hh ht
  below u := u.1.val.isLt
  value := join_sum C
  recover := join_unique C
  fiber := copies_bound C
  nearby := join_overlap C

end
end Postage.Place
