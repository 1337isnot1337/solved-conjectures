import Conjectures.EightCycleBorder

namespace EightCycle.Shifts
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
variable [Fintype K] [Field F]

variable {v : K → F} {A : Mat K F}

theorem row (h : A ∈ space v) (i : Option K) : dot (fun j => A (i,j)) v = 0 := by
  obtain ⟨B,rfl⟩ := mem_space.mp h
  simp [fill,dot,border]

theorem column (h : A ∈ space v) (j : Option K) : dot (fun i => A (i,j)) v = 0 := by
  obtain ⟨B,rfl⟩ := mem_space.mp h
  cases j with
  | some j => simp [fill,dot,border]
  | none =>
    simp only [fill,dot,border,neg_mul,sum_neg_distrib,neg_neg,sum_mul]
    rw [sum_comm]
    simp only [mul_right_comm _ (v _) (v _),add_neg_cancel]

theorem zero_left (h : A ∈ space v) (y : K → F) : pairing A v y = 0 := by
  simp only [pairing,column h]
  simp [dot]

theorem transpose (B : Mat K F) (x y : K → F) :
    pairing B x y = pairing (fun z => B z.swap) y x := by
  simp only [pairing,dot,Prod.swap,add_mul,sum_add_distrib,sum_mul]
  rw [sum_comm (f:=fun j i => B (some i,some j) * x i * y j)]
  simp only [mul_right_comm _ (x _) (y _)]
  abel

theorem zero_right (h : A ∈ space v) (x : K → F) : pairing A x v = 0 := by
  rw [transpose]
  unfold pairing
  simp only [Prod.swap,row h]
  simp [dot]

theorem pair_add (A B : Mat K F) (x y : K → F) :
    pairing (A+B) x y = pairing A x y + pairing B x y := by
  simp only [pairing,dot,Pi.add_apply,add_mul,sum_add_distrib]
  abel

theorem different {w : K → F} (h : v ≠ w) : ¬ space v ≤ space w := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let B : K × K → F := fun z => if z.2 = i then 1 else 0
  intro hle
  have hm : fill v B ∈ space v := mem_space.mpr ⟨B,rfl⟩
  have hr := row (hle hm) (some i)
  simp [fill,dot,border,B,ite_mul,neg_add_eq_zero] at hr
  exact hi hr

end
end EightCycle.Shifts
