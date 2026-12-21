import Conjectures.EightCycleSpaces

namespace EightCycle.Shifts.System
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
variable [Field F] [AddCommGroup M] [Module F M] [Fintype M]
  (S : System C F M D R) {i j h : C} {x y z : M × M} {a b' : M}

def shift (i : C) (a : M) : M × M := (a,S.code i • a)

def proj (i : C) : M × M →+ M where
  toFun := fun w => w.2 - S.code i • w.1
  map_zero' := by simp
  map_add' x y := by simp only [Prod.snd_add,Prod.fst_add,smul_add];abel

theorem proj_shift (i j : C) (a : M) :
    S.proj i (S.shift j a) = (S.code j - S.code i) • a :=
  (sub_smul _ _ _).symm

def line (i : C) : AddSubgroup (M × M) where
  carrier := {x | x.1 ∈ S.U i ∧ S.proj i x = 0}
  zero_mem' := ⟨(S.U i).zero_mem, map_zero _⟩
  add_mem' := fun hx hy => ⟨(S.U i).add_mem hx.1 hy.1, by rw [map_add,hx.2,hy.2,add_zero]⟩
  neg_mem' := fun hx => ⟨(S.U i).neg_mem hx.1, by rw [map_neg,hx.2,neg_zero]⟩

variable {S}

theorem shift_mem (ha : a ∈ S.U i) : S.shift i a ∈ S.line i :=
  ⟨ha,by rw [proj_shift,sub_self,zero_smul]⟩

theorem normalized (hx : x ∈ S.line i) : S.shift i x.1 = x := by
  have ht : x.2 - S.code i • x.1 = 0 := hx.2
  exact Prod.ext rfl (sub_eq_zero.mp ht).symm

theorem across (hx : x-y ∈ S.line i) : S.proj i x = S.proj i y := by
  rw [← sub_eq_zero,← map_sub]
  exact hx.2

theorem reverse (hx : x-y ∈ S.line i) : y-x ∈ S.line i := by
  simpa only [neg_sub] using (S.line i).neg_mem hx

theorem chain (hx : x-y ∈ S.line i) (hy : y-z ∈ S.line i) : x-z ∈ S.line i := by
  simpa only [sub_add_sub_cancel] using (S.line i).add_mem hx hy

theorem inside (hx : x ∈ S.line i) (j : C) : S.proj j x ∈ S.U i := by
  rw [← normalized hx,proj_shift]
  exact (S.U i).smul_mem _ hx.1

theorem projected (hx : x-y ∈ S.line i) (j : C) : S.proj j x - S.proj j y ∈ S.U i := by
  rw [← map_sub]
  exact inside hx j

end
end EightCycle.Shifts.System
