import Conjectures.EightCycleLines

namespace EightCycle.Shifts.System
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
variable [Field F] [AddCommGroup M] [Module F M] [Fintype M]
  (S : System C F M D R) {i j h : C} {x y z : M × M} {a b' : M}

theorem difference (i j : C) (x : M × M) :
    S.proj j x - S.proj i x = (S.code i - S.code j) • x.1 := by
  change x.2 - _ - (x.2 - _) = _
  rw [sub_sub_sub_cancel_left,sub_smul]

theorem solve_two (hne : i ≠ j) (a b : M) :
    ∃ z, S.proj i z = a ∧ S.proj j z = b := by
  let x := (S.code i - S.code j)⁻¹ • (b-a)
  let z := (x, a + S.code i • x)
  have hi : S.proj i z = a := add_sub_cancel_right _ _
  refine ⟨z,hi,?_⟩
  suffices S.proj j z - S.proj i z = b - S.proj i z from sub_left_inj.mp this
  rw [S.difference,hi]
  exact smul_inv_smul₀ (sub_ne_zero.mpr (S.injective.ne hne)) _

variable {S}

theorem recover (hne : i ≠ j) (hx : S.proj i x = S.proj i y)
    (hy : S.proj j x = S.proj j y) : x = y := by
  have hs := S.difference i j x
  rw [hx,hy,S.difference] at hs
  have ha : y.1 = x.1 := smul_right_injective M (sub_ne_zero.mpr (S.injective.ne hne)) hs
  change x.2 - S.code i • x.1 = y.2 - S.code i • y.1 at hx
  rw [ha] at hx
  exact Prod.ext ha.symm (sub_left_inj.mp hx)

theorem extrapolate (hne : i ≠ j) (hi : S.proj i x ∈ S.U h) (hj : S.proj j x ∈ S.U h)
    (k : C) : S.proj k x ∈ S.U h := by
  have hu := (S.U h).sub_mem hj hi
  rw [difference,(S.U h).smul_mem_iff (sub_ne_zero.mpr (S.injective.ne hne))] at hu
  rw [← (S.U h).sub_mem_iff_left hi,difference]
  exact (S.U h).smul_mem _ hu

theorem pin (hne : i ≠ j) (hx : S.proj i x = S.proj i y) (hy : x-y ∈ S.line j) : x = y :=
  recover hne hx (across hy)

def jump (S : System C F M D R) (i j : C) (a : M) :=
  S.shift j ((S.code j - S.code i)⁻¹ • a)

theorem jump_eq (hne : i ≠ j) (hx : x ∈ S.line j) (he : S.proj i x = a) :
    S.jump i j a = x := by
  unfold jump
  rw [← he,← normalized hx,proj_shift,inv_smul_smul₀
    (sub_ne_zero.mpr (S.injective.ne hne.symm))]

end
end EightCycle.Shifts.System
