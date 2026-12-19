import Conjectures.EightCycleProjections
import Conjectures.EightCycleTally

namespace EightCycle.Shifts.System
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
variable [Field F] [AddCommGroup M] [Module F M] [Fintype M]
  (S : System C F M D R) {i j h : C} {x y z : M × M} {a b' : M}

variable {S}

theorem translate {A : Finset M} (ha : ∀ x ∈ A, x-a ∈ S.U i) : A.card ≤ D := by
  rw [← S.size i]
  exact pack (fun x => x-a) (fun x hx => mem_event.mpr (ha x hx))
    (fun _ _ _ _ he => sub_left_inj.mp he)

theorem single_coset {A : Finset (M × M)} (ha : ∀ x ∈ A, x-y ∈ S.line i) :
    A.card ≤ D := by
  rw [← S.size i]
  refine pack (fun x => (x-y).1) (fun x hx => mem_event.mpr (ha x hx).1) ?_
  intro x hx z hz h
  have ht := congrArg (S.shift i) h
  rw [normalized (ha _ hx),normalized (ha _ hz)] at ht
  exact sub_left_inj.mp ht

theorem intersection [Fintype F] (hne : i ≠ j) {A : Finset M}
    (ha : ∀ x ∈ A, x-a ∈ S.U i) (hb : ∀ x ∈ A, x-b' ∈ S.U j) :
    Fintype.card F * A.card ≤ D := by
  obtain ⟨u,hu,hv⟩ := IsConcreteLE.not_le_iff_exists.mp (S.different _ _ hne)
  rw [← S.size i,← card_univ,← card_product]
  refine pack (fun w : F × M => w.2-a + w.1 • u) ?_ ?_
  · rintro ⟨s,x⟩ hx
    exact mem_event.mpr ((S.U i).add_mem (ha _ (mem_product.mp hx).2) ((S.U i).smul_mem s hu))
  rintro ⟨s,x⟩ hx ⟨t,y⟩ hy he
  change x-a+s • u = y-a+t • u at he
  have ht : (s-t) • u ∈ S.U j := by
    have hid : (s-t) • u = (y-b') - (x-b') := by
      rw [sub_smul,sub_sub_sub_cancel_right]
      calc
        _ = (x-a+s • u) - t • u - (x-a) := by abel
        _ = _ := by rw [he];abel
    rw [hid]
    exact (S.U j).sub_mem (hb _ (mem_product.mp hy).2) (hb _ (mem_product.mp hx).2)
  have hst : s = t := by
    by_contra h
    exact hv (((S.U j).smul_mem_iff (sub_ne_zero.mpr h)).mp ht)
  subst t
  exact Prod.ext rfl (sub_left_inj.mp (add_right_cancel he))

end
end EightCycle.Shifts.System
