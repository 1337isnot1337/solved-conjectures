import Conjectures.EightCycleRamsey
import Conjectures.EightCycleInterpolation

namespace EightCycle.Shifts.System
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
variable [Field F] [AddCommGroup M] [Module F M] [Fintype M]
  (S : System C F M D R) {i j h : C} {x y z : M × M} {a b' : M}

def Bridge (i : C) (g : (M × M) × (M × M) → K) (c : K) (x y : M × M) :=
  ∃ j r, r ∈ S.line j ∧ x-y-r ∈ S.line i ∧ (g (x-r,y) = c ∨ g (x,y+r) = c)

variable {S} {g : (M × M) × (M × M) → K} {c : K}

theorem Bridge.diff (h : S.Bridge i g c x y) :
    ∃ j, S.proj i x - S.proj i y ∈ S.U j := by
  obtain ⟨j,r,hr,he,_⟩ := h
  rw [← map_sub,across he]
  exact ⟨j,inside hr i⟩

theorem Bridge.same (h : S.Bridge i g c x y) (he : S.proj i x = S.proj i y) :
    x-y ∈ S.line i := by
  obtain ⟨j,r,hr,ht,_⟩ := h
  by_cases hn : i = j
  · subst j
    simpa only [sub_add_cancel] using (S.line i).add_mem ht hr
  have hz : S.proj i r = S.proj i 0 := by rw [← across ht,map_sub,he,sub_self,map_zero]
  have hr' : r = 0 := recover hn hz (hr.2.trans (map_zero _).symm)
  simpa only [hr',sub_zero] using ht

theorem Bridge.list (h : S.Bridge i g c x y) (he : S.proj i x - S.proj i y = a)
    (ha : a ≠ 0) {H : Finset C} (hh : ∀ j ∉ H, a ∉ S.U j) :
    ∃ j ∈ H, g (x-S.jump i j a,y) = c ∨ g (x,y+S.jump i j a) = c := by
  obtain ⟨j,r,hr,ht,hg⟩ := h
  have hp : S.proj i r = a := by rw [← across ht,map_sub,he]
  have hs : i ≠ j := by
    rintro rfl
    exact ha (hp.symm.trans hr.2)
  refine ⟨j,?_,?_⟩
  · by_contra hj
    exact hh j hj (hp ▸ inside hr i)
  · rwa [jump_eq hs hr hp]

end
end EightCycle.Shifts.System
