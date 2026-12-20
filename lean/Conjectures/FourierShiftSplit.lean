import Conjectures.FourierShiftBasic

/-! A new generator brings two disjoint old cosets into one new coset. -/

namespace FourierDim.Info.Shift
open Finset
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]
    {D E : Submodule (ZMod 2) G} {d : G}

theorem mass_translate (p : G → ℝ) (hd : d ∈ E) (x : G) :
    mass p E (x+d) = mass p E x := by
  refine sum_congr rfl fun y _ => ?_
  rw [sub_add_eq_sub_sub]
  have eq : y-x-d ∈ E ↔ y-x ∈ E :=
    ⟨fun h => by simpa only [sub_add_cancel] using E.add_mem h hd,fun h => E.sub_mem h hd⟩
  simp only [eq]

theorem merge {p : G → ℝ} (hp : Law p) (le : D ≤ E) (fresh : d ∉ D)
    (hd : d ∈ E) (x : G) : mass p D x + mass p D (x+d) ≤ mass p E x := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [sub_add_eq_sub_sub]
  by_cases a : y-x ∈ D
  · have b : y-x-d ∉ D := fun h => fresh (by simpa using D.sub_mem a h)
    rw [ite_eq_left a,ite_eq_right b,ite_eq_left (le a),add_zero]
  rw [ite_eq_right a,zero_add]
  by_cases b : y-x-d ∈ D
  · have c : y-x ∈ E := by simpa only [sub_add_cancel] using E.add_mem (le b) hd
    rw [ite_eq_left b,ite_eq_left c]
  rw [ite_eq_right b]
  split
  · exact hp.nn y
  · exact le_rfl

end
end FourierDim.Info.Shift
