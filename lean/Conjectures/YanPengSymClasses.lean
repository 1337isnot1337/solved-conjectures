import Conjectures.YanPengSymDefs

/-! Changing one label alters the count of equal-label pairs by twice
the change in the number of other vertices with the given label. -/

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t q : ℕ}
  {G : Graph V} {F : Graph (Fin t)} {p p' : V → V} {W U e : Finset V} {x y : V}

theorem size_insert (hx : x ∉ U) (p : V → V) (y : V) :
    labelSize (insert x U) p y = labelSize U p y + if p x = p y then 1 else 0 := by
  unfold labelSize
  by_cases h : p x = p y
  · rw [filter_insert,ite_eq_left h,ite_eq_left h,card_insert_of_notMem]
    exact fun a => hx (mem_filter.mp a).1
  simp [filter_insert,h]

theorem concentration_insert (hx : x ∉ U) (p : V → V) :
    concentration (insert x U) p = concentration U p + 2*labelSize U p x + 1 := by
  have s : (∑ y ∈ U, if p x = p y then 1 else 0) = labelSize U p x := by
    unfold labelSize
    rw [← sum_filter]
    simp [eq_comm]
  rw [concentration,sum_insert hx,size_insert hx,ite_eq_left rfl,
    sum_congr rfl (fun y _ => size_insert hx p y),sum_add_distrib,s,concentration]
  omega

theorem concentration_agree (eq : ∀ z ∈ U, p' z = p z) :
    concentration U p' = concentration U p := by
  apply sum_congr rfl
  intro i hi
  unfold labelSize
  rw [eq i hi,filter_congr (fun j hj => by rw [eq j hj])]

theorem concentration_increases (hx : x ∈ U) (diff : p x ≠ p y)
    (tie : labelSize U p x ≤ labelSize U p y)
    (move : p' x = p y) (eq : ∀ z, z ≠ x → p' z = p z) :
    concentration U p < concentration U p' := by
  let D := U.erase x
  have off : x ∉ D := notMem_erase _ _
  have union : insert x D = U := insert_erase hx
  rw [← union,size_insert off,size_insert off,ite_eq_left rfl,ite_eq_right diff] at tie
  have same := fun z (hz : z ∈ D) => eq z (mem_erase.mp hz).1
  have size : labelSize D p' x = labelSize D p y := by
    unfold labelSize
    rw [move,filter_congr (fun j hj => by rw [same j hj])]
  rw [← union,concentration_insert off,concentration_insert off,concentration_agree same,size]
  omega

end
end YanPengSparsePerfection.Turan
