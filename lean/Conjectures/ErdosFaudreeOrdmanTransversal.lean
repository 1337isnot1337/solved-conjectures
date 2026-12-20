import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.LinearCombination

/-! Blow up once more by a factor congruent to one modulo d!.
Differences of any two of the d slopes are units, so pairs still
determine a unique transversal. Consecutive allowed factors have
bounded gaps. -/

namespace ErdosFaudreeOrdmanRectangle.Lift
noncomputable section
open scoped Classical

variable {V : Type} [Fintype V]

def factor (V : Type) [Fintype V] (k : ℕ) := (Fintype.card V).factorial * k + 1

instance (k : ℕ) : NeZero (factor V k) := ⟨by unfold factor; omega⟩

def slope (k : ℕ) (u : V) : ZMod (factor V k) := ((Fintype.equivFin V u).val : ℕ)

theorem unit_of_lt (k : ℕ) {u v : V}
    (lt : (Fintype.equivFin V v).val < (Fintype.equivFin V u).val) :
    IsUnit (slope k u - slope k v) := by
  unfold slope
  rw [← Nat.cast_sub lt.le,ZMod.isUnit_iff_coprime]
  have d := Nat.dvd_factorial (Nat.sub_pos_of_lt lt)
    ((Nat.sub_le _ _).trans (Fintype.equivFin V u).isLt.le)
  exact (Nat.coprime_add_iff_right (dvd_mul_of_dvd_left d k)).mpr (Nat.coprime_one_right _)

theorem slope_unit (k : ℕ) {u v : V} (ne : u ≠ v) : IsUnit (slope k u - slope k v) := by
  have h : (Fintype.equivFin V v).val ≠ (Fintype.equivFin V u).val :=
    fun e => ne ((Fintype.equivFin V).injective (Fin.ext e)).symm
  rcases lt_or_gt_of_ne h with lt|lt
  · exact unit_of_lt k lt
  rw [← neg_sub]
  exact (unit_of_lt k lt).neg

abbrev Line (V : Type) [Fintype V] (k : ℕ) := ZMod (factor V k) × ZMod (factor V k)

def point (k : ℕ) (l : Line V k) (u : V) := slope k u * l.1 + l.2

theorem line_pair (k : ℕ) {u v : V} (ne : u ≠ v) (x y : ZMod (factor V k)) :
    ∃! l : Line V k, point k l u = x ∧ point k l v = y := by
  let f (l : Line V k) := (point k l u, point k l v)
  have inj : Function.Injective f := by
    intro a b h
    have hu : point k a u = point k b u := congrArg Prod.fst h
    have hv : point k a v = point k b v := congrArg Prod.snd h
    unfold point at hu hv
    have eq : a.1 = b.1 := by
      apply (slope_unit k ne).mul_right_cancel
      linear_combination hu - hv
    rw [eq] at hu
    exact Prod.ext eq (add_left_cancel hu)
  obtain ⟨l,hl⟩ := (Finite.surjective_of_injective inj) (x,y)
  refine ⟨l,⟨congrArg Prod.fst hl,congrArg Prod.snd hl⟩,?_⟩
  intro a ha
  exact inj ((show f a = (x,y) from Prod.ext ha.1 ha.2).trans hl.symm)

end
end ErdosFaudreeOrdmanRectangle.Lift
