import Conjectures.CompoundTraceOpening
import Conjectures.CompoundTraceWires

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable {a b : J ↪ I} {s t : Finset J} {j₀ : J}


def fill (a : J ↪ I) (s : Finset J) (z : J → ℝ) (i : I) :=
  ∑ j ∈ s, if i = a j then z j else 0

omit [DecidableEq J] in
theorem fill_none (a : J ↪ I) (z : J → ℝ) : fill a ∅ z = 0 := by
  funext i
  simp [fill]

omit [DecidableEq J] in
theorem fill_miss (a : J ↪ I) (z : J → ℝ) (hj : j₀ ∉ s) :
    fill a s z (a j₀) = 0 := by
  apply sum_eq_zero
  intro j h
  have hn : j₀ ≠ j := by rintro rfl; exact hj h
  simp [hn]

theorem fill_insert (a : J ↪ I) (z : J → ℝ) (hj : j₀ ∉ s) :
    fill a (insert j₀ s) z = put (fill a s z) (a j₀) (z j₀) := by
  funext i
  rw [put]
  by_cases he : i = a j₀
  · rw [he,ite_eq_left rfl]
    unfold fill
    rw [sum_insert hj,ite_eq_left rfl]
    exact add_eq_left.mpr (fill_miss a z hj)
  simp [fill,sum_insert hj,he]

omit [DecidableEq J] in
theorem fill_eq (a : J ↪ I) {z w : J → ℝ} (he : ∀ j ∈ s, z j = w j) :
    fill a s z = fill a s w := by
  funext i
  exact sum_congr rfl (fun j hj => by rw [he j hj])

theorem fill_rows (E : I → I → ℝ) (c : I → ℝ) (z : J → ℝ) (ha : ∀ j ∈ s, a j ∈ R) :
    Z E (fill a s z) c R C =
      ∑ X ∈ s.powerset, (∏ j ∈ X, z j) * Z E 0 c (R \ X.map a) C := by
  induction s using Finset.induction_on generalizing R with
  | empty => simp [fill_none]
  | @insert j s hj ih =>
    rw [fill_insert a z hj,
      row_change (ha _ (mem_insert_self _ _)) (fill_miss a z hj) (put_else _ _ _),
      put_self,ih (R:=R) (fun _ h => ha _ (mem_insert_of_mem h)),ih (seen hj ha),
      sum_powerset_insert hj,mul_sum]
    congr 1
    apply sum_congr rfl
    intro X hX
    have hx : j ∉ X := fun h => hj (mem_powerset.mp hX h)
    rw [map_insert,free_eq,prod_insert hx,mul_assoc]

theorem fill_cols (E : I → I → ℝ) (r : I → ℝ) (z : J → ℝ) (hb : ∀ j ∈ s, b j ∈ C) :
    Z E r (fill b s z) R C =
      ∑ X ∈ s.powerset, (∏ j ∈ X, z j) * Z E r 0 R (C \ X.map b) := by
  simp only [transpose E]
  exact fill_rows (Function.swap E) r z hb

end
end CompoundTrace
