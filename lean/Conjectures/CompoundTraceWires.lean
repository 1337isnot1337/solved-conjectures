import Conjectures.CompoundTracePatch
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable {a b : J ↪ I} {s t : Finset J} {j₀ : J}


def wires (E : I → I → ℝ) (a b : J ↪ I) (s : Finset J) (i k : I) :=
  E i k + ∑ j ∈ s, if (i,k) = (a j,b j) then 1 else 0

omit [DecidableEq J] in
theorem wires_nil (E : I → I → ℝ) (a b : J ↪ I) : wires E a b ∅ = E := by
  funext i k
  simp [wires]

theorem wires_cons (E : I → I → ℝ) (a b : J ↪ I) (hj : j₀ ∉ s) :
    wires E a b (insert j₀ s) = wire (wires E a b s) (a j₀) (b j₀) := by
  funext i k
  simp only [wires,wire,sum_insert hj]
  ring

omit [DecidableEq J] in
theorem wires_pos (hE : Positive E) (a b : J ↪ I) (s : Finset J) :
    Positive (wires E a b s) :=
  fun i k => add_nonneg (hE i k) (sum_nonneg fun _ _ => by split <;> norm_num)

theorem seen {a : J ↪ I} (hj : j₀ ∉ s) (ha : ∀ j ∈ insert j₀ s, a j ∈ R) :
    ∀ j ∈ s, a j ∈ R.erase (a j₀) := by
  intro j h
  exact mem_erase.mpr ⟨fun he => hj (a.injective he ▸ h),ha _ (mem_insert_of_mem h)⟩

theorem wires_sum (E : I → I → ℝ) (r c : I → ℝ)
    (ha : ∀ j ∈ s, a j ∈ R) (hb : ∀ j ∈ s, b j ∈ C) :
    Z (wires E a b s) r c R C =
      ∑ X ∈ s.powerset, Z E r c (R \ X.map a) (C \ X.map b) := by
  induction s using Finset.induction_on generalizing R C with
  | empty => simp [wires_nil]
  | @insert j s hj ih =>
    rw [wires_cons _ _ _ hj,attach _ (ha _ (mem_insert_self _ _)) (hb _ (mem_insert_self _ _)),
      ih (R:=R) (C:=C) (fun _ h => ha _ (mem_insert_of_mem h))
        (fun _ h => hb _ (mem_insert_of_mem h)),ih (seen hj ha) (seen hj hb),
      sum_powerset_insert hj]
    simp only [map_insert,free_eq]

end
end CompoundTrace
