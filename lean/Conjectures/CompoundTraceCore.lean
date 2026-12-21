import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Permanent

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}


/-- A matching in a bipartite graph, with rows and columns in two copies
of the same ambient type. -/
structure Fits (R C : Finset I) (M : Finset (I × I)) : Prop where
  sub : M ⊆ R ×ˢ C
  row : ∀ {i j k}, (i,j) ∈ M → (i,k) ∈ M → j = k
  col : ∀ {i j k}, (i,j) ∈ M → (k,j) ∈ M → i = k

def family (R C : Finset I) := (R ×ˢ C).powerset.filter (Fits R C)

omit [DecidableEq I] in
theorem mem_family : M ∈ family R C ↔ Fits R C M := by
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr h.sub,h⟩⟩

omit [DecidableEq I] in
theorem Fits.cell (h : Fits R C M) (hij : (i,j) ∈ M) : i ∈ R ∧ j ∈ C :=
  mem_product.mp (h.sub hij)

def rows (M : Finset (I × I)) := M.image Prod.fst
def cols (M : Finset (I × I)) := M.image Prod.snd

theorem mem_rows : i ∈ rows M ↔ ∃ j, (i,j) ∈ M := by simp [rows]
theorem mem_cols : j ∈ cols M ↔ ∃ i, (i,j) ∈ M := by simp [cols]

theorem Fits.rows_sub (h : Fits R C M) : rows M ⊆ R := by
  intro i hi
  obtain ⟨j,hj⟩ := mem_rows.mp hi
  exact (h.cell hj).1

theorem Fits.cols_sub (h : Fits R C M) : cols M ⊆ C := by
  intro j hj
  obtain ⟨i,hi⟩ := mem_cols.mp hj
  exact (h.cell hi).2

def weight (E : I → I → ℝ) (r c : I → ℝ) (R C : Finset I) (M : Finset (I × I)) : ℝ :=
  (∏ p ∈ M, E p.1 p.2) * (∏ i ∈ R \ rows M, r i) * ∏ j ∈ C \ cols M, c j

/-- Sum of products of edge weights and the weights of unmatched vertices. -/
def Z (E : I → I → ℝ) (r c : I → ℝ) (R C : Finset I) : ℝ :=
  ∑ M ∈ family R C, weight E r c R C M

def Positive (E : I → I → ℝ) := ∀ i j, 0 ≤ E i j

theorem nonneg (hE : Positive E) (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j) (R C : Finset I) :
    0 ≤ Z E r c R C :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => hE _ _)
    (prod_nonneg fun _ _ => hr _)) (prod_nonneg fun _ _ => hc _)

end
end CompoundTrace
