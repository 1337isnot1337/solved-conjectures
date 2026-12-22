import Conjectures.CompoundTraceBlock

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}


open Function.Embedding

variable (x y : K ↪ I) (u v : K ↪ J)

omit [Fintype K] [DecidableEq K] in
theorem remaining (X Y : Finset K) :
    (univ \ X.map (x.trans (inl : I ↪ I ⊕ J))) \ Y.map (u.trans inr) =
      (univ \ X.map x).disjSum (univ \ Y.map u) := by
  ext (a|b) <;> simp [mem_map]

omit [Fintype K] [DecidableEq K] in
theorem remaining' (X Y : Finset K) :
    (univ \ Y.map (u.trans (inr : J ↪ I ⊕ J))) \ X.map (x.trans inl) =
      (univ \ X.map x).disjSum (univ \ Y.map u) := by
  ext (a|b) <;> simp [mem_map]

def connect (E : I → I → ℝ) (A : J → J → ℝ) :=
  wires (block E A) (u.trans inr) (y.trans inl) univ

theorem multiply (E : I → I → ℝ) (A : J → J → ℝ) :
    transfer (connect y u E A) (x.trans inl) (v.trans inr) =
      transfer E x y * transfer A u v := by
  ext X Y
  rw [Matrix.mul_apply,transfer,Matrix.of_apply,connect]
  have hr (i : K) (_ : i ∈ univ) :
      (u.trans (inr : J ↪ I ⊕ J)) i ∈ univ \ X.map (x.trans inl) := by simp [mem_map]
  have hc (i : K) (_ : i ∈ univ) :
      (y.trans (inl : I ↪ I ⊕ J)) i ∈ univ \ Y.map (v.trans inr) := by simp [mem_map]
  rw [wires_sum _ _ _ hr hc,powerset_univ]
  apply sum_congr rfl
  intro B _
  rw [remaining x u,remaining' y v]
  exact block_prod E A _ _ _ _

end
end CompoundTrace
