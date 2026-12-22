import Conjectures.CompoundTraceUnwire
import Mathlib.LinearAlgebra.Matrix.Trace

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}


/-- Entry indexed by the sets of omitted input and output vertices. -/
def transfer (E : I → I → ℝ) (a b : J ↪ I) : Matrix (Finset J) (Finset J) ℝ :=
  Matrix.of fun X Y => Z E 0 0 (univ \ X.map a) (univ \ Y.map b)

omit [Fintype J] [DecidableEq J] in
theorem transfer_nn (hE : Positive E) (a b : J ↪ I) (X Y : Finset J) :
    0 ≤ transfer E a b X Y :=
  nonneg hE (fun _ => le_rfl) (fun _ => le_rfl) _ _

def scaledSum (A : Matrix I I ℝ) (d : I → ℝ) := ∑ i, ∑ j, d i * (d j)⁻¹ * A i j

theorem trace_eq (E : I → I → ℝ) (a b : J ↪ I) :
    (transfer E a b).trace = Z (wires E a b univ) 0 0 univ univ := by
  rw [wires_sum _ _ _ (fun _ _ => mem_univ _) (fun _ _ => mem_univ _),powerset_univ]
  rfl

theorem scaled_eq (E : I → I → ℝ) (a b : J ↪ I) (z : J → ℝ) :
    scaledSum (transfer E a b) (fun X => ∏ j ∈ X, z j) =
      Z E (fill a univ z) (fill b univ z⁻¹) univ univ := by
  rw [fill_rows _ _ _ (fun _ _ => mem_univ _),powerset_univ]
  apply sum_congr rfl
  intro X _
  rw [fill_cols _ _ _ (fun _ _ => mem_univ _),powerset_univ,mul_sum]
  simp only [Pi.inv_apply,prod_inv_distrib,transfer,Matrix.of_apply,mul_assoc]

theorem scaling (hE : Positive E) (a b : J ↪ I) {ε : ℝ} (he : 0 < ε) :
    ∃ d : Finset J → ℝ, (∀ X, 0 < d X) ∧
      scaledSum (transfer E a b) d ≤ 2^Fintype.card J * (transfer E a b).trace + ε := by
  obtain ⟨z,hz,hv⟩ := unfurl hE a b univ (R:=univ) (C:=univ) (r:=0) (c:=0)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) he
  refine ⟨fun X => ∏ j ∈ X, z j,fun X => prod_pos (fun j _ => hz j),?_⟩
  rw [scaled_eq,trace_eq]
  simpa only [zero_add,card_univ] using hv

end
end CompoundTrace
