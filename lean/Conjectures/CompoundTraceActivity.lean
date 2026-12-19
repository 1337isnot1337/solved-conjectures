import Conjectures.CompoundTraceCompounds
import Conjectures.CompoundTraceMatching

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}

omit [Fintype I] in
theorem scale_perfect (E : I → I → ℝ) (R C : Finset I) (s : ℝ) :
    perfect (fun i j => s * E i j) R C = perfect E R C * s ^ R.card := by
  rw [perfect_sum,perfect_sum,sum_mul]
  refine sum_congr rfl fun e _ => ?_
  have he : C.card = R.card := by simpa using Fintype.card_congr e
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,he,mul_comm]

def boundary (a : J ↪ I) := fill a univ (fun _ => 1)

omit [DecidableEq J] [Fintype I] in
theorem boundary_nn (a : J ↪ I) (i : I) : 0 ≤ boundary a i :=
  sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl

theorem retained (a : J ↪ I) (X : Finset J) :
    (univ \ X.map a).card = (Fintype.card I - Fintype.card J) + (degree X).val := by
  change _ = _ + (univ \ X).card
  have h := Fintype.card_le_of_injective _ a.injective
  have hx := card_le_univ X
  rw [card_sdiff_of_subset (subset_univ _),card_map,card_univ,
    card_sdiff_of_subset (subset_univ _),card_univ]
  omega

theorem activity (E : I → I → ℝ) (a b : J ↪ I) (s : ℝ) :
    (series E (boundary a) (boundary b) univ univ).eval s =
    ∑ X, (∑ Y, transfer E a b X Y) *
      s ^ (Fintype.card I - Fintype.card J + (degree X).val) := by
  rw [eval_series]
  unfold boundary
  rw [fill_rows _ _ _ (fun _ _ => mem_univ _),powerset_univ]
  refine sum_congr rfl fun X _ => ?_
  rw [prod_const_one,one_mul,fill_cols _ _ _ (fun _ _ => mem_univ _),powerset_univ,sum_mul]
  refine sum_congr rfl fun Y _ => ?_
  rw [prod_const_one,one_mul,← retained a X]
  exact scale_perfect E (univ \ X.map a) (univ \ Y.map b) s

end
end CompoundTrace
