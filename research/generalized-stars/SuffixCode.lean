import SuffixObstruction
import Mathlib.LinearAlgebra.Vandermonde

/-! # Finite-field evaluation codes for the prefix lower bound -/

namespace Stars
open Finset

/-- Evaluate all polynomials with i coefficients at r distinct field elements.
Every choice of i coordinates gives a nonsingular Vandermonde matrix.
This includes the empty coefficient vector when i = 0. -/
theorem polynomial_code {B : Type*} [Field B] [Fintype B] {r : ℕ}
    (i : ℕ) (hi : i ≤ r) (enough : r ≤ Fintype.card B) :
    ∃ C : Finset (Fin r → B), C.card = (Fintype.card B) ^ i ∧
      ∀ S : Finset (Fin r), S.card = i → ∀ x ∈ C, ∀ y ∈ C, Agree S x y → x = y := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin r) (β := B) (by simpa using enough)
  let eval (p : Fin i → B) (j : Fin r) := ∑ k : Fin i, p k * a j ^ k.val
  have unique (S : Finset (Fin r)) (size : S.card = i) (p q : Fin i → B)
      (same : Agree S (eval p) (eval q)) : p = q := by
    apply sub_eq_zero.mp
    apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero
      (a.injective.comp (S.orderEmbOfFin size).injective)
    intro j
    simp only [Function.comp_apply, Pi.sub_apply, sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr (same _ (S.orderEmbOfFin_mem size j))
  obtain ⟨S, _, size⟩ := exists_subset_card_eq
    (show i ≤ (univ : Finset (Fin r)).card by simpa using hi)
  have inj : Function.Injective eval := by
    intro p q eq
    exact unique S size p q (fun j _ => congrFun eq j)
  let f : (Fin i → B) ↪ (Fin r → B) := ⟨eval, inj⟩
  refine ⟨univ.map f, by simp, ?_⟩
  intro T card x hx y hy same
  obtain ⟨p, _, rfl⟩ := mem_map.mp hx
  obtain ⟨q, _, rfl⟩ := mem_map.mp hy
  exact congrArg f (unique T card p q same)

end Stars
