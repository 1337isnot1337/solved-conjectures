import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.List.Permutation
import Mathlib.Data.Fintype.Prod

/-!
# The Bressoud–Goulden unimodality conjecture

D. M. Bressoud and I. P. Goulden, *Constant term identities extending the q-Dyson theorem*,
Trans. Amer. Math. Soc. 291 (1985), 203–228, §3, pp. 215–216.

A tournament `T` on `{1, …, n}` is a set of ordered pairs such that, for `i ≠ j`,
`(i, j) ∈ T` if and only if `(j, i) ∉ T`; one writes `i → j` ("`i` beats `j`") if `(i, j) ∈ T`.
Let `M(a)` be the set of words with `a_i` letters `i`. For `W ∈ M(a)` and `i < j`, let
`W_{ij} = V₁ V₂ ⋯` be the subword of `W` formed by its letters `i` and `j`. The source defines

* `MAJ_T(W) = ∑_{i<j} MAJ_T(W_{ij})`, where `MAJ_T(W_{ij}) = ∑_k k · χ((V_{k+1}, V_k) ∈ T)`;
* `INV_T(W) = ∑_{i<j} INV_T(W_{ij})`, where `INV_T(W_{ij}) = ∑_{k<l} χ((V_l, V_k) ∈ T)`;

and conjectures (p. 216) that, for every tournament, the generating functions of both
statistics over `M(a)` are unimodal.

Below, the letters `1, …, n` are `0, …, n-1 : Fin n`.
-/

namespace BressoudGoulden

open Polynomial

/-- A tournament on `Fin n`: `T.beats x y` means `(x, y) ∈ T`, i.e. `x → y` ("`x` beats `y`");
every pair of distinct vertices is oriented exactly one way. -/
structure Tournament (n : ℕ) where
  beats : Fin n → Fin n → Bool
  irrefl : ∀ x, beats x x = false
  total : ∀ x y, x ≠ y → (beats x y = true ↔ beats y x = false)

/-- `M(a)`, the words with `a i` letters `i`: the distinct rearrangements of the sorted word. -/
def words {n : ℕ} (a : Fin n → ℕ) : Finset (List (Fin n)) :=
  ((List.finRange n).flatMap (fun i => List.replicate (a i) i)).permutations.toFinset

/-- `INV_T(V)` for a word `V = V₁ ⋯ V_r`: the number of pairs of positions `k < l` such that
`(V_l, V_k) ∈ T`, i.e. such that the later letter beats the earlier one. By recursion on `V`:
the pairs with `k = 1` (the later letters that beat `V₁`), then the pairs inside `V₂ ⋯ V_r`. -/
def invPair {n : ℕ} (T : Tournament n) : List (Fin n) → ℕ
  | [] => 0
  | x :: xs => xs.countP (fun y => T.beats y x) + invPair T xs

/-- `INV_T(W) = ∑_{i<j} INV_T(W_{ij})`, where `W_{ij}` is the subword of the letters `i, j`. -/
def inv {n : ℕ} (T : Tournament n) (w : List (Fin n)) : ℕ :=
  ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
    invPair T (w.filter (fun x => x = p.1 ∨ x = p.2))

/-- `MAJ_T(V)` for a word `V = V₁ ⋯ V_r`: `∑_{k=1}^{r-1} k · χ((V_{k+1}, V_k) ∈ T)`
(positions counted from `1`). -/
def majPair {n : ℕ} (T : Tournament n) (v : List (Fin n)) : ℕ :=
  ∑ k : Fin v.length, if h : k.val + 1 < v.length then
    (if T.beats (v.get ⟨k.val + 1, h⟩) (v.get k) = true then k.val + 1 else 0) else 0

/-- `MAJ_T(W) = ∑_{i<j} MAJ_T(W_{ij})`, where `W_{ij}` is the subword of the letters `i, j`. -/
def maj {n : ℕ} (T : Tournament n) (w : List (Fin n)) : ℕ :=
  ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
    majPair T (w.filter (fun x => x = p.1 ∨ x = p.2))

/-- The generating polynomial `∑_{W ∈ M(a)} q^{stat W}`. -/
noncomputable def genPoly {n : ℕ} (a : Fin n → ℕ) (stat : List (Fin n) → ℕ) : ℕ[X] :=
  ∑ w ∈ words a, X ^ stat w

/-- Unimodality of a polynomial with natural coefficients: the coefficients are weakly
increasing up to some index `c` and weakly decreasing from `c` on. -/
def Unimodal (p : ℕ[X]) : Prop :=
  ∃ c : ℕ, (∀ i j, i ≤ j → j ≤ c → p.coeff i ≤ p.coeff j) ∧
    (∀ i j, c ≤ i → i ≤ j → p.coeff j ≤ p.coeff i)

/-- The Bressoud–Goulden conjecture: for every tournament `T` and all multiplicities `a`,
the generating polynomials of `INV_T` and of `MAJ_T` over `M(a)` are unimodal. -/
def Conjecture : Prop :=
  ∀ (n : ℕ) (T : Tournament n) (a : Fin n → ℕ),
    Unimodal (genPoly a (inv T)) ∧ Unimodal (genPoly a (maj T))

end BressoudGoulden
