import Conjectures.SudakovDegenerateRamsey.MainTheorem

/-!
# A subquadratic exponent for the Ramsey coefficient of degenerate graphs

For a finite simple graph `H`, `ramsey H` is the diagonal Ramsey number `r(H,H)`. A graph is
`d`-degenerate (`EvenPathPackings.DegenerateLE H d`) if every nonempty subgraph has a vertex of degree
at most `d`. Logarithms are binary.

* `exists_subquadratic_bound`: there is an absolute constant `C` such that for every `d ≥ 1` every
  `d`-degenerate graph `H` on `n ≥ 1` vertices satisfies `r(H,H) ≤ n 2^(C d^(3/2) (log (2d))²)`.
  `ramsey_le_subquadratic` has the explicit constant `C = 1.6 · 10²¹`.
* `ramsey_le_order`: with `h = ⌈log (d + 1)⌉`, `r(H,H) ≤ n 2^(C (d h² + h (d (log (2n))²)^(1/3)))`.
* `ramsey_le_maxDegree`: `r(H,H) ≤ n 2^(C (d h⁴ + h² √(d log (2Δ + 2))))` for maximum degree `Δ`.
* `ramsey_eq_rpow`, `ramsey_eq_rpow_of_log_cube`, `ramsey_eq_rpow_of_loglog`: `r(H,H) = n^(1+o(1))`
  if `d h³ = o(log n)`, if `d (log (2d))³ = o(log n)`, and if `n → ∞` and
  `d = o(log n / (log log n)³)`.
* `logb_ramsey_order`: `log r(H,H)` has the order of the degeneracy plus `log n` if the degeneracy is
  small compared with `log n`.
* `two_pow_degeneracy_lt`, `two_pow_lt_ramsey_complete`: lower bounds by a random colouring.
* `core_lemma`, `core_lemma_explicit`: the embedding of a small core with a reserve and a tuple
  estimate.

No published theorem is assumed. The conjecture of Sudakov, with an exponent linear in `d`, is not
proved here.
-/

namespace SudakovDegenerateRamsey

open EvenPathPackings (DegenerateLE degeneracy)

/-- **An exponent linear in `d` is necessary.** If `r(H,H) ≤ n 2^x` for every `d`-degenerate graph
`H` on `n ≥ 1` vertices, then `x > d/2 - 1 - log₂ (d + 1)`. -/
theorem linear_exponent_necessary {d : ℕ} (hd : 1 ≤ d) {x : ℝ}
    (h : ∀ H : SimpleGraph (Fin (d + 1)), DegenerateLE H d →
      (ramsey H : ℝ) ≤ (d + 1) * (2 : ℝ) ^ x) :
    (d : ℝ) / 2 - 1 - Real.logb 2 (d + 1) < x := by
  have hK : DegenerateLE (⊤ : SimpleGraph (Fin (d + 1))) d := fun S ⟨v, hv⟩ => ⟨v, hv, by
    have h1 : S.neighborSet v ⊆ {v}ᶜ := fun w hw => by
      simpa using (S.adj_sub hw).ne'
    refine (Set.ncard_le_ncard h1).trans ?_
    rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega⟩
  have h1 := h _ hK
  have h2 : (2 : ℝ) ^ d < 4 * (ramsey (⊤ : SimpleGraph (Fin (d + 1))) : ℝ) ^ 2 := by
    exact_mod_cast two_pow_lt_ramsey_complete hd
  have h3 : (2 : ℝ) ^ d < 4 * ((d + 1) * (2 : ℝ) ^ x) ^ 2 := h2.trans_le (by gcongr)
  have h4 := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h3
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_mul (by positivity) (by positivity), Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_self_eq_one (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
    Real.logb_rpow (by norm_num) (by norm_num)] at h4
  push_cast at h4
  linarith

end SudakovDegenerateRamsey
