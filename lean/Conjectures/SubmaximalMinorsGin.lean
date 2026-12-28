import Conjectures.SubmaximalMinorsGin.DiagonalOrder
import Conjectures.SubmaximalMinorsGin.InitialIdeal
import Conjectures.SubmaximalMinorsGin.Maximal

/-!
# Generic initial ideals of submaximal minors

Let `K` be a field of characteristic zero and let `I_t` be the ideal of the `t`-minors of the
generic `m × n` matrix over `K`. Let `in(I_t)` be its initial ideal for a diagonal monomial order.
The generic initial ideal `gin` is taken for the degree reverse lexicographic order.

* `gin_initialIdeal_eq_gin` : for `n ≥ 3` and the `(n - 1)`-minors of the `n × n` matrix,
  `gin(in(I)) = gin(I)`. This answers Question 2 of Yu (arXiv:2506.05193).
* `submaximal_minors` : in the same case the explicit generators of the generic initial ideal of both
  ideals, and the strong Lefschetz property of `R / in(I)` and `R / I`.
* `map_band_initialIdeal` : the image of `in(I)` in a polynomial ring in four variables.
* `hasSLP_initialIdeal_det` : the strong Lefschetz property for `t = m = n`.
* `hasSLP_iff_of_yu` and `hasWLP_iff_of_yu` : the complete lists for `2 ≤ t < min(m, n)`. They
  assume the results of Yu for the other sizes, which are not proved here. These results are the
  fields of `YuResults`.

`exists_isDiagonal` shows that there are diagonal orders.
-/

namespace SubmaximalMinorsGin

open MvPolynomial

universe u v

variable {K : Type u} [Field K]

/-! ### The submaximal minors of a square matrix -/

/-- **Theorem 1.** Let `n ≥ 3` and let `I` be the ideal of the `(n - 1)`-minors of the generic
`n × n` matrix over a field of characteristic zero. For each diagonal order, `ginIdeal K hn` is the generic
initial ideal of `in(I)` and of `I` for the degree reverse lexicographic order, and `R / in(I)` and
`R / I` have the strong Lefschetz property. -/
theorem submaximal_minors [CharZero K] {n : ℕ} (hn : 3 ≤ n) {ord : MonomialOrder (Fin n × Fin n)}
    (hord : IsDiagonal K ord) :
    HasSLP (initialIdeal ord (minorsIdeal K n n (n - 1))) ∧
      HasSLP (minorsIdeal K n n (n - 1)) ∧
      IsGin (revLex (n * n)) (initialIdeal ord (minorsIdeal K n n (n - 1))) (ginIdeal K hn) ∧
      IsGin (revLex (n * n)) (minorsIdeal K n n (n - 1)) (ginIdeal K hn) :=
  ⟨(initialIdeal_main hn hord).2, (minorsIdeal_main hn).2, (initialIdeal_main hn hord).1,
    (minorsIdeal_main hn).1⟩

/-- The answer to Question 2 of Yu: `gin(in(I)) = gin(I)` for the submaximal minors of a square
matrix. The common value is `ginIdeal K hn`. -/
theorem gin_initialIdeal_eq_gin [CharZero K] {n : ℕ} (hn : 3 ≤ n)
    {ord : MonomialOrder (Fin n × Fin n)} (hord : IsDiagonal K ord) :
    gin (revLex (n * n)) (initialIdeal ord (minorsIdeal K n n (n - 1))) =
        gin (revLex (n * n)) (minorsIdeal K n n (n - 1)) ∧
      gin (revLex (n * n)) (minorsIdeal K n n (n - 1)) = ginIdeal K hn := by
  obtain ⟨-, -, h1, h2⟩ := submaximal_minors hn hord
  exact ⟨h1.gin_eq.trans h2.gin_eq.symm, h2.gin_eq⟩

/-- **Lemma 3.** Let `x, w, y, z` be the four variables and let `φ` be the specialization with
`X (i, i) ↦ x + τ i * w`, `X (i + 1, i) ↦ y`, `X (i, i + 1) ↦ z` and `0` on the other variables, for
distinct `τ 0, …, τ (n - 1)`. Then `φ(in(I))` generates
`(x, w, y) ^ (n - 1) + (x, w, z) ^ (n - 1)`. -/
theorem map_band_initialIdeal [CharZero K] {n : ℕ} (hn : 3 ≤ n)
    {ord : MonomialOrder (Fin n × Fin n)} (hord : IsDiagonal K ord) {τ : ℕ → K}
    (hτ : Set.InjOn τ (Set.Iio n)) :
    (initialIdeal ord (minorsIdeal K n n (n - 1))).map
      (band K n (fun i => X 0 + C (τ i) * X 1) (X 2) (X 3)) =
    Ideal.span {(X 0 : MvPolynomial (Fin 4) K), X 1, X 2} ^ (n - 1) ⊔
      Ideal.span {(X 0 : MvPolynomial (Fin 4) K), X 1, X 3} ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [initialIdeal_eq_diagonalIdeal (by omega) hord]
  exact map_band_diagonalIdeal (hτ.mono fun k hk => Nat.lt_succ_of_le hk)

/-! ### The complete lists -/

/-- The results of Yu (arXiv:2506.05193) that we use as an assumption, for the quotients by the
initial ideals of the `t`-minors of the generic `m × n` matrix for diagonal orders.

* `maximal` and `not_hasWLP` are the Main Theorem on page 2.
* `small` is the computation on page 28 for `t = 2` and `m n ≤ 15`, without the maximal minors.
* `four_five` is Examples 4.7 i) for `t = 3` and the `4 × 5` matrix, stated also for the transposed
  matrix. -/
structure YuResults (K : Type u) [Field K] : Prop where
  maximal : ∀ (m n : ℕ) (ord : MonomialOrder.{0, v} (Fin m × Fin n)), IsDiagonal K ord →
    2 ≤ min m n → m ≠ n → HasSLP (initialIdeal ord (minorsIdeal K m n (min m n)))
  not_hasWLP : ∀ (m n t : ℕ) (ord : MonomialOrder.{0, v} (Fin m × Fin n)), IsDiagonal K ord →
    2 ≤ t → t < min m n →
    (t = 2 ∧ 16 ≤ m * n) ∨ (t = 3 ∧ 24 ≤ m * n) ∨ (4 ≤ t ∧ (t + 1) * (t + 2) ≤ m * n) →
    ¬ HasWLP (initialIdeal ord (minorsIdeal K m n t))
  small : ∀ (m n : ℕ) (ord : MonomialOrder.{0, v} (Fin m × Fin n)), IsDiagonal K ord →
    2 < min m n → m * n ≤ 15 → HasSLP (initialIdeal ord (minorsIdeal K m n 2))
  four_five : ∀ (m n : ℕ) (ord : MonomialOrder.{0, v} (Fin m × Fin n)), IsDiagonal K ord →
    (m = 4 ∧ n = 5) ∨ (m = 5 ∧ n = 4) →
    HasWLP (initialIdeal ord (minorsIdeal K m n 3)) ∧
      ¬ HasSLP (initialIdeal ord (minorsIdeal K m n 3))

/-- The sizes that the failure of the weak Lefschetz property leaves open. -/
theorem size_cases {m n t : ℕ} (ht : 2 ≤ t) (htm : t < min m n)
    (h : ¬ ((t = 2 ∧ 16 ≤ m * n) ∨ (t = 3 ∧ 24 ≤ m * n) ∨ (4 ≤ t ∧ (t + 1) * (t + 2) ≤ m * n))) :
    (m = t + 1 ∧ n = t + 1) ∨
      (t = 2 ∧ ((m = 3 ∧ n = 4) ∨ (m = 4 ∧ n = 3) ∨ (m = 3 ∧ n = 5) ∨ (m = 5 ∧ n = 3))) ∨
      (t = 3 ∧ ((m = 4 ∧ n = 5) ∨ (m = 5 ∧ n = 4))) := by
  have hm : t + 1 ≤ m := by omega
  have hn : t + 1 ≤ n := by omega
  rcases Nat.lt_or_ge t 4 with h4 | h4
  · have hm' : m ≤ 7 := by
      by_contra hc
      have := Nat.mul_le_mul (show 8 ≤ m by omega) (show 3 ≤ n by omega)
      omega
    have hn' : n ≤ 7 := by
      by_contra hc
      have := Nat.mul_le_mul (show 3 ≤ m by omega) (show 8 ≤ n by omega)
      omega
    interval_cases t <;> interval_cases m <;> interval_cases n <;> simp_all
  · left
    by_contra hc
    refine h (.inr (.inr ⟨h4, ?_⟩))
    by_cases hm2 : t + 2 ≤ m
    · rw [mul_comm (t + 1)]
      exact Nat.mul_le_mul hm2 hn
    · exact Nat.mul_le_mul hm (by omega)

/-- **Corollary 2, part 1**, under the assumption `YuResults K`. For `2 ≤ t < min(m, n)` the
quotient by the initial ideal of the `t`-minors has the strong Lefschetz property if and only if
`m = n = t + 1`, or `t = 2` and `{m, n}` is `{3, 4}` or `{3, 5}`. -/
theorem hasSLP_iff_of_yu [CharZero K] (yu : YuResults.{u, v} K) {m n t : ℕ} (ht : 2 ≤ t)
    (htm : t < min m n) {ord : MonomialOrder.{0, v} (Fin m × Fin n)} (hord : IsDiagonal K ord) :
    HasSLP (initialIdeal ord (minorsIdeal K m n t)) ↔
      (m = t + 1 ∧ n = t + 1) ∨
        (t = 2 ∧ ((m = 3 ∧ n = 4) ∨ (m = 4 ∧ n = 3) ∨ (m = 3 ∧ n = 5) ∨ (m = 5 ∧ n = 3))) := by
  constructor
  · intro h
    rcases size_cases ht htm fun hc => yu.not_hasWLP m n t ord hord ht htm hc h.hasWLP with
      h1 | h1 | ⟨rfl, h1⟩
    · exact .inl h1
    · exact .inr h1
    · exact absurd h (yu.four_five m n ord hord h1).2
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, h⟩)
    · exact (submaximal_minors (n := t + 1) (by omega) hord).1
    · refine yu.small m n ord hord htm ?_
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- **Corollary 2, part 2**, under the assumption `YuResults K`. For `2 ≤ t < min(m, n)` the
quotient by the initial ideal of the `t`-minors has the weak Lefschetz property if and only if it
has the strong Lefschetz property, or `t = 3` and `{m, n} = {4, 5}`. -/
theorem hasWLP_iff_of_yu [CharZero K] (yu : YuResults.{u, v} K) {m n t : ℕ} (ht : 2 ≤ t)
    (htm : t < min m n) {ord : MonomialOrder.{0, v} (Fin m × Fin n)} (hord : IsDiagonal K ord) :
    HasWLP (initialIdeal ord (minorsIdeal K m n t)) ↔
      HasSLP (initialIdeal ord (minorsIdeal K m n t)) ∨
        (t = 3 ∧ ((m = 4 ∧ n = 5) ∨ (m = 5 ∧ n = 4))) := by
  constructor
  · intro h
    rw [hasSLP_iff_of_yu yu ht htm hord, or_assoc]
    exact size_cases ht htm fun hc => yu.not_hasWLP m n t ord hord ht htm hc h
  · rintro (h | ⟨rfl, h⟩)
    · exact h.hasWLP
    · exact (yu.four_five m n ord hord h).1

/-- The maximal minors, under the assumption `YuResults K`: for `t = min(m, n) ≥ 2` the quotient by
the initial ideal has the strong Lefschetz property. The case `m = n` does not use the
assumption. -/
theorem hasSLP_maximal_of_yu [CharZero K] (yu : YuResults.{u, v} K) {m n : ℕ} (h : 2 ≤ min m n)
    {ord : MonomialOrder.{0, v} (Fin m × Fin n)} (hord : IsDiagonal K ord) :
    HasSLP (initialIdeal ord (minorsIdeal K m n (min m n))) := by
  by_cases hmn : m = n
  · subst hmn
    rw [min_self]
    exact hasSLP_initialIdeal_det (by omega) hord
  · exact yu.maximal m n ord hord h hmn

end SubmaximalMinorsGin
