import Conjectures.BBKQProductMonotonicity.Center
import Conjectures.BBKQProductMonotonicity.Ranges
import Conjectures.BBKQProductMonotonicity.SaddleLemmas

/-!
# Positivity of differences of odd q-products

Conjectures 5.1 and 5.2 of K. Banerjee, K. Bringmann and W. J. Keith, *On a conjecture of Andrews
and Bachraoui* (arXiv:2601.04014v1), following `results/bbk-q-product-monotonicity/PROOF.md`. Put
`G k n = (q^(2k-1); q^2)_n / (q; q^2)_(n+1)` and
`P a b = ∏_{j=1}^{a-1} (1 - q^(2b+1+2j)) / ∏_{j=1}^a (1 - q^(2j+1))`, as formal power series with
integer coefficients. All results are proved without hypotheses.

* `theorem_1` (Conjecture 5.2): for `n ≥ 1` and `k ≥ n + 1` all coefficients of
  `G k n - G (k + 1) (n - 1)` are nonnegative;
* `G_coeff_nonneg` (Conjecture 5.1): for `k ≥ 1` and `n ≥ 0` all coefficients of `G k n` are
  nonnegative;
* `theorem_2`: for `1 ≤ a ≤ b` and `(a, b) ≠ (2, 2)` all coefficients of `P a b` are nonnegative;
  `theorem_2_iff` adds that `(2, 2)` is an exception.

## The cases of Theorem 2

* `a ≤ 15`, or `2 a ^ 2 + a ≤ 2 b + 3`: the numerators and the semigroup criterion from the
  formalization of Conjecture 5.4 (`Reduction.lean`, `Diagonal.lean`).
* `16 ≤ a ≤ 36`; `37 ≤ a ≤ 80` and (`b ≤ 4 a - 4` or `(a - 1) (b - 1) ≤ 6401`); `81 ≤ a ≤ 120` and
  `b ≤ 2 a - 2`: the kernel computes the lower half of the coefficients (`Ranges.lean`), and the
  reflection law with the bound for the residues gives the upper half (`LowerHalf.lean`).
* All other pairs: a saddle point bound with explicit constants (`SaddleBound.lean`), a kernel
  computation of the coefficients up to degree `6400` (`LowDegree.lean`), and the comparison of the
  centre with the residues (`Center.lean`).
-/

namespace BBKQProductMonotonicity

open PowerSeries Finset
open BbkNonnegativeNumerators (G P Delta)

open Classical in
/-- **Proposition 2.2**: the hypothesis of Lemma 2.1 holds if `a ≥ 6` and `b ≥ a ^ 2 + 3 a`, and if
`a ≥ 2` and `b ≥ 2 a ^ 2 - 2 a - 1`. -/
theorem proposition_2_2 {a b : ℕ}
    (h : (6 ≤ a ∧ a ^ 2 + 3 * a ≤ b) ∨ (2 ≤ a ∧ 2 * a ^ 2 ≤ b + 2 * a + 1)) :
    ∀ I ⊆ BbkNonnegativeNumerators.Delta a, I.Nonempty → #I ≤
      #((Ico 1 a).filter fun j => 2 * b + 1 + 2 * j ∈ AddSubmonoid.closure (I : Set ℕ)) + 1 := by
  intro I hI hne
  by_cases h23 : a = 2 ∧ b = 3
  · obtain ⟨rfl, rfl⟩ := h23
    have hcard : #I ≤ 2 := (card_le_card hI).trans (by decide)
    have h9 : 1 ≤ #I → #I = 1 ∨ 3 ∈ I := fun _ => by
      by_contra hcon
      rw [not_or] at hcon
      have : I ⊆ {5} := fun x hx => by
        have h1 := hI hx
        have h2 : Delta 2 = {3, 5} := by decide
        rw [h2, mem_insert, mem_singleton] at h1
        rcases h1 with rfl | rfl
        · exact absurd hx hcon.2
        · exact mem_singleton_self _
      have := card_le_card this
      rw [card_singleton] at this
      exact hcon.1 (le_antisymm this hne.card_pos)
    rcases h9 hne.card_pos with h1 | h1
    · omega
    · have h2 : 1 ∈ (Ico 1 2).filter fun j => 2 * 3 + 1 + 2 * j ∈ AddSubmonoid.closure (I : Set ℕ) :=
        mem_filter.2 ⟨by decide, by
          have := AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (mem_coe.2 h1)) 3
          simpa using this⟩
      have := card_pos.2 ⟨1, h2⟩
      omega
  · have hb : 2 * a ^ 2 + a ≤ 2 * b + 3 := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · rcases Nat.lt_or_ge a 3 with h3 | h3
        · obtain rfl : a = 2 := by omega
          omega
        · nlinarith
    exact BbkNonnegativeNumerators.card_le_semigroup hb hI hne _ fun j h1 h2 h3 =>
      mem_filter.2 ⟨mem_Ico.2 ⟨h1, h2⟩, h3⟩

/-- **Theorem 2**: for `1 ≤ a ≤ b` and `(a, b) ≠ (2, 2)` all coefficients of `P a b` are
nonnegative. -/
theorem theorem_2 {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (h22 : ¬ (a = 2 ∧ b = 2)) (m : ℕ) :
    0 ≤ coeff m (P a b) := by
  suffices h : Nonneg (P a b) from h m
  rcases Nat.lt_or_ge a 16 with h1 | h1
  · exact P_nonneg_of_le_fifteen ha (by omega) hab h22
  rcases Nat.lt_or_ge (2 * b + 3) (2 * a ^ 2 + a) with hb | hb
  swap
  · exact P_nonneg_of_large ha hb
  rcases Nat.lt_or_ge a 37 with h2 | h2
  · exact nonneg_of_lowerHalf h1 hab (lowerHalf_first h1 (by omega) hab (by omega))
  rcases Nat.lt_or_ge a 81 with h3 | h3
  · by_cases h4 : b ≤ 4 * a - 4 ∨ (a - 1) * (b - 1) ≤ 6401
    · exact nonneg_of_lowerHalf h1 hab (lowerHalf_second h2 (by omega) hab h4)
    · rw [not_or] at h4
      exact P_nonneg_of_center h2 hab (by omega) (by omega) (by omega) (by omega)
  have hN : 80 * 80 + 2 ≤ (a - 1) * (b - 1) ∨ b ≤ 2 * a - 2 := by
    rcases Nat.lt_or_ge (2 * a - 2) b with h | h
    · exact .inl (le_trans (by norm_num) (Nat.mul_le_mul (show 80 ≤ a - 1 by omega)
        (show 160 ≤ b - 1 by omega)))
    · exact .inr h
  rcases Nat.lt_or_ge a 121 with h4 | h4
  · rcases Nat.lt_or_ge (2 * a - 2) b with h5 | h5
    · exact P_nonneg_of_center h2 hab (by omega) (by omega) (by omega) (by omega)
    · exact nonneg_of_lowerHalf h1 hab (lowerHalf_third h3 (by omega) hab h5)
  · have hN' : 120 * 120 ≤ (a - 1) * (b - 1) := Nat.mul_le_mul (by omega) (by omega)
    exact P_nonneg_of_center h2 hab (by omega) (by omega) (by omega) (by omega)

/-- **Theorem 2 with its exception**: for `1 ≤ a ≤ b` all coefficients of `P a b` are nonnegative if
and only if `(a, b) ≠ (2, 2)`. -/
theorem theorem_2_iff {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∀ m, 0 ≤ coeff m (P a b)) ↔ (a, b) ≠ (2, 2) := by
  rw [Ne, Prod.mk.injEq]
  refine ⟨fun h h22 => ?_, fun h22 => theorem_2 ha hab h22⟩
  obtain ⟨rfl, rfl⟩ := h22
  have := h 7
  rw [coeff_P_two_two] at this
  exact absurd this (by norm_num)

/-- **Theorem 1 (Conjecture 5.2 of Banerjee, Bringmann and Keith)**: for `n ≥ 1` and `k ≥ n + 1` all
coefficients of `G k n - G (k + 1) (n - 1)` are nonnegative. -/
theorem theorem_1 {k n : ℕ} (hn : 1 ≤ n) (hk : n + 1 ≤ k) (m : ℕ) :
    0 ≤ coeff m (G k n - G (k + 1) (n - 1)) :=
  difference_nonneg hn hk (fun h => theorem_2 hn h.le (by omega)) m

/-- **Conjecture 5.1 of Banerjee, Bringmann and Keith**: for `k ≥ 1` and `n ≥ 0` all coefficients of
`G k n` are nonnegative. -/
theorem G_coeff_nonneg {k : ℕ} (hk : 1 ≤ k) (n m : ℕ) : 0 ≤ coeff m (G k n) :=
  G_nonneg_of_monotone (fun _ _ hn hk => theorem_1 hn hk) hk n m

end BBKQProductMonotonicity

namespace BBKQProductMonotonicity

/-! ### Additions of the review -/

section Extra

open PowerSeries Finset
open BbkNonnegativeNumerators (G P geom Delta y)

/-- The defining identity of `G k n`, without the inverse series. -/
theorem G_mul_denominator (k n : ℕ) :
    G k n * ∏ i ∈ range (n + 1), (1 - X ^ (2 * i + 1)) =
      ∏ i ∈ range n, (1 - X ^ (2 * k - 1 + 2 * i)) := by
  have h : ∏ i ∈ range (n + 1), (geom (2 * i + 1) * (1 - X ^ (2 * i + 1))) = 1 :=
      prod_eq_one fun i _ => by
        rw [mul_comm, BbkNonnegativeNumerators.one_sub_mul_geom (by omega)]
  rw [G, mul_assoc, ← prod_mul_distrib, h, mul_one]

/-- The defining identity of `P a b`, without the inverse series. -/
theorem P_mul_denominator (a b : ℕ) :
    P a b * ∏ j ∈ Icc 1 a, (1 - X ^ (2 * j + 1)) =
      ∏ j ∈ Ico 1 a, (1 - X ^ (2 * b + 1 + 2 * j)) := by
  have h : ∏ i ∈ Icc 1 a, (geom (2 * i + 1) * (1 - X ^ (2 * i + 1))) = 1 :=
      prod_eq_one fun i _ => by
        rw [mul_comm, BbkNonnegativeNumerators.one_sub_mul_geom (by omega)]
  rw [P, mul_assoc, ← prod_mul_distrib, h, mul_one]

/-- **The third computation of Section 3** as stated there: for `81 ≤ a ≤ b` and `m ≤ 5264` we have
`p_m ≥ 0` and `p_m ≥ p_(m-3)`, with `p_j = 0` for `j < 0`. -/
theorem third_computation {a b m : ℕ} (ha : 81 ≤ a) (hab : a ≤ b) (hm : m ≤ 5264) :
    0 ≤ coeff m (P a b) ∧
      (if 3 ≤ m then coeff (m - 3) (P a b) else 0) ≤ coeff m (P a b) := by
  refine ⟨theorem_2 (by omega) hab (by omega) m, ?_⟩
  have h1 : 80 * 80 ≤ (a - 1) * (b - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 := y_nonneg_low (m := m) (by omega) hab (by omega) (by omega) (by omega)
  rw [BbkNonnegativeNumerators.y_eq] at h2
  linarith

/-- **Lemma 5.5 (ii)** including the value `σ = 0`, where `psi` vanishes. -/
theorem lemma_5_5_ii' {A B : ℕ} (hA : 80 ≤ A) (hAB : A ≤ B) {σ θ : ℝ} (hσ : 0 ≤ σ)
    (hS : (A + B) * σ ≤ 2) (hθ : |θ| ≤ 1.5 / (A + B)) :
    |psi A B σ θ| ≤ 1.29 / 45 * σ * |θ| ^ 3 * ∑ i ∈ range A, (zz i + B) ^ 4 := by
  rcases hσ.eq_or_lt with rfl | hσ
  · simp [psi, deficit, turn]
  · exact lemma_5_5_ii hA hAB hσ hS hθ

end Extra

end BBKQProductMonotonicity
