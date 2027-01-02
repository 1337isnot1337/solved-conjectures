import Conjectures.BbkNonnegativeNumerators
import Conjectures.BBKQProductMonotonicity.Diagonal

/-!
# From `P a b` to the differences of the products `G k n`

Section 1 of the written proof: Theorem 2, the positivity of `P a b`, implies Theorem 1
(Conjecture 5.2 of Banerjee, Bringmann and Keith), and Theorem 1 implies Conjecture 5.1.
The power series `G k n` and `P a b` are those of the formalization of Conjecture 5.4.
-/

namespace BBKQProductMonotonicity

open PowerSeries Finset
open BbkNonnegativeNumerators (geom one_sub_mul_geom one_sub_ne_zero G P Split coeff_geom_nonneg
  G_sub_G G_symm G_one)

/-- All coefficients of a power series are nonnegative. -/
def Nonneg (f : ℤ⟦X⟧) : Prop := ∀ m, 0 ≤ coeff m f

theorem Nonneg.add {f g : ℤ⟦X⟧} (hf : Nonneg f) (hg : Nonneg g) : Nonneg (f + g) := fun m => by
  rw [map_add]
  exact add_nonneg (hf m) (hg m)

theorem Nonneg.mul {f g : ℤ⟦X⟧} (hf : Nonneg f) (hg : Nonneg g) : Nonneg (f * g) := fun m => by
  rw [coeff_mul]
  exact sum_nonneg fun _ _ => mul_nonneg (hf _) (hg _)

theorem Nonneg.zero : Nonneg 0 := fun _ => by simp

theorem Nonneg.one : Nonneg 1 := fun m => by
  rw [coeff_one]
  split_ifs <;> norm_num

theorem Nonneg.sum {ι : Type*} (s : Finset ι) {f : ι → ℤ⟦X⟧} (h : ∀ i ∈ s, Nonneg (f i)) :
    Nonneg (∑ i ∈ s, f i) :=
  sum_induction f Nonneg (fun _ _ => Nonneg.add) Nonneg.zero h

theorem Nonneg.prod {ι : Type*} (s : Finset ι) {f : ι → ℤ⟦X⟧} (h : ∀ i ∈ s, Nonneg (f i)) :
    Nonneg (∏ i ∈ s, f i) :=
  prod_induction f Nonneg (fun _ _ => Nonneg.mul) Nonneg.one h

theorem Nonneg.X_pow (n : ℕ) : Nonneg (X ^ n) := fun m => by
  rw [coeff_X_pow]
  split_ifs <;> norm_num

theorem nonneg_geom {d : ℕ} (hd : d ≠ 0) : Nonneg (geom d) := coeff_geom_nonneg hd

theorem nonneg_of_split {a : ℕ} {f : ℤ⟦X⟧} (h : Split a f) : Nonneg f := by
  obtain ⟨w, hw, rfl⟩ := h
  refine Nonneg.sum _ fun j _ => Nonneg.mul (fun m => ?_) (nonneg_geom (by omega))
  rw [Polynomial.coeff_coe]
  exact hw j m

/-- `(1 - q ^ m) / (1 - q)` has nonnegative coefficients. -/
theorem nonneg_one_sub_mul_geom_one (m : ℕ) : Nonneg ((1 - X ^ m) * geom 1) := by
  have h := one_sub_mul_geom one_ne_zero
  rw [pow_one] at h
  have h1 : (1 - X ^ m) * geom 1 = ∑ i ∈ range m, (X : ℤ⟦X⟧) ^ i := by
    rw [← mul_neg_geom_sum, mul_right_comm, h, one_mul]
  rw [h1]
  exact Nonneg.sum _ fun i _ => Nonneg.X_pow i

/-- The difference formula of Section 1:
`G_{k,n} - G_{k+1,n-1} = q^{2n+1} (1 - q^{2(k-1-n)}) / (1 - q) P_{n,k-1}` for `n ≥ 1`, `k ≥ n+1`. -/
theorem G_sub_G_eq {k n : ℕ} (hn : 1 ≤ n) (hk : n + 1 ≤ k) :
    G k n - G (k + 1) (n - 1) =
      X ^ (2 * n + 1) * ((1 - X ^ (2 * (k - 1 - n))) * geom 1) * P n (k - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [G_sub_G (by omega), Nat.add_sub_cancel, add_sub_cancel_left,
    show 2 * (n + 1) + 1 = 2 * n + 3 by ring, show k - 1 - (n + 1) = k - (n + 2) by omega]

/-- **Theorem 2 implies Theorem 1**, one pair `(k, n)` at a time. -/
theorem difference_nonneg {k n : ℕ} (hn : 1 ≤ n) (hk : n + 1 ≤ k)
    (hP : n < k - 1 → Nonneg (P n (k - 1))) : Nonneg (G k n - G (k + 1) (n - 1)) := by
  rw [G_sub_G_eq hn hk]
  rcases Nat.lt_or_ge n (k - 1) with h | h
  · exact ((Nonneg.X_pow _).mul (nonneg_one_sub_mul_geom_one _)).mul (hP h)
  · rw [show k - 1 - n = 0 by omega]
    simpa using Nonneg.zero

/-- Theorem 1 for the pairs `(k + i, n - i)` implies that the coefficients of `G k n` are
nonnegative, for `k ≥ n + 1`. -/
theorem G_nonneg_of_differences {n : ℕ} : ∀ k, n + 1 ≤ k →
    (∀ i < n, Nonneg (G (k + i) (n - i) - G (k + i + 1) (n - i - 1))) → Nonneg (G k n) := by
  induction n with
  | zero =>
    intro k _ _
    have : G k 0 = geom 1 := by simp [G]
    rw [this]
    exact nonneg_geom one_ne_zero
  | succ n ih =>
    intro k hk h
    have h0 := h 0 (by omega)
    have h1 := ih (k + 1) (by omega) fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show n + 1 - (i + 1) = n - i by omega, show k + (i + 1) = k + 1 + i by ring] at this
    have h2 := h0.add h1
    simpa using h2

/-- **Conjecture 5.2 implies Conjecture 5.1** (Lemma 5.3 of the source): if all the differences
have nonnegative coefficients, then so has `G k n` for all `k ≥ 1` and `n ≥ 0`. -/
theorem G_nonneg_of_monotone
    (h : ∀ k n : ℕ, 1 ≤ n → n + 1 ≤ k → Nonneg (G k n - G (k + 1) (n - 1)))
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : Nonneg (G k n) := by
  have key : ∀ k n, n + 1 ≤ k → Nonneg (G k n) := fun k n hkn =>
    G_nonneg_of_differences k hkn fun i hi => h _ _ (by omega) (by omega)
  rcases Nat.lt_or_ge n k with h' | h'
  · exact key k n h'
  · rcases Nat.eq_or_lt_of_le hk with rfl | hk
    · rw [G_one]
      exact nonneg_geom (by omega)
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      rw [G_symm]
      exact key _ _ (by omega)

/-! ### The ranges settled by the formalization of Conjecture 5.4 -/

/-- **Section 2**: `P a b` has nonnegative coefficients if `2 a ^ 2 + a ≤ 2 b + 3`. This contains
the ranges `b ≥ a ^ 2 + 3 a` and, for `a ≥ 3`, `b ≥ 2 a ^ 2 - 2 a - 1` of Proposition 2.2. -/
theorem P_nonneg_of_large {a b : ℕ} (ha : 1 ≤ a) (hb : 2 * a ^ 2 + a ≤ 2 * b + 3) :
    Nonneg (P a b) := nonneg_of_split (BbkNonnegativeNumerators.split_of_large ha hb)

open Classical in
/-- **Lemma 2.1**: `P a b` has nonnegative coefficients if for every nonempty set `I` of denominator
exponents at least `|I| - 1` of the numerator exponents lie in the semigroup generated by `I`. -/
theorem lemma_2_1 {a b : ℕ} (ha : 1 ≤ a)
    (h : ∀ I ⊆ BbkNonnegativeNumerators.Delta a, I.Nonempty → #I ≤
      #((Ico 1 a).filter fun j => 2 * b + 1 + 2 * j ∈ AddSubmonoid.closure (I : Set ℕ)) + 1) :
    Nonneg (P a b) := nonneg_of_split (BbkNonnegativeNumerators.lemma_1 ha h)

/-- **Theorem 2 for `a ≤ 15`**, without hypotheses. -/
theorem P_nonneg_of_le_fifteen {a b : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 15) (hab : a ≤ b)
    (h22 : ¬ (a = 2 ∧ b = 2)) : Nonneg (P a b) := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hab
  · rcases Nat.lt_or_ge a 3 with h | h
    · obtain rfl : a = 1 := by omega
      exact nonneg_of_split (BbkNonnegativeNumerators.split_P_one 1)
    · exact nonneg_of_split (split_diag h ha')
  · exact nonneg_of_split (BbkNonnegativeNumerators.split_of_le_fifteen ha ha' hab)

/-- The exception in Theorem 2: the coefficient of `q ^ 7` in `P 2 2` is `-1`. -/
theorem coeff_P_two_two : coeff 7 (P 2 2) = -1 := by
  have h3 : (1 - X ^ 3 : ℤ⟦X⟧) * geom 3 = 1 := one_sub_mul_geom (by norm_num)
  have h5 : (1 - X ^ 5 : ℤ⟦X⟧) * geom 5 = 1 := one_sub_mul_geom (by norm_num)
  have hP : P 2 2 = (1 - X ^ 7) * (geom 3 * geom 5) := by
    have e1 : Ico 1 2 = {1} := rfl
    have e2 : Icc 1 2 = {1, 2} := rfl
    rw [P, e1, e2]
    simp
  have key : (1 - X ^ 3 : ℤ⟦X⟧) * ((1 - X ^ 5) * P 2 2) = 1 - X ^ 7 := by
    rw [hP]
    linear_combination (1 - X ^ 7 : ℤ⟦X⟧) * (1 - X ^ 5) * geom 5 * h3 + (1 - X ^ 7 : ℤ⟦X⟧) * h5
  have c : ∀ m, (coeff m (P 2 2) - if 5 ≤ m then coeff (m - 5) (P 2 2) else 0) -
      (if 3 ≤ m then coeff (m - 3) (P 2 2) - (if 5 ≤ m - 3 then coeff (m - 3 - 5) (P 2 2) else 0)
        else 0) = (if m = 0 then 1 else 0) - if m = 7 then 1 else 0 := by
    intro m
    have h := congrArg (coeff m) key
    rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', map_sub, coeff_one, coeff_X_pow,
      sub_mul, one_mul, map_sub, coeff_X_pow_mul'] at h
    rw [← h]
    congr 1
    split_ifs with h1 h2 <;> simp [coeff_X_pow_mul', *]
  have c0 := c 0
  have c1 := c 1
  have c2 := c 2
  have c4 := c 4
  have c7 := c 7
  norm_num at c0 c1 c2 c4 c7
  linarith

end BBKQProductMonotonicity
