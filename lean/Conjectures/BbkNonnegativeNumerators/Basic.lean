import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Odd q-products and split power series

The products `G k n` and `P a b` as formal power series over the integers, the notion of a split
series, and the reduction of Theorem 3 to Theorem 4 (Section 1 of the written proof).
-/

namespace BbkNonnegativeNumerators

open PowerSeries Finset

/-- The power series `1 / (1 - q ^ m)`, for `m ≥ 1`. -/
noncomputable def geom (m : ℕ) : ℤ⟦X⟧ := invOfUnit (1 - X ^ m) 1

theorem one_sub_mul_geom {m : ℕ} (hm : m ≠ 0) : (1 - X ^ m : ℤ⟦X⟧) * geom m = 1 :=
  mul_invOfUnit _ _ (by simp [hm])

theorem one_sub_ne_zero {m : ℕ} (hm : m ≠ 0) : (1 - X ^ m : ℤ⟦X⟧) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (one_sub_mul_geom hm)

/-- `G_{k,n} = (q^{2k-1}; q^2)_n / (q; q^2)_{n+1}`, for `k ≥ 1`. -/
noncomputable def G (k n : ℕ) : ℤ⟦X⟧ :=
  (∏ i ∈ range n, (1 - X ^ (2 * k - 1 + 2 * i))) * ∏ i ∈ range (n + 1), geom (2 * i + 1)

/-- `P_{a,b} = ∏_{1 ≤ j < a} (1 - q^{2b+1+2j}) / ∏_{1 ≤ j ≤ a} (1 - q^{2j+1})`. -/
noncomputable def P (a b : ℕ) : ℤ⟦X⟧ :=
  (∏ j ∈ Ico 1 a, (1 - X ^ (2 * b + 1 + 2 * j))) * ∏ j ∈ Icc 1 a, geom (2 * j + 1)

/-- `f` is a sum of `w_d(q) / (1 - q ^ d)` over `d ∈ S`, with polynomials `w_d` that have
nonnegative integer coefficients. -/
def SplitOn (S : Finset ℕ) (f : ℤ⟦X⟧) : Prop :=
  ∃ w : ℕ → Polynomial ℤ, (∀ d i, 0 ≤ (w d).coeff i) ∧ f = ∑ d ∈ S, (w d : ℤ⟦X⟧) * geom d

/-- The set `Δ = {3, 5, …, 2a+1}`. -/
def Delta (a : ℕ) : Finset ℕ := (Icc 1 a).image fun j => 2 * j + 1

theorem mem_Delta {a d : ℕ} : d ∈ Delta a ↔ Odd d ∧ 3 ≤ d ∧ d ≤ 2 * a + 1 := by
  simp only [Delta, mem_image, mem_Icc]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, rfl⟩, by omega, by omega⟩
  · rintro ⟨⟨j, rfl⟩, h1, h2⟩
    exact ⟨j, by omega, rfl⟩

/-- `f` is split for `a`: it equals `∑_{j=1}^a w_j(q) / (1 - q^{2j+1})` with polynomials `w_j` that
have nonnegative integer coefficients. -/
def Split (a : ℕ) (f : ℤ⟦X⟧) : Prop :=
  ∃ w : ℕ → Polynomial ℤ, (∀ j i, 0 ≤ (w j).coeff i) ∧
    f = ∑ j ∈ Icc 1 a, (w j : ℤ⟦X⟧) * geom (2 * j + 1)

theorem double_injective : Function.Injective fun j : ℕ => 2 * j + 1 := by
  intro x y h
  simp only at h
  omega

theorem split_iff_splitOn {a : ℕ} {f : ℤ⟦X⟧} : Split a f ↔ SplitOn (Delta a) f := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨fun d => w (d / 2), fun d i => hw _ _, ?_⟩
    rw [Delta, sum_image double_injective.injOn]
    refine sum_congr rfl fun j _ => ?_
    simp only [show (2 * j + 1) / 2 = j by omega]
  · rintro ⟨w, hw, rfl⟩
    exact ⟨fun j => w (2 * j + 1), fun d i => hw _ _, by
      rw [Delta, sum_image double_injective.injOn]⟩

theorem nonneg_mul {f g : Polynomial ℤ} (hf : ∀ i, 0 ≤ f.coeff i) (hg : ∀ i, 0 ≤ g.coeff i)
    (i : ℕ) : 0 ≤ (f * g).coeff i := by
  rw [Polynomial.coeff_mul]
  exact sum_nonneg fun x _ => mul_nonneg (hf _) (hg _)

theorem SplitOn.add {S : Finset ℕ} {f g : ℤ⟦X⟧} (hf : SplitOn S f) (hg : SplitOn S g) :
    SplitOn S (f + g) := by
  obtain ⟨u, hu, rfl⟩ := hf
  obtain ⟨v, hv, rfl⟩ := hg
  refine ⟨fun d => u d + v d, fun d i => ?_, ?_⟩
  · rw [Polynomial.coeff_add]
    exact add_nonneg (hu _ _) (hv _ _)
  · simp only [Polynomial.coe_add, add_mul, sum_add_distrib]

theorem SplitOn.zero (S : Finset ℕ) : SplitOn S 0 := ⟨fun _ => 0, by simp, by simp⟩

theorem SplitOn.sum {ι : Type*} {S : Finset ℕ} (s : Finset ι) {f : ι → ℤ⟦X⟧}
    (hf : ∀ i ∈ s, SplitOn S (f i)) : SplitOn S (∑ i ∈ s, f i) :=
  sum_induction f (SplitOn S) (fun _ _ => SplitOn.add) (SplitOn.zero S) hf

theorem SplitOn.poly_mul {S : Finset ℕ} {f : ℤ⟦X⟧} (hf : SplitOn S f) {v : Polynomial ℤ}
    (hv : ∀ i, 0 ≤ v.coeff i) : SplitOn S ((v : ℤ⟦X⟧) * f) := by
  obtain ⟨u, hu, rfl⟩ := hf
  refine ⟨fun d => v * u d, fun d => nonneg_mul hv (hu d), ?_⟩
  simp only [Polynomial.coe_mul, mul_sum, mul_assoc]

theorem SplitOn.mono {S T : Finset ℕ} (h : S ⊆ T) {f : ℤ⟦X⟧} (hf : SplitOn S f) :
    SplitOn T f := by
  obtain ⟨u, hu, rfl⟩ := hf
  refine ⟨fun d => if d ∈ S then u d else 0, fun d i => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hu _ _
    · simp
  · rw [← sum_subset h fun d _ hd => by simp [hd]]
    exact sum_congr rfl fun d hd => by simp [hd]

theorem SplitOn.geom {S : Finset ℕ} {d : ℕ} (hd : d ∈ S) :
    SplitOn S (BbkNonnegativeNumerators.geom d) := by
  refine ⟨fun e => if e = d then 1 else 0, fun e i => ?_, ?_⟩
  · dsimp only
    split_ifs
    · rw [Polynomial.coeff_one]; split_ifs <;> norm_num
    · simp
  · rw [sum_eq_single_of_mem d hd fun e _ he => by simp [he]]
    simp

/-- The polynomial `1 + q + ⋯ + q^{m-1}` times `q^e`. -/
theorem SplitOn.shift_geom_sum {S : Finset ℕ} {f : ℤ⟦X⟧} (hf : SplitOn S f) (e m : ℕ) :
    SplitOn S (X ^ e * ((1 - X ^ m) * BbkNonnegativeNumerators.geom 1) * f) := by
  have h1 : (1 - X ^ m) * BbkNonnegativeNumerators.geom 1 = ∑ i ∈ range m, (X : ℤ⟦X⟧) ^ i := by
    have h := one_sub_mul_geom one_ne_zero
    rw [pow_one] at h
    rw [← mul_neg_geom_sum, mul_right_comm, h, one_mul]
  rw [h1, mul_sum, sum_mul]
  refine SplitOn.sum _ fun i _ => ?_
  have := hf.poly_mul (v := Polynomial.X ^ (e + i)) fun j => by
    rw [Polynomial.coeff_X_pow]; split_ifs <;> norm_num
  simpa [pow_add] using this

/-! ### Theorem 4 implies Theorem 3 -/

theorem prod_geom_succ (n : ℕ) :
    ∏ i ∈ range (n + 1), geom (2 * i + 1) = geom 1 * ∏ j ∈ Icc 1 n, geom (2 * j + 1) := by
  have h : ∏ i ∈ range n, geom (2 * (i + 1) + 1) = ∏ j ∈ Icc 1 n, geom (2 * j + 1) := by
    rw [range_eq_Ico, Finset.prod_Ico_add' (fun j => geom (2 * j + 1)) 0 n 1]
    rfl
  rw [prod_range_succ', mul_comm, h]

/-- The difference formula of Section 1, with `a = n + 1` and `b = k - 1`. -/
theorem G_sub_G {k n : ℕ} (hk : n + 2 ≤ k) :
    G k (n + 1) = G (k + 1) n +
      X ^ (2 * n + 3) * ((1 - X ^ (2 * (k - (n + 2)))) * geom 1) * P (n + 1) (k - 1) := by
  have hW : ∏ j ∈ Ico 1 (n + 1), (1 - X ^ (2 * (k - 1) + 1 + 2 * j) : ℤ⟦X⟧) =
      ∏ i ∈ range n, (1 - X ^ (2 * (k + 1) - 1 + 2 * i)) := by
    rw [range_eq_Ico, ← Finset.prod_Ico_add' (fun j => (1 - X ^ (2 * (k - 1) + 1 + 2 * j) : ℤ⟦X⟧)) 0 n 1]
    exact prod_congr rfl fun i _ => by congr 2; omega
  have hN : ∏ i ∈ range (n + 1), (1 - X ^ (2 * k - 1 + 2 * i) : ℤ⟦X⟧) =
      (∏ i ∈ range n, (1 - X ^ (2 * (k + 1) - 1 + 2 * i))) * (1 - X ^ (2 * k - 1)) := by
    rw [prod_range_succ', mul_zero, add_zero]
    congr 1
    exact prod_congr rfl fun i _ => by congr 2; omega
  have hD : ∏ i ∈ range (n + 1), geom (2 * i + 1) =
      (∏ i ∈ range (n + 1 + 1), geom (2 * i + 1)) * (1 - X ^ (2 * (n + 1) + 1)) := by
    rw [prod_range_succ _ (n + 1), mul_assoc, mul_comm (geom _), one_sub_mul_geom (by omega),
      mul_one]
  rw [G, G, P, hW, hN, hD, prod_geom_succ (n + 1)]
  have e : (X : ℤ⟦X⟧) ^ (2 * k - 1) = X ^ (2 * n + 3) * X ^ (2 * (k - (n + 2))) := by
    rw [← pow_add]; congr 1; omega
  rw [e, show 2 * (n + 1) + 1 = 2 * n + 3 by ring]
  ring

/-- The exponents `1, 3, …, 2n+1`. -/
def odds (n : ℕ) : Finset ℕ := (range (n + 1)).image fun j => 2 * j + 1

theorem Delta_subset_odds {a n : ℕ} (h : a ≤ n) : Delta a ⊆ odds n := by
  intro d hd
  simp only [Delta, odds, mem_image, mem_Icc, mem_range] at hd ⊢
  obtain ⟨j, hj, rfl⟩ := hd
  exact ⟨j, by omega, rfl⟩

theorem odds_mono {m n : ℕ} (h : m ≤ n) : odds m ⊆ odds n :=
  image_subset_image (range_mono (by omega))

/-- Theorem 3 for `k ≥ n + 1`, from the instances `a ≤ n`, `b ≥ k - 1` of Theorem 4. -/
theorem splitOn_G_of_lt {n : ℕ} : ∀ k, n + 1 ≤ k →
    (∀ a b, 1 ≤ a → a ≤ n → a < b → k ≤ b + 1 → Split a (P a b)) →
    SplitOn (odds n) (G k n) := by
  induction n with
  | zero =>
    intro k _ _
    have : G k 0 = geom 1 := by simp [G]
    rw [this]
    exact SplitOn.geom (by simp [odds])
  | succ n ih =>
    intro k hk hP
    rw [G_sub_G (by omega)]
    refine ((ih (k + 1) (by omega) (fun a b h1 h2 h3 h4 =>
      hP a b h1 (by omega) h3 (by omega))).mono (odds_mono (by omega))).add ?_
    rcases Nat.eq_or_lt_of_le hk with h | h
    · rw [show 2 * (k - (n + 2)) = 0 by omega]
      simpa using SplitOn.zero _
    · exact ((split_iff_splitOn.1 (hP (n + 1) (k - 1) (by omega) le_rfl (by omega)
        (by omega))).mono (Delta_subset_odds le_rfl)).shift_geom_sum _ _

/-- Lemma 5.3 of the source: `G_{k,n} = G_{n+2,k-2}` for `k ≥ 2`. -/
theorem G_symm (m n : ℕ) : G (m + 2) n = G (n + 2) m := by
  have key : ∀ m n : ℕ, G (m + 2) n * (∏ i ∈ range (m + 1), (1 - X ^ (2 * i + 1))) =
      (∏ i ∈ range (m + 1 + n), (1 - X ^ (2 * i + 1) : ℤ⟦X⟧)) *
        (∏ i ∈ range (n + 1), geom (2 * i + 1)) := by
    intro m n
    have h : ∏ i ∈ range n, (1 - X ^ (2 * (m + 2) - 1 + 2 * i) : ℤ⟦X⟧) =
        ∏ i ∈ range n, (1 - X ^ (2 * (m + 1 + i) + 1)) :=
      prod_congr rfl fun i _ => by
        rw [show 2 * (m + 2) - 1 + 2 * i = 2 * (m + 1 + i) + 1 by omega]
    rw [prod_range_add _ (m + 1) n, G, h]
    ring
  have hD : ∀ m : ℕ, (∏ i ∈ range (m + 1), geom (2 * i + 1)) *
      (∏ i ∈ range (m + 1), (1 - X ^ (2 * i + 1) : ℤ⟦X⟧)) = 1 := by
    intro m
    rw [← prod_mul_distrib]
    exact prod_eq_one fun i _ => by rw [mul_comm, one_sub_mul_geom (by omega)]
  have h1 := key m n
  have h2 := key n m
  have hne : ∀ m : ℕ, (∏ i ∈ range (m + 1), (1 - X ^ (2 * i + 1) : ℤ⟦X⟧)) ≠ 0 := fun m =>
    right_ne_zero_of_mul_eq_one (hD m)
  apply mul_right_cancel₀ (hne m)
  apply mul_right_cancel₀ (hne n)
  rw [h1, mul_assoc, hD, mul_right_comm, h2, mul_assoc, hD, show n + 1 + m = m + 1 + n by ring]

theorem G_one (n : ℕ) : G 1 n = geom (2 * n + 1) := by
  rw [G, prod_range_succ, ← mul_assoc, ← prod_mul_distrib, prod_eq_one, one_mul]
  intro i _
  rw [show 2 * 1 - 1 + 2 * i = 2 * i + 1 by omega, one_sub_mul_geom (by omega)]

/-- The conclusion of Theorem 3 for one pair `(k, n)`: there are polynomials `z_0, …, z_n` with
nonnegative integer coefficients such that `G_{k,n} = ∑_{j=0}^n z_j(q) / (1 - q^{2j+1})`. -/
def HasNonnegNumerators (k n : ℕ) : Prop :=
  ∃ z : ℕ → Polynomial ℤ, (∀ j i, 0 ≤ (z j).coeff i) ∧
    G k n = ∑ j ∈ range (n + 1), (z j : ℤ⟦X⟧) * geom (2 * j + 1)

theorem hasNonnegNumerators_iff {k n : ℕ} :
    HasNonnegNumerators k n ↔ SplitOn (odds n) (G k n) := by
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨fun d => w (d / 2), fun d i => hw _ _, ?_⟩
    rw [odds, sum_image double_injective.injOn, h]
    refine sum_congr rfl fun j _ => ?_
    simp only [show (2 * j + 1) / 2 = j by omega]
  · rintro ⟨w, hw, h⟩
    exact ⟨fun j => w (2 * j + 1), fun d i => hw _ _, by
      rw [h, odds, sum_image double_injective.injOn]⟩

/-- **Theorem 4 implies Theorem 3** for `k ≥ n + 1`. Only the instances `a ≤ n`, `b ≥ k - 1`
are used. -/
theorem hasNonnegNumerators_of_split {k n : ℕ} (hk : n + 1 ≤ k)
    (hP : ∀ a b, 1 ≤ a → a ≤ n → a < b → k ≤ b + 1 → Split a (P a b)) :
    HasNonnegNumerators k n :=
  hasNonnegNumerators_iff.2 (splitOn_G_of_lt k hk hP)

/-- **Theorem 4 implies Theorem 3** for `2 ≤ k ≤ n`. Only the instances `a ≤ k - 2`, `b ≥ n + 1`
are used. -/
theorem hasNonnegNumerators_of_split' {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hP : ∀ a b, 1 ≤ a → a ≤ k - 2 → a < b → n + 1 ≤ b → Split a (P a b)) :
    HasNonnegNumerators k n := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [hasNonnegNumerators_iff, G_symm]
  exact (splitOn_G_of_lt (n + 2) (by omega) fun a b h1 h2 h3 h4 =>
    hP a b h1 (by omega) h3 (by omega)).mono (odds_mono (by omega))

theorem hasNonnegNumerators_one (n : ℕ) : HasNonnegNumerators 1 n := by
  rw [hasNonnegNumerators_iff, G_one]
  exact SplitOn.geom (by simp [odds])

/-- `P_{1,b} = 1 / (1 - q^3)`. -/
theorem split_P_one (b : ℕ) : Split 1 (P 1 b) := by
  rw [split_iff_splitOn]
  have : P 1 b = geom 3 := by simp [P]
  rw [this]
  exact SplitOn.geom (by simp [Delta])

end BbkNonnegativeNumerators
