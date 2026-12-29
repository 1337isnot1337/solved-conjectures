import Conjectures.BbkNonnegativeNumerators.PartialFractions
import Mathlib.Algebra.Polynomial.Reverse

/-!
# The coefficients of `P a b`

The coefficients are eventually equal to a sum of periodic integer functions, and the reciprocity
law (1.1) of the first proof describes the error below the degree `D = 2(a-1)(b-1) - 3`.
-/

namespace BbkNonnegativeNumerators

open Polynomial Finset

/-- The function with period `d` whose values at `0, …, d-1` are the coefficients of `r`. -/
def per (d : ℕ) (r : ℤ[X]) (m : ℤ) : ℤ := r.coeff (m % d).toNat

theorem per_add (d : ℕ) (r : ℤ[X]) (m : ℤ) : per d r (m + d) = per d r m := by
  simp [per]

theorem per_natCast (d : ℕ) (r : ℤ[X]) (m : ℕ) : per d r m = r.coeff (m % d) := by
  rw [per, ← Int.natCast_mod, Int.toNat_natCast]

theorem coeff_mul_geom {d : ℕ} (hd : d ≠ 0) {r : ℤ[X]} (hr : r.degree < d) (m : ℕ) :
    PowerSeries.coeff m ((r : PowerSeries ℤ) * geom d) = per d r m := by
  have h : (r : PowerSeries ℤ) * geom d = PowerSeries.mk fun m => r.coeff (m % d) := by
    apply mul_left_cancel₀ (one_sub_ne_zero hd)
    rw [mul_left_comm, one_sub_mul_geom hd, mul_one]
    ext i
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
      Polynomial.coeff_coe]
    by_cases hi : d ≤ i
    · rw [ite_eq_left hi, PowerSeries.coeff_mk, Nat.mod_eq_sub_mod hi, sub_self]
      exact coeff_eq_zero_of_degree_lt (hr.trans_le (by exact_mod_cast hi))
    · rw [ite_eq_right hi, Nat.mod_eq_of_lt (by omega), sub_zero]
  rw [h, PowerSeries.coeff_mk, per_natCast]

/-- A decomposition of the numerator gives one of `P a b`. -/
theorem P_eq_of_numer {a b : ℕ} {v : ℤ[X]} {r : ℕ → ℤ[X]}
    (h : numer a b = v * denom a + ∑ d ∈ Delta a, r d * denomErase a d) :
    P a b = (v : PowerSeries ℤ) + ∑ d ∈ Delta a, (r d : PowerSeries ℤ) * geom d := by
  have hne : (denom a : PowerSeries ℤ) ≠ 0 := by
    rw [Ne, Polynomial.coe_eq_zero_iff, denom, prod_eq_zero_iff]
    rintro ⟨d, hd, h0⟩
    have h3 := (mem_Delta.1 hd).2.1
    have := congrArg (coeff · 0) h0
    simp [show 0 ≠ d by omega] at this
  apply mul_left_cancel₀ hne
  rw [coe_denom_mul_P, h, mul_add, mul_sum, Polynomial.coe_add, Polynomial.coe_mul, mul_comm]
  have hs : ((∑ d ∈ Delta a, r d * denomErase a d : ℤ[X]) : PowerSeries ℤ) =
      ∑ d ∈ Delta a, ((r d * denomErase a d : ℤ[X]) : PowerSeries ℤ) :=
    map_sum coeToPowerSeries.ringHom _ _
  rw [hs]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  have h3 := (mem_Delta.1 hd).2.1
  rw [← mul_denomErase hd, Polynomial.coe_mul, Polynomial.coe_mul]
  have := one_sub_mul_geom (m := d) (by omega)
  simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
  linear_combination (-(r d : PowerSeries ℤ) * (denomErase a d : PowerSeries ℤ)) * this

theorem natDegree_one_sub_le (m : ℕ) : (1 - X ^ m : ℤ[X]).natDegree ≤ m := by
  refine (natDegree_sub_le _ _).trans ?_
  simp

theorem reflect_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    reflect (∑ i ∈ s, f i) (∏ i ∈ s, (1 - X ^ f i : ℤ[X])) =
      (-1) ^ s.card * ∏ i ∈ s, (1 - X ^ f i : ℤ[X]) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (∏ i ∈ s, (1 - X ^ f i : ℤ[X])).natDegree ≤ ∑ i ∈ s, f i :=
      (natDegree_prod_le _ _).trans (sum_le_sum fun i _ => natDegree_one_sub_le _)
    rw [prod_insert hi, sum_insert hi, reflect_mul _ _ (natDegree_one_sub_le _) h1, ih,
      card_insert_of_notMem hi]
    have h2 : reflect (f i) (1 - X ^ f i : ℤ[X]) = -(1 - X ^ f i) := by
      rw [reflect_sub, reflect_one, ← one_mul (X ^ f i : ℤ[X]), ← C_1, reflect_C_mul_X_pow]
      simp
    rw [h2]
    ring

theorem natDegree_denom (a : ℕ) : (denom a).natDegree = ∑ d ∈ Delta a, d := by
  rw [denom, natDegree_prod]
  · refine sum_congr rfl fun d hd => ?_
    have h3 := (mem_Delta.1 hd).2.1
    rw [← natDegree_neg, neg_sub, ← C_1, natDegree_X_pow_sub_C]
  · intro d hd h0
    have h3 := (mem_Delta.1 hd).2.1
    have := congrArg (coeff · 0) h0
    simp [show 0 ≠ d by omega] at this

/-- **Reciprocity.** If `D` is the difference of the degrees of numerator and denominator, then the
polynomial part has degree at most `D`, and its coefficients are the reflected coefficients of
`P a b` with the opposite sign. -/
theorem polynomial_part {a b D : ℕ} (ha : 1 ≤ a)
    (hD : D + ∑ d ∈ Delta a, d = ∑ j ∈ Ico 1 a, (2 * b + 1 + 2 * j))
    {v : ℤ[X]} {r : ℕ → ℤ[X]} (hr : ∀ d ∈ Delta a, (r d).degree < d)
    (h : numer a b = v * denom a + ∑ d ∈ Delta a, r d * denomErase a d) :
    (∀ m, D < m → v.coeff m = 0) ∧
      ∀ m ≤ D, PowerSeries.coeff (D - m) (P a b) = -v.coeff m := by
  have hNn : (numer a b).natDegree ≤ ∑ j ∈ Ico 1 a, (2 * b + 1 + 2 * j) :=
    (natDegree_prod_le _ _).trans (sum_le_sum fun i _ => natDegree_one_sub_le _)
  have hE : ∀ d ∈ Delta a, (denomErase a d).natDegree ≤ ∑ x ∈ (Delta a).erase d, x := fun d _ =>
    (natDegree_prod_le _ _).trans (sum_le_sum fun i _ => natDegree_one_sub_le _)
  have hr' : ∀ d ∈ Delta a, (r d).natDegree ≤ d := fun d hd =>
    natDegree_le_of_degree_le (hr d hd).le
  have hsum : ∀ d ∈ Delta a, d + ∑ x ∈ (Delta a).erase d, x = ∑ x ∈ Delta a, x := fun d hd =>
    add_sum_erase _ (fun x => x) hd
  have hv : v.natDegree ≤ D := by
    by_cases h0 : v = 0
    · simp [h0]
    have hden : denom a ≠ 0 := by
      intro h0
      have h1 := natDegree_denom a
      rw [h0, natDegree_zero] at h1
      have h3 : 3 ∈ Delta a := mem_Delta.2 ⟨by decide, le_rfl, by omega⟩
      have := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) h3
      omega
    have h1 : (v * denom a).natDegree ≤ ∑ j ∈ Ico 1 a, (2 * b + 1 + 2 * j) := by
      rw [eq_sub_of_add_eq h.symm]
      refine (natDegree_sub_le _ _).trans (max_le hNn ?_)
      refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
      have := hsum d hd
      have := hr' d hd
      have := hE d hd
      exact natDegree_mul_le.trans (by omega)
    rw [natDegree_mul h0 hden, natDegree_denom] at h1
    omega
  refine ⟨fun m hm => coeff_eq_zero_of_natDegree_lt (by omega), ?_⟩
  -- reflect the decomposition of the numerator
  have hcard : (Ico 1 a).card + 1 = (Delta a).card := by
    rw [Delta, card_image_of_injective _ double_injective]
    simp only [Nat.card_Ico, Nat.card_Icc]
    omega
  have key : numer a b = -reflect D v * denom a +
      ∑ d ∈ Delta a, reflect (D + d) (r d) * denomErase a d := by
    have h1 := congrArg (reflect (D + ∑ d ∈ Delta a, d)) h
    rw [reflect_add, reflect_mul _ _ hv (natDegree_denom a).le] at h1
    have h2 : reflect (D + ∑ d ∈ Delta a, d) (numer a b) =
        (-1) ^ (Ico 1 a).card * numer a b := by
      rw [hD]
      exact reflect_prod _ _
    have h3 : reflect (∑ d ∈ Delta a, d) (denom a) = (-1) ^ (Ico 1 a).card * -denom a := by
      rw [denom, reflect_prod, ← hcard, pow_succ]
      ring
    have h4 : reflect (D + ∑ d ∈ Delta a, d) (∑ d ∈ Delta a, r d * denomErase a d) =
        (-1) ^ (Ico 1 a).card * ∑ d ∈ Delta a, reflect (D + d) (r d) * denomErase a d := by
      rw [mul_sum]
      have : ∀ (s : Finset ℕ) (f : ℕ → ℤ[X]) (N : ℕ),
          reflect N (∑ d ∈ s, f d) = ∑ d ∈ s, reflect N (f d) := by
        intro s f N
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih => rw [sum_insert hi, sum_insert hi, reflect_add, ih]
      rw [this]
      refine sum_congr rfl fun d hd => ?_
      rw [← hsum d hd, ← add_assoc, reflect_mul _ _ (by have := hr' d hd; omega) (hE d hd),
        denomErase, reflect_prod, card_erase_of_mem hd, ← hcard, Nat.add_sub_cancel]
      ring
    rw [h2, h3, h4] at h1
    have hu : ((-1 : ℤ[X]) ^ (Ico 1 a).card) ≠ 0 := pow_ne_zero _ (by simp)
    apply mul_left_cancel₀ hu
    rw [h1]
    ring
  intro m hm
  rw [P_eq_of_numer key, map_add, Polynomial.coeff_coe, coeff_neg, coeff_reflect,
    revAt_le (by omega), Nat.sub_sub_self hm, map_sum, sum_eq_zero, add_zero]
  intro d hd
  have h3 := (mem_Delta.1 hd).2.1
  rw [PowerSeries.coeff_mul]
  refine sum_eq_zero fun x hx => ?_
  rw [mem_antidiagonal] at hx
  rw [Polynomial.coeff_coe, coeff_reflect, revAt_le (by omega),
    coeff_eq_zero_of_degree_lt ((hr d hd).trans_le (by exact_mod_cast (by omega))), zero_mul]

theorem coeff_P_eq {a b : ℕ} {v : ℤ[X]} {r : ℕ → ℤ[X]} (hr : ∀ d ∈ Delta a, (r d).degree < d)
    (h : numer a b = v * denom a + ∑ d ∈ Delta a, r d * denomErase a d) (m : ℕ) :
    PowerSeries.coeff m (P a b) = v.coeff m + ∑ d ∈ Delta a, per d (r d) m := by
  rw [P_eq_of_numer h, map_add, Polynomial.coeff_coe, map_sum]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  have h3 := (mem_Delta.1 hd).2.1
  exact coeff_mul_geom (by omega) (hr d hd) m

end BbkNonnegativeNumerators
