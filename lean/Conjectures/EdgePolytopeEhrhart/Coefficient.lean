import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Tactic

/-!
# From rational generating functions to polynomials and their linear coefficients
-/

namespace EdgePolytopeEhrhart

open Polynomial

/-- `d!` times the polynomial `t ↦ choose (t + d - j) d`, in factored form. -/
noncomputable def binomCore (d : ℕ) : ℕ → ℚ[X]
  | 0 => ∏ m ∈ Finset.range d, (X + C (m + 1 : ℚ))
  | j + 1 => X * ((∏ m ∈ Finset.range (d - (j + 1)), (X + C (m + 1 : ℚ))) *
      ∏ r ∈ Finset.range j, (X - C (r + 1 : ℚ)))

theorem prod_add_eq (t n : ℕ) :
    ∏ m ∈ Finset.range n, ((t : ℚ) + (m + 1)) = ((t + n).descFactorial n : ℕ) := by
  rw [Nat.add_descFactorial_eq_ascFactorial]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, ih, Nat.ascFactorial_succ]; push_cast; ring

theorem prod_sub_eq (t n : ℕ) :
    ∏ r ∈ Finset.range n, ((t : ℚ) - r) = (t.descFactorial n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
    by_cases h : n ≤ t
    · push_cast [Nat.cast_sub h]; ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]; simp

theorem eval_binomCore {d j : ℕ} (hj : j ≤ d) (t : ℕ) :
    (binomCore d j).eval (t : ℚ) = d.factorial * ((t + d - j).choose d : ℚ) := by
  have key : (binomCore d j).eval (t : ℚ) =
      ((t + (d - j)).descFactorial (d - j) : ℕ) * (t.descFactorial j : ℕ) := by
    cases j with
    | zero => simp [binomCore, eval_prod, prod_add_eq]
    | succ j =>
      have : (t : ℚ) * ∏ r ∈ Finset.range j, ((t : ℚ) - (r + 1)) = (t.descFactorial (j + 1) : ℕ) := by
        rw [← prod_sub_eq, Finset.prod_range_succ']; push_cast; ring
      simp only [binomCore, eval_mul, eval_X, eval_prod, eval_add, eval_sub, eval_C]
      rw [prod_add_eq, ← this]; ring
  rw [key, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
  have h := Nat.descFactorial_mul_descFactorial (n := t + d - j) (k := d - j) (m := d) (by omega)
  rw [← h, show t + d - j - (d - j) = t by omega, show d - (d - j) = j by omega,
    show t + d - j = t + (d - j) by omega, mul_comm]

theorem coeff_binomCore_zero (d : ℕ) : (binomCore d 0).coeff 0 = d.factorial ∧
    (binomCore d 0).coeff 1 = d.factorial * harmonic d := by
  induction d with
  | zero => simp [binomCore, coeff_one]
  | succ d ih =>
    have h : binomCore (d + 1) 0 = binomCore d 0 * X + C (d + 1 : ℚ) * binomCore d 0 := by
      simp only [binomCore, Finset.prod_range_succ]; ring
    rw [h]
    have hd : (d + 1 : ℚ) ≠ 0 := by positivity
    simp only [coeff_add, coeff_C_mul, coeff_mul_X, coeff_mul_X_zero, ih, harmonic_succ,
      Nat.factorial_succ]
    push_cast
    constructor
    · ring
    · field_simp; ring

theorem coeff_binomCore_succ (d j : ℕ) : (binomCore d (j + 1)).coeff 1 =
    (-1) ^ j * (j.factorial * (d - (j + 1)).factorial : ℕ) := by
  rw [binomCore, coeff_X_mul, coeff_zero_eq_eval_zero, eval_mul, eval_prod, eval_prod]
  simp only [eval_add, eval_sub, eval_X, eval_C, zero_add, zero_sub]
  have h1 : ∀ n : ℕ, ∏ m ∈ Finset.range n, ((m : ℚ) + 1) = n.factorial := fun n => by
    rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl
  have h2 : ∏ r ∈ Finset.range j, -((r : ℚ) + 1) = (-1) ^ j * j.factorial := by
    rw [← h1, Finset.prod_neg, Finset.card_range]
  rw [h1, h2]; push_cast; ring

/-- The polynomial attached to the rational function `S(z) / (1 - z²)^(d+1)`. -/
noncomputable def ehr (d : ℕ) (S : ℚ[X]) : ℚ[X] :=
  C (d.factorial : ℚ)⁻¹ * ∑ j ∈ Finset.range (d + 1), C (S.coeff (2 * j)) * binomCore d j

/-- The Beta weights `j! (d-1-j)! / d!`. -/
def wt (d j : ℕ) : ℚ := (j.factorial * (d - (j + 1)).factorial : ℕ) / d.factorial

/-- The part of the linear coefficient contributed by positive powers. -/
noncomputable def lin (d : ℕ) (S : ℚ[X]) : ℚ :=
  ∑ j ∈ Finset.range d, (-1) ^ j * S.coeff (2 * (j + 1)) * wt d j

theorem coeff_one_ehr (d : ℕ) (S : ℚ[X]) :
    (ehr d S).coeff 1 = S.coeff 0 * harmonic d + lin d S := by
  have hd : (d.factorial : ℚ) ≠ 0 := by positivity
  rw [ehr, coeff_C_mul, finsetSum_coeff, Finset.sum_range_succ', mul_add, add_comm, lin,
    Finset.mul_sum]
  congr 1
  · rw [coeff_C_mul, (coeff_binomCore_zero d).2]; field_simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_C_mul, coeff_binomCore_succ, wt]; field_simp

/-- The coefficients of `1 / (1 - z²)^(d+1)`. -/
noncomputable def evenSeries (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.expand 2 two_ne_zero (PowerSeries.mk fun n => ((d + n).choose d : ℚ))

theorem evenSeries_mul (d : ℕ) :
    evenSeries d * (1 - PowerSeries.X ^ 2) ^ (d + 1) = 1 := by
  have h := congrArg (PowerSeries.expand 2 two_ne_zero)
    (PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℚ d)
  simpa [evenSeries, PowerSeries.expand_X] using h

theorem sum_range_double {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), f i = ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

theorem eval_ehr {d : ℕ} {S : ℚ[X]} (hS : S.natDegree < 2 * (d + 1)) {G : PowerSeries ℚ}
    (hG : G * (1 - PowerSeries.X ^ 2) ^ (d + 1) = (S : PowerSeries ℚ)) (t : ℕ) :
    (ehr d S).eval (t : ℚ) = PowerSeries.coeff (2 * t) G := by
  have hd : (d.factorial : ℚ) ≠ 0 := by positivity
  have hG' : G = S * evenSeries d := by
    rw [← hG, mul_assoc, mul_comm _ (evenSeries d), evenSeries_mul, mul_one]
  have hSs : (S : PowerSeries ℚ) =
      ∑ i ∈ Finset.range (2 * (d + 1)), PowerSeries.C (S.coeff i) * PowerSeries.X ^ i := by
    conv_lhs => rw [S.as_sum_range_C_mul_X_pow' hS]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    simp
  rw [hG', hSs, Finset.sum_mul, map_sum, sum_range_double, ehr, eval_mul, eval_C, eval_finsetSum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ d := by simpa [Nat.lt_succ_iff] using hj
  rw [eval_mul, eval_C, eval_binomCore hj, mul_assoc, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  have h1 : (if 2 * j + 1 ≤ 2 * t then PowerSeries.coeff (2 * t - (2 * j + 1)) (evenSeries d)
      else 0) = 0 := by
    split_ifs with h
    · exact PowerSeries.coeff_expand_of_not_dvd _ _ _ (by omega)
    · rfl
  have h2 : (if 2 * j ≤ 2 * t then PowerSeries.coeff (2 * t - 2 * j) (evenSeries d) else 0) =
      ((t + d - j).choose d : ℚ) := by
    split_ifs with h
    · rw [show 2 * t - 2 * j = 2 * (t - j) by omega, evenSeries, PowerSeries.coeff_expand_mul,
        PowerSeries.coeff_mk, show d + (t - j) = t + d - j by omega]
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [h1, h2]
  field_simp
  simp

theorem eq_of_eval_nat {E F : ℚ[X]} (h : ∀ t : ℕ, E.eval (t : ℚ) = F.eval (t : ℚ)) : E = F := by
  apply E.eq_of_infinite_eval_eq F
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  rintro _ ⟨n, rfl⟩
  exact h n

theorem lin_add (d : ℕ) (S T : ℚ[X]) : lin d (S + T) = lin d S + lin d T := by
  simp only [lin, coeff_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem lin_C_mul (d : ℕ) (c : ℚ) (S : ℚ[X]) : lin d (C c * S) = c * lin d S := by
  simp only [lin, coeff_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem lin_X_pow_even {d j : ℕ} (hj : j < d) : lin d (X ^ (2 * (j + 1))) = (-1) ^ j * wt d j := by
  simp only [lin, coeff_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_range.2 hj) h

theorem lin_X_pow_odd (d j : ℕ) : lin d (X ^ (2 * j + 1)) = 0 := by
  simp only [lin, coeff_X_pow]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [ite_eq_right (by omega)]; simp

/-- The main term `(1+z)^(d+1)` corresponds to `choose (2t+d) d`. -/
theorem lin_main (d : ℕ) : lin d ((1 + X) ^ (d + 1)) = harmonic d := by
  have hdeg : ((1 + X : ℚ[X]) ^ (d + 1)).natDegree < 2 * (d + 1) := by
    have : ((1 + X : ℚ[X]) ^ (d + 1)).natDegree ≤ (d + 1) * 1 :=
      natDegree_pow_le_of_le _ (by compute_degree)
    omega
  have hd : (d.factorial : ℚ) ≠ 0 := by positivity
  have hG : (PowerSeries.mk fun n => ((d + n).choose d : ℚ) : PowerSeries ℚ) * (1 - PowerSeries.X ^ 2) ^ (d + 1) =
      (((1 + X) ^ (d + 1) : ℚ[X]) : PowerSeries ℚ) := by
    have h := PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℚ d
    have h2 : (1 - PowerSeries.X ^ 2 : PowerSeries ℚ) = (1 - PowerSeries.X) * (1 + PowerSeries.X) := by
      ring
    rw [h2, mul_pow, ← mul_assoc, h, one_mul]
    simp
  have he : ehr d ((1 + X) ^ (d + 1)) = C (d.factorial : ℚ)⁻¹ * (binomCore d 0).comp (C 2 * X) := by
    apply eq_of_eval_nat
    intro t
    rw [eval_ehr hdeg hG, PowerSeries.coeff_mk, eval_mul, eval_C, eval_comp, eval_mul, eval_C,
      eval_X, show (2 : ℚ) * t = ((2 * t : ℕ) : ℚ) by push_cast; rfl, eval_binomCore (Nat.zero_le d),
      Nat.sub_zero, add_comm d]
    field_simp
  have h1 := coeff_one_ehr d ((1 + X) ^ (d + 1))
  have h0 : ((1 + X : ℚ[X]) ^ (d + 1)).coeff 0 = 1 := by simp [coeff_zero_eq_eval_zero]
  have hc : ((binomCore d 0).comp (C 2 * X)).coeff 1 = 2 * (binomCore d 0).coeff 1 := by
    rw [comp_C_mul_X_coeff]; ring
  rw [he, coeff_C_mul, hc, (coeff_binomCore_zero d).2, h0] at h1
  field_simp at h1
  linarith

end EdgePolytopeEhrhart
