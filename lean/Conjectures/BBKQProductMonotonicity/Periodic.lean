import Conjectures.BBKQProductMonotonicity.Reduction

/-!
# The periodic part of the coefficients and the reflection law

Section 1 of the written proof: all poles of `P a b` are simple, the coefficients `p_m` equal a
periodic sequence `s_m` for `m > D`, and `p_m + p_{D-m} = s_m` for `m ≤ D` (formula (1.1)). Here
`D = 2 (a - 1) (b - 1) - 3`, and `s_m` is the sum of `R_ζ ζ^(-m)` over the roots of unity `ζ` of odd
order at most `2 a + 1`, with the residues `R_ζ` of `P a b`.
-/

namespace BBKQProductMonotonicity

open Finset Polynomial
open BbkNonnegativeNumerators

/-- The main residue `c = ∏ M_j / ∏ x_j` of `P a b` at `q = 1`, as a rational number. -/
def cQ (a b : ℕ) : ℚ := (∏ j ∈ Ico 1 a, (2 * b + 1 + 2 * j : ℕ)) / ∏ j ∈ Icc 1 a, (2 * j + 1 : ℕ)

theorem cQ_pos (a b : ℕ) : 0 < cQ a b := by
  have h1 : 0 < ∏ j ∈ Ico 1 a, (2 * b + 1 + 2 * j) := prod_pos fun _ _ => by omega
  have h2 : 0 < ∏ j ∈ Icc 1 a, (2 * j + 1) := prod_pos fun _ _ => by omega
  exact div_pos (by exact_mod_cast h1) (by exact_mod_cast h2)

theorem countX_one (a : ℕ) : countX a 1 = a := by simp [countX]

theorem countM_one (a b : ℕ) : countM a b 1 = a - 1 := by simp [countM]

theorem residue_one {a : ℕ} (ha : 1 ≤ a) (b : ℕ) : residue a b 1 = (cQ a b : ℂ) := by
  rw [residue, orderOf_one, countX_one, countM_one, ite_eq_left (by omega)]
  simp [factorAt, cQ]

/-- **All poles are simple**: for odd `d` there is at most one more multiple of `d` among the
denominator exponents than among the numerator exponents. -/
theorem simple_poles {a d : ℕ} (ha : 1 ≤ a) (b : ℕ) (hd : Odd d) :
    countX a d ≤ countM a b d + 1 := countX_le ha b hd

/-- `Φ`, the sum of the absolute values of the residues of `P a b` at the poles `ζ ≠ 1`. -/
noncomputable def PhiSum (a b : ℕ) : ℝ := ∑ d ∈ Delta a, Phi a b d

/-- The periodic sequence `s_m = ∑_ζ R_ζ ζ^(-m)`. -/
noncomputable def s (a b : ℕ) (m : ℤ) : ℂ :=
  ∑ e ∈ odds a, ∑ ζ ∈ primitiveRoots e ℂ, residue a b ζ * ζ ^ (-m)

theorem odds_eq (a : ℕ) : odds a = insert 1 (Delta a) := by
  ext e
  rw [mem_odds, mem_insert, mem_Delta]
  constructor
  · rintro ⟨⟨t, rfl⟩, h⟩
    by_cases ht : t = 0
    · left; omega
    · right; exact ⟨⟨t, rfl⟩, by omega, h⟩
  · rintro (rfl | h)
    · exact ⟨odd_one, by omega⟩
    · exact ⟨h.1, h.2.2⟩

theorem one_notMem_Delta (a : ℕ) : 1 ∉ Delta a := by
  simp [mem_Delta]

/-- `|s_m - c| ≤ Φ`. -/
theorem norm_s_sub_le {a : ℕ} (ha : 1 ≤ a) (b : ℕ) (m : ℤ) :
    ‖s a b m - (cQ a b : ℂ)‖ ≤ PhiSum a b := by
  rw [s, odds_eq, sum_insert (one_notMem_Delta a)]
  have h1 : ∑ ζ ∈ primitiveRoots 1 ℂ, residue a b ζ * ζ ^ (-m) = (cQ a b : ℂ) := by
    rw [IsPrimitiveRoot.primitiveRoots_one, sum_singleton, residue_one ha, one_zpow, mul_one]
  rw [h1, add_sub_cancel_left, PhiSum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => (norm_sum_le _ _).trans (le_of_eq ?_))
  refine sum_congr rfl fun ζ hζ => ?_
  have hp := isPrimitiveRoot_of_mem_primitiveRoots hζ
  have h3 := (mem_Delta.1 hd).2.1
  rw [norm_mul, norm_zpow, hp.norm'_eq_one (by omega), one_zpow, mul_one]

/-- `1 - q^m` divided by `1 - q`. -/
noncomputable def gs (m : ℕ) : ℤ[X] := ∑ i ∈ range m, X ^ i

theorem one_sub_eq_gs (m : ℕ) : (1 - X ^ m : ℤ[X]) = (1 - X) * gs m := (mul_neg_geom_sum X m).symm

theorem eval_gs (m : ℕ) : (gs m).eval 1 = m := by simp [gs, eval_finsetSum]

/-- The residue at `q = 1` from a partial fraction decomposition. -/
theorem cQ_eq_sum {a b : ℕ} (ha : 1 ≤ a) {v : ℤ[X]} {r : ℕ → ℤ[X]}
    (h : numer a b = v * denom a + ∑ d ∈ Delta a, r d * denomErase a d) :
    (cQ a b : ℂ) = ∑ d ∈ Delta a, ((r d).map (Int.castRingHom ℂ)).eval 1 / d := by
  have hc : #(Delta a) = a := card_Delta a
  have hne : (1 - X : ℤ[X]) ≠ 0 := fun h0 => by
    have := congrArg (coeff · 0) h0
    simp at this
  have e1 : numer a b = (1 - X) ^ (a - 1) * ∏ j ∈ Ico 1 a, gs (2 * b + 1 + 2 * j) := by
    rw [numer, prod_congr rfl fun j _ => one_sub_eq_gs _, prod_mul_distrib, prod_const,
      Nat.card_Ico]
  have e2 : denom a = (1 - X) ^ (a - 1) * ((1 - X) * ∏ d ∈ Delta a, gs d) := by
    rw [denom, prod_congr rfl fun j _ => one_sub_eq_gs _, prod_mul_distrib, prod_const, hc,
      ← mul_assoc, ← pow_succ, Nat.sub_add_cancel ha]
  have e3 : ∀ d ∈ Delta a, r d * denomErase a d =
      (1 - X) ^ (a - 1) * (r d * ∏ x ∈ (Delta a).erase d, gs x) := fun d hd => by
    rw [denomErase, prod_congr rfl fun j _ => one_sub_eq_gs _, prod_mul_distrib, prod_const,
      card_erase_of_mem hd, hc]
    ring
  rw [e1, e2, sum_congr rfl e3, ← mul_sum, mul_left_comm, ← mul_add] at h
  have h1 := congrArg (eval 1) (mul_left_cancel₀ (pow_ne_zero _ hne) h)
  simp only [eval_add, eval_mul, eval_sub, eval_one, eval_X, sub_self, zero_mul, mul_zero, zero_add,
    eval_prod, eval_finsetSum, eval_gs] at h1
  have h2 := congrArg (Int.cast : ℤ → ℂ) h1
  push_cast at h2
  have hD : ∏ j ∈ Icc 1 a, ((2 * j + 1 : ℕ) : ℂ) = ∏ d ∈ Delta a, (d : ℂ) := by
    rw [Delta, prod_image double_injective.injOn]
  have hD0 : ∀ d ∈ Delta a, (d : ℂ) ≠ 0 := fun d hd => by
    have := (mem_Delta.1 hd).2.1
    exact_mod_cast (show d ≠ 0 by omega)
  rw [cQ]
  push_cast at hD ⊢
  rw [hD, h2, sum_div]
  refine sum_congr rfl fun d hd => ?_
  rw [← mul_prod_erase _ _ hd, eval_map, eval₂_at_one]
  have h3 : ∏ x ∈ (Delta a).erase d, (x : ℂ) ≠ 0 :=
    prod_ne_zero_iff.2 fun x hx => hD0 x (mem_of_mem_erase hx)
  have h4 := hD0 d hd
  simp only [eq_intCast]
  field_simp

/-- The sequence `s` is the periodic part of a partial fraction decomposition. -/
theorem s_eq_sum_per {a b : ℕ} (ha : 1 ≤ a) {v : ℤ[X]} {r : ℕ → ℤ[X]}
    (hr : ∀ d ∈ Delta a, (r d).degree < d)
    (h : numer a b = v * denom a + ∑ d ∈ Delta a, r d * denomErase a d) (m : ℤ) :
    s a b m = ((∑ d ∈ Delta a, per d (r d) m : ℤ) : ℂ) := by
  push_cast
  have h1 : ∀ d ∈ Delta a, (per d (r d) m : ℂ) =
      ∑ e ∈ odds a, if e ∣ d then part d (r d) e m else 0 := fun d hd => by
    obtain ⟨h1, h2, h3⟩ := mem_Delta.1 hd
    rw [per_eq_sum_part (by omega) (hr d hd), ← sum_filter, filter_dvd_eq_divisors h1 h3]
  rw [sum_congr rfl h1, sum_comm, s]
  refine sum_congr rfl fun e he => ?_
  rw [← sum_filter]
  simp only [part]
  rw [sum_comm]
  refine sum_congr rfl fun ζ hζ => ?_
  have hp := isPrimitiveRoot_of_mem_primitiveRoots hζ
  rw [← sum_mul]
  congr 1
  rw [odds_eq, mem_insert] at he
  rcases he with rfl | he
  · obtain rfl : ζ = 1 := by simpa using hp.pow_eq_one
    rw [residue_one ha, cQ_eq_sum ha h]
    simp
  · have h3 := (mem_Delta.1 he).2.1
    rw [residue_eq_sum ha h (hp.ne_zero (by omega)) (hp.eq_orderOf ▸ he), ← hp.eq_orderOf]

/-- **Formula (1.1)**, with `D = 2 (a - 1) (b - 1) - 3`: the coefficients of `P a b` equal `s_m`
for `m > D`, and `p_m + p_{D-m} = s_m` for `m ≤ D`. -/
theorem reciprocity {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hN : 2 ≤ (a - 1) * (b - 1)) :
    (∀ m : ℕ, 2 * ((a - 1) * (b - 1)) - 3 < m →
      ((PowerSeries.coeff m (P a b) : ℤ) : ℂ) = s a b m) ∧
    ∀ m ≤ 2 * ((a - 1) * (b - 1)) - 3, ((PowerSeries.coeff m (P a b) : ℤ) : ℂ) +
      ((PowerSeries.coeff (2 * ((a - 1) * (b - 1)) - 3 - m) (P a b) : ℤ) : ℂ) = s a b m := by
  obtain ⟨v, r, hr, hv⟩ := exists_partial_fractions ha b
  obtain ⟨h1, h2⟩ := polynomial_part ha (degree_difference ha hb hN) hr hv
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · rw [s_eq_sum_per ha hr hv, coeff_P_eq hr hv, h1 m hm, zero_add]
  · rw [s_eq_sum_per ha hr hv, h2 m hm, coeff_P_eq hr hv]
    push_cast
    ring

/-- The remaining case of (1.1): if the degree of the numerator is smaller than that of the
denominator, then `p_m = s_m` for all `m`. -/
theorem coeff_eq_s_of_degree_lt {a b : ℕ} (ha : 1 ≤ a)
    (hD : ∑ j ∈ Ico 1 a, (2 * b + 1 + 2 * j) < ∑ d ∈ Delta a, d) (m : ℕ) :
    ((PowerSeries.coeff m (P a b) : ℤ) : ℂ) = s a b m := by
  obtain ⟨v, r, hr, hv⟩ := exists_partial_fractions ha b
  have hv0 : v = 0 := by
    by_contra hv0
    have hden : (denom a).degree = ((∑ d ∈ Delta a, d : ℕ) : WithBot ℕ) := by
      rw [← natDegree_denom, degree_eq_natDegree]
      intro h0
      have := natDegree_denom a
      rw [h0, natDegree_zero] at this
      omega
    have h1 : (numer a b).degree < (denom a).degree := by
      rw [hden]
      exact (degree_le_natDegree.trans (WithBot.coe_le_coe.2 ((natDegree_prod_le _ _).trans
        (sum_le_sum fun j _ => natDegree_one_sub_le _)))).trans_lt (WithBot.coe_lt_coe.2 hD)
    have h2 : (∑ d ∈ Delta a, r d * denomErase a d).degree < (denom a).degree := by
      rw [hden]
      refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun d hd => ?_)
      have h3 : (denomErase a d).degree ≤ ((∑ x ∈ (Delta a).erase d, x : ℕ) : WithBot ℕ) :=
        degree_le_natDegree.trans (WithBot.coe_le_coe.2 ((natDegree_prod_le _ _).trans
          (sum_le_sum fun i _ => natDegree_one_sub_le _)))
      by_cases hE : denomErase a d = 0
      · rw [hE, mul_zero, degree_zero]
        exact WithBot.bot_lt_coe _
      rw [degree_mul, ← add_sum_erase _ (fun x => x) hd, Nat.cast_add]
      exact WithBot.add_lt_add_of_lt_of_le (degree_ne_bot.2 hE) (hr d hd) h3
    have h4 : v * denom a = numer a b - ∑ d ∈ Delta a, r d * denomErase a d := by
      rw [hv]; ring
    have h5 : (v * denom a).degree < (denom a).degree := by
      rw [h4]
      exact (degree_sub_le _ _).trans_lt (max_lt h1 h2)
    rw [degree_mul] at h5
    have h6 := zero_le_degree_iff.2 hv0
    have h7 : (denom a).degree ≤ v.degree + (denom a).degree := le_add_of_nonneg_left h6
    exact absurd h5 (not_lt.2 h7)
  rw [s_eq_sum_per ha hr hv, coeff_P_eq hr hv, hv0, coeff_zero, zero_add]

/-- The criterion of Section 3: if the coefficients up to the middle degree lie in `[0, L]`, and
`Φ + L ≤ c`, then all coefficients are nonnegative. -/
theorem nonneg_of_lower_half {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hN : 2 ≤ (a - 1) * (b - 1))
    {L : ℝ} (hL : PhiSum a b + L ≤ cQ a b)
    (h0 : ∀ m ≤ (a - 1) * (b - 1) - 2, 0 ≤ PowerSeries.coeff m (P a b))
    (h1 : ∀ m ≤ (a - 1) * (b - 1) - 2, ((PowerSeries.coeff m (P a b) : ℤ) : ℝ) ≤ L) :
    Nonneg (P a b) := by
  obtain ⟨r1, r2⟩ := reciprocity ha hb hN
  have hs : ∀ m : ℤ, L ≤ (s a b m).re := fun m => by
    have h2 := (Complex.abs_re_le_norm _).trans (norm_s_sub_le ha b m)
    rw [Complex.sub_re, show ((cQ a b : ℚ) : ℂ).re = ((cQ a b : ℚ) : ℝ) from Complex.ratCast_re _,
      abs_le] at h2
    linarith
  have hL0 : 0 ≤ L := le_trans (by exact_mod_cast h0 0 (by omega)) (h1 0 (by omega))
  intro m
  rcases Nat.lt_or_ge ((a - 1) * (b - 1) - 2) m with h | h
  swap
  · exact h0 m h
  rcases Nat.lt_or_ge (2 * ((a - 1) * (b - 1)) - 3) m with h' | h'
  · have h3 := congrArg Complex.re (r1 m h')
    have h4 := hs m
    rw [Complex.intCast_re] at h3
    exact_mod_cast (show (0 : ℝ) ≤ (PowerSeries.coeff m (P a b) : ℤ) by linarith)
  · have h3 := congrArg Complex.re (r2 m h')
    have h4 := hs m
    have h5 := h1 (2 * ((a - 1) * (b - 1)) - 3 - m) (by omega)
    rw [Complex.add_re, Complex.intCast_re, Complex.intCast_re] at h3
    exact_mod_cast (show (0 : ℝ) ≤ (PowerSeries.coeff m (P a b) : ℤ) by linarith)

end BBKQProductMonotonicity
