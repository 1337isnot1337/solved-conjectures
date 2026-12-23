import Conjectures.BellSkandera.Arith

/-!
# Bell–Skandera: the two arithmetic estimates

For `f` with natural number coefficients, constant term `1`, only real zeros, degree `d ≥ 4`
and irreducible over `ℤ`:

* `arith_bounds`: `50 a₁ ≥ 87 d`, `50 a_{d-1} ≥ 87 d` and `f(1) ≥ (1159/500)^d`.

This is estimate (2) of the written proof, with `R = 87/50` in place of `7/4`. The bound for
`a_{d-1}` applies the trace bound to the dual polynomial `dual f`, whose zeros are the
`A / λᵢ` (`A = a_d`), and the bound for `f(1)` multiplies inequality (3) over the zeros.
-/

namespace BellSkandera

open Polynomial Finset

/-! ### The dual polynomial -/

/-- Coefficients of the dual polynomial: `1` and `A ^ (j-1) a_{d-j}` for `j ≥ 1`. -/
def dualCoeff (f : ℕ[X]) (j : ℕ) : ℕ :=
  if j = 0 then 1 else f.coeff f.natDegree ^ (j - 1) * f.coeff (f.natDegree - j)

/-- The dual polynomial `∑ dualCoeff j X^j`; its `λ`'s are `A / λᵢ`. -/
noncomputable def dual (f : ℕ[X]) : ℕ[X] :=
  ∑ j ∈ range (f.natDegree + 1), C (dualCoeff f j) * X ^ j

lemma dual_coeff (f : ℕ[X]) (k : ℕ) :
    (dual f).coeff k = if k ≤ f.natDegree then dualCoeff f k else 0 := by
  unfold dual
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (mem_range.2 (by omega)) h
  · apply Finset.sum_eq_zero
    intro j hj
    rw [mem_range] at hj
    simp only [show k ≠ j by omega, ↓reduceIte]

lemma dual_coeff_zero (f : ℕ[X]) : (dual f).coeff 0 = 1 := by
  rw [dual_coeff]; simp [dualCoeff]

lemma dual_coeff_one (f : ℕ[X]) (hd : 1 ≤ f.natDegree) :
    (dual f).coeff 1 = f.coeff (f.natDegree - 1) := by
  rw [dual_coeff]; simp [dualCoeff, hd]

lemma natDegree_dual {f : ℕ[X]} (hf : Good f) : (dual f).natDegree = f.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [dual_coeff]
    simp only [show ¬ k ≤ f.natDegree by exact_mod_cast not_le.2 hk, ↓reduceIte]
  · rw [dual_coeff]
    simp only [le_refl, ↓reduceIte, dualCoeff, Nat.sub_self, hf.coeff_zero, mul_one]
    split_ifs
    · norm_num
    · exact pow_ne_zero _ hf.leading_ne_zero

lemma aeval_dual {K : Type*} [Field K] [CharZero K] {f : ℕ[X]} (hf : Good f) {z : K}
    (hz : z ≠ 0) :
    (f.coeff f.natDegree : K) * aeval z (dual f) =
      ((f.coeff f.natDegree : K) * z) ^ f.natDegree *
        aeval (1 / ((f.coeff f.natDegree : K) * z)) f := by
  set d := f.natDegree with hd
  set A : K := (f.coeff d : K) with hA
  have hA0 : A ≠ 0 := by rw [hA]; exact_mod_cast hf.leading_ne_zero
  have hAz : A * z ≠ 0 := mul_ne_zero hA0 hz
  unfold dual
  rw [map_sum, aeval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [map_mul, aeval_C, map_pow, aeval_X, nsmul_eq_mul]
  rw [show d + 1 - 1 - j = d - j by omega]
  rw [div_pow, one_pow]
  have hAd : (f.coeff f.natDegree : K) = A := by rw [hA]
  rcases Nat.lt_or_ge j d with hjd | hjd
  · obtain ⟨i, hi⟩ : ∃ i, d - j = i + 1 := ⟨d - j - 1, by omega⟩
    have hdual : dualCoeff f (d - j) = f.coeff f.natDegree ^ i * f.coeff j := by
      rw [hi, dualCoeff]
      simp only [Nat.succ_ne_zero i, ↓reduceIte, Nat.add_sub_cancel,
        show f.natDegree - (i + 1) = j by omega]
    rw [hdual, hi]
    push_cast
    have key : A * (A ^ i * (f.coeff j : K) * z ^ (i + 1)) =
        (A * z) ^ d * ((f.coeff j : K) * (1 / (A * z) ^ j)) := by
      rw [show d = i + 1 + j by omega, pow_add]
      have hAzj : (A * z) ^ j ≠ 0 := pow_ne_zero _ hAz
      field_simp
      ring
    convert key using 4
  · have hjd' : j = d := by omega
    rw [hjd', Nat.sub_self]
    simp only [dualCoeff, ↓reduceIte, pow_zero, mul_one, map_one]
    have : (A * z) ^ d ≠ 0 := pow_ne_zero _ hAz
    field_simp
    exact hA

lemma dual_good {f : ℕ[X]} (hf : Good f) : Good (dual f) := by
  refine ⟨dual_coeff_zero f, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [← coeff_zero_eq_aeval_zero', dual_coeff_zero] at hz
    simp at hz
  set A : ℂ := (f.coeff f.natDegree : ℂ) with hA
  have hA0 : A ≠ 0 := by rw [hA]; exact_mod_cast hf.leading_ne_zero
  have h := aeval_dual (K := ℂ) hf hz0
  rw [hz, mul_zero] at h
  have h2 : aeval (1 / (A * z)) f = 0 := by
    rcases mul_eq_zero.1 h.symm with h | h
    · exact absurd h (pow_ne_zero _ (mul_ne_zero hA0 hz0))
    · exact h
  have him := hf.real _ h2
  have hw : 1 / (A * z) = (((1 / (A * z)).re : ℝ) : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact him)
  have hz' : z = 1 / ((((1 / (A * z)).re : ℝ) : ℂ) * A) := by
    rw [← hw]; field_simp
  rw [hz', show ((((1 / (A * z)).re : ℝ) : ℂ) * A) =
      ((((1 / (A * z)).re * (f.coeff f.natDegree : ℝ)) : ℝ) : ℂ) by rw [hA]; push_cast; ring]
  rw [← Complex.ofReal_one, ← Complex.ofReal_div]
  exact Complex.ofReal_im _

lemma natDegree_comp_neg_mul {Q : ℤ[X]} {A : ℤ} (hA : A ≠ 0) :
    (Q.comp (C (-A) * X)).natDegree = Q.natDegree := by
  rw [natDegree_comp, natDegree_C_mul_X _ (by simpa using hA), mul_one]

/-- Under irreducibility of `f`, no zero of `lamR (dual f)` is a zero of a nonzero integer
polynomial of smaller degree. -/
theorem dual_lam_aeval_ne_zero {f : ℕ[X]} (hf : Good f) (hirr : Irreducible (toZ f))
    {Q : ℤ[X]} (hQ : Q ≠ 0) (hdeg : Q.natDegree < f.natDegree) :
    ∀ x ∈ (lamR (dual f)).roots, aeval x Q ≠ 0 := by
  have hg := dual_good hf
  intro μ hμ hQμ
  have hμ' : aeval μ (lamPoly (dual f)) = 0 := by
    have := (mem_roots (lamR_monic hg).ne_zero).1 hμ
    rwa [IsRoot, eval_map_algebraMap] at this
  have hμ0 := lam_root_ne_zero hg hμ'
  rw [aeval_lamPoly _ hμ0] at hμ'
  have h1 : aeval (-1 / μ) (dual f) = 0 := by
    rcases mul_eq_zero.1 hμ' with h | h
    · exact absurd h (pow_ne_zero _ hμ0)
    · exact h
  set A : ℝ := (f.coeff f.natDegree : ℝ) with hA
  have hA0 : A ≠ 0 := by rw [hA]; exact_mod_cast hf.leading_ne_zero
  have h2 := aeval_dual (K := ℝ) hf (z := -1 / μ) (by simp [hμ0])
  rw [h1, mul_zero] at h2
  have hr : aeval (-μ / A) f = 0 := by
    rcases mul_eq_zero.1 h2.symm with h | h
    · exact absurd h (pow_ne_zero _ (mul_ne_zero hA0 (by simp [hμ0])))
    · rw [show 1 / (A * (-1 / μ)) = -μ / A by field_simp] at h; exact h
  have hAZ : (f.coeff f.natDegree : ℤ) ≠ 0 := by exact_mod_cast hf.leading_ne_zero
  set P := Q.comp (C (-(f.coeff f.natDegree : ℤ)) * X) with hP
  have hP0 : P ≠ 0 := by
    intro h0
    rw [hP, comp_eq_zero_iff] at h0
    rcases h0 with h0 | ⟨_, h0⟩
    · exact hQ h0
    · have := congrArg natDegree h0
      rw [natDegree_C_mul_X _ (by simpa using hAZ), natDegree_C] at this
      exact one_ne_zero this
  have hPd : P.natDegree < f.natDegree := by rw [hP, natDegree_comp_neg_mul hAZ]; exact hdeg
  apply aeval_ne_zero_of_irreducible hf hirr hP0 hPd hr
  have hlin : aeval (-μ / A) (C (-(f.coeff f.natDegree : ℤ)) * X) = μ := by
    rw [map_mul, aeval_C, aeval_X, algebraMap_int_eq, eq_intCast]
    push_cast
    rw [← hA]
    field_simp
  rw [hP, aeval_comp, hlin]
  exact hQμ

/-! ### The estimates -/

lemma pval_X_sub_one (x : ℝ) : pval [-1, 1] x = x - 1 := by simp [pval]; ring

lemma pval_quad (x : ℝ) : pval [1, -3, 1] x = x ^ 2 - 3 * x + 1 := by simp [pval]; ring

lemma toPoly_ne_zero_of_spec {cs : List ℤ} (h : cs.getD (cs.length - 1) 0 = 1) :
    toPoly cs ≠ 0 := by
  intro h0
  have := coeff_toPoly cs (cs.length - 1)
  rw [h0, coeff_zero, h] at this
  exact absurd this (by norm_num)

/-- **The lower bound for `f(1)`.** -/
theorem f1_bound {f : ℕ[X]} (hf : Good f) (hirr : Irreducible (toZ f)) (hd : 4 ≤ f.natDegree) :
    (1159 / 500 : ℝ) ^ f.natDegree ≤ aeval (1 : ℝ) f := by
  set s := (lamR f).roots with hs
  have hpos : ∀ x ∈ s, 0 < x := lamR_roots_pos hf
  have hcard : s.card = f.natDegree := card_lamR_roots hf
  set A : ℝ := s.prod with hAdef
  have hA : (f.coeff f.natDegree : ℝ) = A := coeff_natDegree_eq_prod hf
  have hA1 : 1 ≤ A := by
    rw [← hA]; exact_mod_cast Nat.one_le_iff_ne_zero.2 hf.leading_ne_zero
  have hA0 : 0 < A := by linarith
  have hF : aeval (1 : ℝ) f = (s.map fun x => 1 + x).prod := eval_one_eq_prod hf
  -- the two resultants
  have hR1 : 1 ≤ |(s.map fun x => x - 1).prod| := by
    have := one_le_abs_prod_aeval hf (toPoly [-1, 1])
      (lam_aeval_ne_zero hf hirr (toPoly_ne_zero_of_spec (by decide))
        ((natDegree_toPoly_le _).trans_lt (by simp only [List.length_cons, List.length_nil]; omega)))
    simpa [aeval_toPoly, pval_X_sub_one] using this
  have hR2 : 1 ≤ |(s.map fun x => x ^ 2 - 3 * x + 1).prod| := by
    have := one_le_abs_prod_aeval hf (toPoly [1, -3, 1])
      (lam_aeval_ne_zero hf hirr (toPoly_ne_zero_of_spec (by decide))
        ((natDegree_toPoly_le _).trans_lt (by simp only [List.length_cons, List.length_nil]; omega)))
    simpa [aeval_toPoly, pval_quad] using this
  set k : ℝ := 250000 / 1343281 with hk
  -- pointwise inequality
  have hpt : ∀ x ∈ s, (x - 1) ^ 12 * |x ^ 2 - 3 * x + 1| ^ 5 / x ^ 11 ≤
      ((1 + x) ^ 2 / x * k) ^ 40 := by
    intro x hx
    have hx0 := hpos x hx
    set t := (x - 1) ^ 2 / x with ht
    have ht0 : 0 ≤ t := by positivity
    have h := f1_pointwise t ht0
    have e1 : t ^ 6 * |t - 1| ^ 5 = (x - 1) ^ 12 * |x ^ 2 - 3 * x + 1| ^ 5 / x ^ 11 := by
      have : t - 1 = (x ^ 2 - 3 * x + 1) / x := by rw [ht]; field_simp; ring
      rw [this, abs_div, abs_of_pos hx0, ht]
      field_simp
    have e2 : ((4 + t) * 250000 / 1343281) ^ 40 = ((1 + x) ^ 2 / x * k) ^ 40 := by
      rw [ht, hk]; congr 1; field_simp; ring
    rw [← e1, ← e2]; exact h.le
  have hprod := Multiset.prod_map_le_prod_map₀ _ _
    (fun x hx => by have := hpos x hx; positivity) hpt
  rw [Multiset.prod_map_div, Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.prod_map_pow,
    Multiset.prod_map_pow, Multiset.prod_map_pow, Multiset.prod_map_mul, Multiset.prod_map_div,
    Multiset.prod_map_pow, ← abs_multiset_prod_map, Multiset.map_id', Multiset.map_const',
    Multiset.prod_replicate, hcard] at hprod
  rw [← hAdef, ← hF] at hprod
  -- now: P1^12 * |P2|^5 / A^11 ≤ (f1^2 / A * k^d)^40 (in some arrangement)
  have hP1 : 1 ≤ ((s.map fun x => x - 1).prod) ^ 12 := by
    set P := (s.map fun x => x - 1).prod
    have h2 : 1 ≤ P ^ 2 := by
      have := sq_abs P
      nlinarith [abs_nonneg P]
    have := one_le_pow₀ (n := 6) h2
    rwa [← pow_mul] at this
  have hP2 : 1 ≤ |(s.map fun x => x ^ 2 - 3 * x + 1).prod| ^ 5 := one_le_pow₀ hR2
  have hlow : 1 / A ^ 11 ≤ ((s.map fun x => x - 1).prod) ^ 12 *
      |(s.map fun x => x ^ 2 - 3 * x + 1).prod| ^ 5 / A ^ 11 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have key := hlow.trans hprod
  set F := aeval (1 : ℝ) f with hFdef
  have hF0 : 0 ≤ F := by rw [hF]; exact Multiset.prod_nonneg (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx; have := hpos y hy; positivity)
  have key2 : 1 ≤ F ^ 80 * k ^ (40 * f.natDegree) := by
    have e : (F ^ 2 / A * k ^ f.natDegree) ^ 40 = F ^ 80 * k ^ (40 * f.natDegree) / A ^ 40 := by
      rw [div_mul_eq_mul_div, div_pow, mul_pow, ← pow_mul, ← pow_mul]; ring_nf
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)] at key
    have hA29 : 1 ≤ A ^ 29 := one_le_pow₀ hA1
    have : A ^ 40 ≤ F ^ 80 * k ^ (40 * f.natDegree) * A ^ 11 := by linarith
    have e2 : A ^ 40 = A ^ 29 * A ^ 11 := by rw [← pow_add]
    rw [e2] at this
    have hA11 : 0 < A ^ 11 := by positivity
    nlinarith
  have hk0 : 0 < k := by rw [hk]; norm_num
  have hc : (1159 / 500 : ℝ) ^ 80 * k ^ 40 = 1 := by rw [hk]; norm_num
  have : ((1159 / 500 : ℝ) ^ f.natDegree) ^ 80 ≤ F ^ 80 := by
    have e : ((1159 / 500 : ℝ) ^ f.natDegree) ^ 80 * (k ^ (40 * f.natDegree)) = 1 := by
      rw [← pow_mul, mul_comm f.natDegree 80, pow_mul, pow_mul, ← mul_pow, hc, one_pow]
    have hkp : 0 < k ^ (40 * f.natDegree) := by positivity
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) hF0 (by norm_num)).1 this

/-- **Estimate (2) of the written proof**, with `R = 87/50`: for `f` with natural number
coefficients, constant term `1`, only real zeros, irreducible over `ℤ` and of degree `d ≥ 4`,
`a₁ ≥ (87/50) d`, `a_{d-1} ≥ (87/50) d` and `f(1) ≥ (1159/500)^d`. -/
theorem arith_bounds {f : ℕ[X]} (hf : Good f) (hirr : Irreducible (toZ f))
    (hd : 4 ≤ f.natDegree) :
    87 * f.natDegree ≤ 50 * f.coeff 1 ∧ 87 * f.natDegree ≤ 50 * f.coeff (f.natDegree - 1) ∧
      (1159 / 500 : ℝ) ^ f.natDegree ≤ aeval (1 : ℝ) f := by
  refine ⟨?_, ?_, f1_bound hf hirr hd⟩
  · exact trace_bound_of_nonvanishing hf (by omega) fun q hq =>
      lam_aeval_ne_zero hf hirr (trQs_spec q hq).1 (by have := (trQs_spec q hq).2; omega)
  · have hg := dual_good hf
    have h := trace_bound_of_nonvanishing hg (by rw [natDegree_dual hf]; omega) fun q hq =>
      dual_lam_aeval_ne_zero hf hirr (trQs_spec q hq).1 (by have := (trQs_spec q hq).2; omega)
    rwa [natDegree_dual hf, dual_coeff_one f (by omega)] at h

end BellSkandera
