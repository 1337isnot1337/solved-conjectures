import Conjectures.BellSkandera.Analytic
import Conjectures.BellSkandera.RealRooted
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Bell–Skandera: arithmetic of the zeros

Let `f = 1 + a₁ z + ⋯ + a_d z^d` have natural number coefficients and only real zeros, and write
`f = ∏ (1 + λᵢ z)`. The `λᵢ` are the zeros of the monic integer polynomial
`lamPoly f = X^d f(-1/X)`; they are positive reals.

* `coeff_eq_esymm`: `a_j = e_j(λ)`.
* `one_le_abs_prod_aeval`: for an integer polynomial `P` with `P(λᵢ) ≠ 0` for all `i`,
  `|∏ P(λᵢ)| ≥ 1`, because the product is a resultant.
* `trace_bound_of_nonvanishing`: if no `λᵢ` is a zero of the ten auxiliary polynomials, then
  `a₁ ≥ (87/50) d` (the auxiliary function of Smyth's method, certified in `Analytic.lean`).
* `lam_aeval_ne_zero`: if `f` is irreducible over `ℤ`, no `λᵢ` is a zero of a nonzero integer
  polynomial of degree less than `d`.
-/

namespace BellSkandera

open Polynomial Finset

/-! ### The reversed polynomial -/

/-- `lamZ P = X ^ deg P · P(-1/X)`, coefficient by coefficient. -/
noncomputable def lamZ (P : ℤ[X]) : ℤ[X] :=
  ∑ j ∈ range (P.natDegree + 1), C ((-1) ^ j * P.coeff j) * X ^ (P.natDegree - j)

lemma lamZ_coeff (P : ℤ[X]) (k : ℕ) :
    (lamZ P).coeff k =
      if k ≤ P.natDegree then (-1) ^ (P.natDegree - k) * P.coeff (P.natDegree - k) else 0 := by
  unfold lamZ
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single (P.natDegree - k)]
    · split_ifs with h
      · rfl
      · omega
    · intro j hj hne
      rw [mem_range] at hj
      simp only [show k ≠ P.natDegree - j by omega, ↓reduceIte]
    · intro h; exact absurd (mem_range.2 (by omega)) h
  · apply Finset.sum_eq_zero
    intro j hj
    simp only [show k ≠ P.natDegree - j by omega, ↓reduceIte]

lemma natDegree_lamZ_le (P : ℤ[X]) : (lamZ P).natDegree ≤ P.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [lamZ_coeff]
  simp only [show ¬ k ≤ P.natDegree by omega, ↓reduceIte]

lemma lamZ_ne_zero {P : ℤ[X]} (hP : P ≠ 0) : lamZ P ≠ 0 := by
  intro h
  have := lamZ_coeff P 0
  simp only [h, coeff_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero] at this
  have hl : P.coeff P.natDegree ≠ 0 := by
    have := leadingCoeff_ne_zero.2 hP; rwa [leadingCoeff] at this
  have : (-1 : ℤ) ^ P.natDegree * P.coeff P.natDegree ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hl
  omega

lemma aeval_lamZ {K : Type*} [Field K] (P : ℤ[X]) {y : K} (hy : y ≠ 0) :
    aeval y (lamZ P) = y ^ P.natDegree * aeval (-1 / y) P := by
  unfold lamZ
  rw [map_sum, aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ P.natDegree := by rw [mem_range] at hj; omega
  rw [map_mul, aeval_C, map_pow, aeval_X, zsmul_eq_mul]
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  rw [div_pow, neg_one_pow_eq_pow_mod_two (R := K)]
  have e : y ^ P.natDegree = y ^ (P.natDegree - j) * y ^ j := by
    rw [← pow_add]; congr 1; omega
  rw [e]
  have hyj : y ^ j ≠ 0 := pow_ne_zero _ hy
  rw [neg_one_pow_eq_pow_mod_two (R := K)]
  field_simp

/-! ### The polynomial of the `λᵢ` -/

/-- The integer polynomial with the same coefficients as `f`. -/
noncomputable abbrev toZ (f : ℕ[X]) : ℤ[X] := f.map (algebraMap ℕ ℤ)

/-- `lamPoly f = X ^ d f(-1/X)`; its zeros are the `λᵢ` with `f = ∏ (1 + λᵢ z)`. -/
noncomputable def lamPoly (f : ℕ[X]) : ℤ[X] := lamZ (toZ f)

lemma natDegree_toZ (f : ℕ[X]) : (toZ f).natDegree = f.natDegree :=
  natDegree_map_eq_of_injective (fun a b h => by exact_mod_cast h) f

lemma coeff_toZ (f : ℕ[X]) (j : ℕ) : (toZ f).coeff j = (f.coeff j : ℤ) := by
  simp [toZ, coeff_map]

lemma lamPoly_coeff (f : ℕ[X]) {j : ℕ} (hj : j ≤ f.natDegree) :
    (lamPoly f).coeff (f.natDegree - j) = (-1) ^ j * (f.coeff j : ℤ) := by
  rw [lamPoly, lamZ_coeff, natDegree_toZ]
  simp only [show f.natDegree - j ≤ f.natDegree by omega, ↓reduceIte, coeff_toZ,
    show f.natDegree - (f.natDegree - j) = j by omega]

lemma lamPoly_monic (f : ℕ[X]) (h0 : f.coeff 0 = 1) : (lamPoly f).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one f.natDegree
  · have := natDegree_lamZ_le (toZ f); rwa [natDegree_toZ] at this
  · have := lamPoly_coeff f (Nat.zero_le _)
    rw [Nat.sub_zero, h0] at this; simpa using this

lemma natDegree_lamPoly (f : ℕ[X]) (h0 : f.coeff 0 = 1) :
    (lamPoly f).natDegree = f.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · have := natDegree_lamZ_le (toZ f); rwa [natDegree_toZ] at this
  · have := lamPoly_coeff f (Nat.zero_le _)
    rw [Nat.sub_zero, h0] at this; simp [this]

lemma aeval_lamPoly {K : Type*} [Field K] (f : ℕ[X]) {y : K} (hy : y ≠ 0) :
    aeval y (lamPoly f) = y ^ f.natDegree * aeval (-1 / y) f := by
  rw [lamPoly, aeval_lamZ _ hy, natDegree_toZ, aeval_map_algebraMap]

/-- A polynomial with natural number coefficients and constant term `1` is at least `1` on
`[0, ∞)`. -/
lemma one_le_aeval_of_nonneg (f : ℕ[X]) (h0 : f.coeff 0 = 1) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ aeval x f := by
  rw [aeval_eq_sum_range]
  have hterm : ∀ i ∈ range (f.natDegree + 1), (0 : ℝ) ≤ f.coeff i • x ^ i := by
    intro i _; rw [nsmul_eq_mul]; positivity
  have := Finset.single_le_sum hterm (mem_range.2 (Nat.succ_pos _))
  simpa [h0] using this

/-! ### The zeros `λᵢ` -/

/-- `lamPoly f` over the reals. -/
noncomputable abbrev lamR (f : ℕ[X]) : ℝ[X] := (lamPoly f).map (algebraMap ℤ ℝ)

/-- The hypotheses on `f` used throughout: constant term `1` and only real zeros. -/
structure Good (f : ℕ[X]) : Prop where
  coeff_zero : f.coeff 0 = 1
  real : ∀ z : ℂ, aeval z f = 0 → z.im = 0

lemma Good.ne_zero {f : ℕ[X]} (hf : Good f) : f ≠ 0 := by
  intro h; have := hf.coeff_zero; simp [h] at this

lemma Good.leading_ne_zero {f : ℕ[X]} (hf : Good f) : f.coeff f.natDegree ≠ 0 := by
  have := leadingCoeff_ne_zero.2 hf.ne_zero; rwa [leadingCoeff] at this

lemma lamPoly_coeff_zero (f : ℕ[X]) :
    (lamPoly f).coeff 0 = (-1) ^ f.natDegree * (f.coeff f.natDegree : ℤ) := by
  have := lamPoly_coeff f (le_refl f.natDegree)
  rwa [Nat.sub_self] at this

lemma lam_root_ne_zero {K : Type*} [Field K] [CharZero K] {f : ℕ[X]} (hf : Good f) {y : K}
    (hy : aeval y (lamPoly f) = 0) : y ≠ 0 := by
  rintro rfl
  rw [← coeff_zero_eq_aeval_zero', lamPoly_coeff_zero] at hy
  have h1 : ((-1 : ℤ) ^ f.natDegree * (f.coeff f.natDegree : ℤ) : K) ≠ 0 := by
    push_cast
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast hf.leading_ne_zero)
  exact h1 (by simpa using hy)

lemma lamR_real_zeros {f : ℕ[X]} (hf : Good f) :
    ∀ z : ℂ, aeval z (lamR f) = 0 → z.im = 0 := by
  intro z hz
  rw [aeval_map_algebraMap] at hz
  have hz0 := lam_root_ne_zero hf hz
  rw [aeval_lamPoly f hz0] at hz
  have h2 : aeval (-1 / z) f = 0 := by
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd h (pow_ne_zero _ hz0)
    · exact h
  have him := hf.real _ h2
  have hw : -1 / z = (((-1 / z).re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
  have : z = -1 / (((-1 / z).re : ℝ) : ℂ) := by
    rw [← hw]; field_simp
  rw [this]
  simp [Complex.div_im]

lemma lamR_monic {f : ℕ[X]} (hf : Good f) : (lamR f).Monic :=
  (lamPoly_monic f hf.coeff_zero).map _

lemma natDegree_lamR {f : ℕ[X]} (hf : Good f) : (lamR f).natDegree = f.natDegree := by
  rw [(lamPoly_monic f hf.coeff_zero).natDegree_map, natDegree_lamPoly f hf.coeff_zero]

lemma card_lamR_roots {f : ℕ[X]} (hf : Good f) :
    (lamR f).roots.card = f.natDegree := by
  rw [card_roots_of_real_zeros _ (lamR f) rfl (lamR_monic hf).ne_zero (lamR_real_zeros hf),
    natDegree_lamR hf]

lemma lamR_roots_pos {f : ℕ[X]} (hf : Good f) : ∀ x ∈ (lamR f).roots, 0 < x := by
  intro x hx
  have hx' : aeval x (lamPoly f) = 0 := by
    have := (mem_roots (lamR_monic hf).ne_zero).1 hx
    rwa [IsRoot, eval_map_algebraMap] at this
  have hx0 := lam_root_ne_zero hf hx'
  rw [aeval_lamPoly f hx0] at hx'
  have h2 : aeval (-1 / x) f = 0 := by
    rcases mul_eq_zero.1 hx' with h | h
    · exact absurd h (pow_ne_zero _ hx0)
    · exact h
  by_contra hneg
  push Not at hneg
  have hlt : x < 0 := lt_of_le_of_ne hneg hx0
  have : 0 ≤ -1 / x := by
    rw [div_nonneg_iff]; right; constructor <;> linarith
  have := one_le_aeval_of_nonneg f hf.coeff_zero this
  linarith

lemma lamR_eq_prod {f : ℕ[X]} (hf : Good f) :
    ((lamR f).roots.map fun a => X - C a).prod = lamR f := by
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (by rw [card_lamR_roots hf, natDegree_lamR hf] : (lamR f).roots.card = (lamR f).natDegree)
  rwa [(lamR_monic hf).leadingCoeff, C_1, one_mul] at h

/-- **Vieta.** `a_j = e_j(λ)`. -/
theorem coeff_eq_esymm {f : ℕ[X]} (hf : Good f) {j : ℕ} (hj : j ≤ f.natDegree) :
    (f.coeff j : ℝ) = (lamR f).roots.esymm j := by
  have h1 : (lamR f).coeff (f.natDegree - j) = (-1) ^ j * (f.coeff j : ℝ) := by
    rw [coeff_map, lamPoly_coeff f hj]; simp
  have h2 := Multiset.prod_X_sub_C_coeff (lamR f).roots
    (k := f.natDegree - j) (by rw [card_lamR_roots hf]; omega)
  rw [lamR_eq_prod hf, card_lamR_roots hf, h1,
    show f.natDegree - (f.natDegree - j) = j by omega] at h2
  have hs : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have := congrArg (fun t => (-1 : ℝ) ^ j * t) h2
  rw [← mul_assoc, ← mul_assoc, ← sq, hs, one_mul, one_mul] at this
  exact this

/-- `a₁ = ∑ λᵢ`. -/
theorem coeff_one_eq_sum {f : ℕ[X]} (hf : Good f) (hd : 1 ≤ f.natDegree) :
    (f.coeff 1 : ℝ) = (lamR f).roots.sum := by
  rw [coeff_eq_esymm hf hd, esymm_one_eq_sum]

/-- `f(1) = ∏ (1 + λᵢ)`. -/
theorem eval_one_eq_prod {f : ℕ[X]} (hf : Good f) :
    aeval (1 : ℝ) f = ((lamR f).roots.map fun x => 1 + x).prod := by
  have hP := lamR_eq_prod hf
  have hc := card_lamR_roots hf
  set s := (lamR f).roots with hs
  have h1 := aeval_lamPoly (K := ℝ) f (y := -1) (by norm_num)
  have h2 : aeval (-1 : ℝ) (lamPoly f) = (s.map fun x => -1 - x).prod := by
    rw [← eval_map_algebraMap]
    change eval (-1) (lamR f) = _
    rw [← hP, eval_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun x _ => ?_
    simp
  have h3 : (s.map fun x => -1 - x).prod = (-1) ^ f.natDegree * (s.map fun x => 1 + x).prod := by
    rw [← hc]
    have : ∀ x : ℝ, -1 - x = -1 * (1 + x) := fun x => by ring
    simp only [this, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
  rw [h2, h3, show (-1 : ℝ) / (-1) = 1 by norm_num] at h1
  have hs' : ((-1 : ℝ) ^ f.natDegree) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_left_cancel₀ hs' h1).symm

/-- `a_d = ∏ λᵢ`. -/
theorem coeff_natDegree_eq_prod {f : ℕ[X]} (hf : Good f) :
    (f.coeff f.natDegree : ℝ) = (lamR f).roots.prod := by
  have hP := lamR_eq_prod hf
  have hc := card_lamR_roots hf
  set s := (lamR f).roots with hs
  have h1 : (lamR f).eval 0 = (-1) ^ f.natDegree * (f.coeff f.natDegree : ℝ) := by
    rw [← coeff_zero_eq_eval_zero, coeff_map, lamPoly_coeff_zero]; simp
  have h2 : (lamR f).eval 0 = (-1) ^ f.natDegree * s.prod := by
    rw [← hP, eval_multiset_prod, Multiset.map_map, ← hc]
    have : (s.map (eval 0 ∘ fun a => X - C a)) = s.map (fun x => -1 * x) := by
      refine Multiset.map_congr rfl fun x _ => ?_
      simp
    rw [this, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
      Multiset.map_id']
  rw [h1] at h2
  have hs' : ((-1 : ℝ) ^ f.natDegree) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_left_cancel₀ hs' h2

/-! ### Products over the zeros are integers -/

/-- `∏ P(λᵢ)` is the resultant of `lamPoly f` and `P`. -/
theorem prod_aeval_eq_resultant {f : ℕ[X]} (hf : Good f) (P : ℤ[X]) :
    ((lamR f).roots.map fun x => aeval x P).prod =
      ((resultant (lamPoly f) P (lamPoly f).natDegree P.natDegree : ℤ) : ℝ) := by
  have hs : (lamR f).Splits := by
    rw [splits_iff_card_roots, card_lamR_roots hf, natDegree_lamR hf]
  have h := resultant_eq_prod_eval (lamR f) (P.map (algebraMap ℤ ℝ)) P.natDegree
    (natDegree_map_le) hs
  rw [(lamR_monic hf).leadingCoeff, one_pow, one_mul,
    (lamPoly_monic f hf.coeff_zero).natDegree_map, resultant_map_map] at h
  rw [algebraMap_int_eq, eq_intCast] at h
  rw [h]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  rw [aeval_def, eval₂_eq_eval_map]
  rfl

/-- If no `λᵢ` is a zero of the integer polynomial `P`, then `|∏ P(λᵢ)| ≥ 1`. -/
theorem one_le_abs_prod_aeval {f : ℕ[X]} (hf : Good f) (P : ℤ[X])
    (hP : ∀ x ∈ (lamR f).roots, aeval x P ≠ 0) :
    1 ≤ |((lamR f).roots.map fun x => aeval x P).prod| := by
  rw [prod_aeval_eq_resultant hf P]
  have hne : ((lamR f).roots.map fun x => aeval x P).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro h
    obtain ⟨x, hx, h0⟩ := Multiset.mem_map.1 h
    exact hP x hx h0
  rw [prod_aeval_eq_resultant hf P] at hne
  have hz : resultant (lamPoly f) P (lamPoly f).natDegree P.natDegree ≠ 0 := by
    intro h; apply hne; rw [h]; simp
  have : (1 : ℝ) ≤ |((resultant (lamPoly f) P (lamPoly f).natDegree P.natDegree : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hz
  exact this

/-! ### The trace bound -/

/-- The integer polynomial with coefficient list `cs`. -/
noncomputable def toPoly : List ℤ → ℤ[X]
  | [] => 0
  | c :: cs => C c + X * toPoly cs

lemma aeval_toPoly (cs : List ℤ) (x : ℝ) : aeval x (toPoly cs) = pval cs x := by
  induction cs with
  | nil => simp [toPoly, pval]
  | cons c cs ih => simp [toPoly, pval, ih]

lemma coeff_toPoly (cs : List ℤ) (k : ℕ) : (toPoly cs).coeff k = cs.getD k 0 := by
  induction cs generalizing k with
  | nil => simp [toPoly]
  | cons c cs ih =>
    rcases k with _ | k
    · simp [toPoly]
    · simp only [toPoly, coeff_add, coeff_C, coeff_X_mul, ih]
      simp

lemma natDegree_toPoly_le (cs : List ℤ) : (toPoly cs).natDegree ≤ cs.length - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_toPoly, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

lemma abs_multiset_prod_map (s : Multiset ℝ) (g : ℝ → ℝ) :
    |(s.map g).prod| = (s.map fun x => |g x|).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [abs_mul, ih]

/-- `∏_Q |∏ᵢ Q(λᵢ)| ^ n_Q`. -/
noncomputable def prodQ (s : Multiset ℝ) : List (List ℤ × ℕ) → ℝ
  | [] => 1
  | q :: qs => |(s.map (pval q.1)).prod| ^ q.2 * prodQ s qs

lemma prod_lhsVal (s : Multiset ℝ) (qs : List (List ℤ × ℕ)) :
    (s.map (lhsVal qs)).prod = prodQ s qs := by
  induction qs with
  | nil => simp [lhsVal, prodQ]
  | cons q qs ih =>
    simp only [lhsVal, prodQ]
    rw [Multiset.prod_map_mul, Multiset.prod_map_pow, ih]
    congr 2
    exact (abs_multiset_prod_map s _).symm

lemma one_le_prodQ (s : Multiset ℝ) (qs : List (List ℤ × ℕ))
    (h : ∀ q ∈ qs, 1 ≤ |(s.map (pval q.1)).prod|) : 1 ≤ prodQ s qs := by
  induction qs with
  | nil => simp [prodQ]
  | cons q qs ih =>
    simp only [prodQ]
    have h1 := one_le_pow₀ (n := q.2) (h q (List.mem_cons_self))
    have h2 := ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    nlinarith

/-- **Trace bound from the auxiliary function.** If `s` is a multiset of positive reals and
`|∏_{x ∈ s} Q(x)| ≥ 1` for each of the ten auxiliary polynomials `Q`, then
`∑ s ≥ (87/50) · #s`. -/
theorem trace_ineq (s : Multiset ℝ) (hpos : ∀ x ∈ s, 0 < x)
    (h : ∀ q ∈ trQs, 1 ≤ |(s.map (pval q.1)).prod|) :
    87 * (s.card : ℝ) ≤ 50 * s.sum := by
  have h1 := one_le_prodQ s trQs h
  rw [← prod_lhsVal] at h1
  have h2 : (s.map (lhsVal trQs)).prod ≤ (s.map fun x => Real.exp (500 * (x - 87 / 50))).prod :=
    Multiset.prod_map_le_prod_map₀ _ _ (fun x _ => lhsVal_nonneg _ _)
      (fun x hx => trace_pointwise x (hpos x hx).le)
  have he : (s.map fun x => Real.exp (500 * (x - 87 / 50))).prod =
      Real.exp ((s.map fun x => 500 * (x - 87 / 50)).sum) := by
    rw [Real.exp_multiset_sum, Multiset.map_map]; rfl
  rw [he] at h2
  have h3 : (s.map fun x => 500 * (x - 87 / 50)).sum = 500 * (s.sum - 87 / 50 * s.card) := by
    rw [Multiset.sum_map_mul_left, Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate,
      Multiset.map_id']
    simp [nsmul_eq_mul]; ring
  rw [h3] at h2
  have h4 : 1 ≤ Real.exp (500 * (s.sum - 87 / 50 * s.card)) := h1.trans h2
  have h5 := Real.add_one_le_exp (500 * (s.sum - 87 / 50 * s.card))
  by_contra hc
  push Not at hc
  have : 500 * (s.sum - 87 / 50 * s.card) < 0 := by linarith
  have : Real.exp (500 * (s.sum - 87 / 50 * s.card)) < 1 := by
    simpa using Real.exp_lt_exp.2 this
  linarith

lemma trQs_spec : ∀ q ∈ trQs, toPoly q.1 ≠ 0 ∧ (toPoly q.1).natDegree ≤ 3 := by
  intro q hq
  have hlen : q.1.length ≤ 4 ∧ q.1.getD (q.1.length - 1) 0 = 1 := by
    simp only [trQs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨fun h0 => ?_, (natDegree_toPoly_le _).trans (by omega)⟩
  have := coeff_toPoly q.1 (q.1.length - 1)
  rw [h0, coeff_zero, hlen.2] at this
  exact absurd this (by norm_num)

/-- **Trace bound for the zeros.** If none of the `λᵢ` is a zero of one of the ten auxiliary
polynomials, then `50 a₁ ≥ 87 d`. -/
theorem trace_bound_of_nonvanishing {f : ℕ[X]} (hf : Good f) (hd : 1 ≤ f.natDegree)
    (hne : ∀ q ∈ trQs, ∀ x ∈ (lamR f).roots, aeval x (toPoly q.1) ≠ 0) :
    87 * f.natDegree ≤ 50 * f.coeff 1 := by
  have h := trace_ineq (lamR f).roots (lamR_roots_pos hf) (fun q hq => by
    have := one_le_abs_prod_aeval hf (toPoly q.1) (hne q hq)
    simpa [aeval_toPoly] using this)
  rw [card_lamR_roots hf, ← coeff_one_eq_sum hf hd] at h
  exact_mod_cast h

/-! ### Nonvanishing from irreducibility -/

lemma isPrimitive_toZ {f : ℕ[X]} (hf : Good f) : (toZ f).IsPrimitive := by
  intro c hc
  rw [C_dvd_iff_dvd_coeff] at hc
  have := hc 0
  rw [coeff_toZ, hf.coeff_zero] at this
  exact isUnit_of_dvd_one (by exact_mod_cast this)

/-- If `f` is irreducible over `ℤ`, then no real zero of `f` is a zero of a nonzero integer
polynomial of smaller degree. -/
theorem aeval_ne_zero_of_irreducible {f : ℕ[X]} (hf : Good f) (hirr : Irreducible (toZ f))
    {P : ℤ[X]} (hP : P ≠ 0) (hdeg : P.natDegree < f.natDegree) {r : ℝ}
    (hr : aeval r f = 0) : aeval r P ≠ 0 := by
  have hq : Irreducible ((toZ f).map (algebraMap ℤ ℚ)) :=
    (isPrimitive_toZ hf).irreducible_iff_irreducible_map_fraction_map.1 hirr
  have hndvd : ¬ (toZ f).map (algebraMap ℤ ℚ) ∣ P.map (algebraMap ℤ ℚ) := by
    intro hdvd
    have hP' : P.map (algebraMap ℤ ℚ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 hP
    have := natDegree_le_of_dvd hdvd hP'
    rw [natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int,
      natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int, natDegree_toZ] at this
    omega
  obtain ⟨a, b, hab⟩ := (hq.coprime_iff_not_dvd).2 hndvd
  intro hP0
  have := congrArg (aeval r) hab
  rw [map_add, map_mul, map_mul, map_one, aeval_map_algebraMap, aeval_map_algebraMap,
    aeval_map_algebraMap, hr, hP0, mul_zero, mul_zero, add_zero] at this
  exact zero_ne_one this

/-- Under irreducibility, no `λᵢ` is a zero of a nonzero integer polynomial of smaller degree. -/
theorem lam_aeval_ne_zero {f : ℕ[X]} (hf : Good f) (hirr : Irreducible (toZ f))
    {Q : ℤ[X]} (hQ : Q ≠ 0) (hdeg : Q.natDegree < f.natDegree) :
    ∀ x ∈ (lamR f).roots, aeval x Q ≠ 0 := by
  intro x hx hQx
  have hx' : aeval x (lamPoly f) = 0 := by
    have := (mem_roots (lamR_monic hf).ne_zero).1 hx
    rwa [IsRoot, eval_map_algebraMap] at this
  have hx0 := lam_root_ne_zero hf hx'
  rw [aeval_lamPoly f hx0] at hx'
  have hr : aeval (-1 / x) f = 0 := by
    rcases mul_eq_zero.1 hx' with h | h
    · exact absurd h (pow_ne_zero _ hx0)
    · exact h
  have hr0 : (-1 / x) ≠ 0 := by
    rw [div_ne_zero_iff]; exact ⟨by norm_num, hx0⟩
  apply aeval_ne_zero_of_irreducible hf hirr (lamZ_ne_zero hQ)
    ((natDegree_lamZ_le Q).trans_lt hdeg) hr
  rw [aeval_lamZ Q hr0, show -1 / (-1 / x) = x by field_simp, hQx, mul_zero]

end BellSkandera
