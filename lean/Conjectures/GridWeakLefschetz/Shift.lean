import Conjectures.GridWeakLefschetz.Duality
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Translation along a vector, and vanishing at a point
-/

namespace GridWeakLefschetz

open MvPolynomial Module

variable {K : Type*} [Field K] {σ ι : Type*} [Fintype σ]

/-- The polynomial `f (z + t p)` in `t`, with coefficients that are polynomials in `z`. -/
noncomputable def shift (p : σ → K) : MvPolynomial σ K →ₐ[K] Polynomial (MvPolynomial σ K) :=
  aeval fun i => Polynomial.C (X i) + Polynomial.C (C (p i)) * Polynomial.X

omit [Fintype σ] in
theorem shift_X (p : σ → K) (i : σ) :
    shift p (X i) = Polynomial.C (X i) + Polynomial.C (C (p i)) * Polynomial.X := aeval_X _ _

omit [Fintype σ] in
theorem shift_C (p : σ → K) (c : K) : shift p (C c) = Polynomial.C (C c) := by
  rw [shift, aeval_C]
  rfl

omit [Fintype σ] in
theorem derivative_shift (p : σ → K) (f : MvPolynomial σ K) :
    Polynomial.derivative (shift p f) = shift p (der p f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [shift_C, Polynomial.derivative_C, ← algebraMap_eq, Derivation.map_algebraMap, map_zero]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f i h =>
    rw [map_mul, Polynomial.derivative_mul, h, Derivation.leibniz, der_X, shift_X,
      map_add (shift p), smul_eq_mul, smul_eq_mul, map_mul (shift p), map_mul (shift p), shift_C,
      shift_X]
    simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul,
      Polynomial.derivative_X]
    ring

omit [Fintype σ] in
theorem iterate_derivative_shift (p : σ → K) (f : MvPolynomial σ K) (k : ℕ) :
    Polynomial.derivative^[k] (shift p f) = shift p ((der p)^[k] f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, derivative_shift, ih, Function.iterate_succ_apply]

omit [Fintype σ] in
theorem coeff_zero_shift (p : σ → K) (f : MvPolynomial σ K) : (shift p f).coeff 0 = f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [shift_C, Polynomial.coeff_C_zero]
  | add f g hf hg => rw [map_add, Polynomial.coeff_add, hf, hg]
  | mul_X f i h => rw [map_mul, Polynomial.mul_coeff_zero, h, shift_X]; simp

omit [Fintype σ] in
/-- Taylor's formula. -/
theorem factorial_mul_coeff_shift (p : σ → K) (f : MvPolynomial σ K) (k : ℕ) :
    (k.factorial : MvPolynomial σ K) * (shift p f).coeff k = (der p)^[k] f := by
  rw [← coeff_zero_shift p ((der p)^[k] f), ← iterate_derivative_shift,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]

variable [CharZero K]

omit [Fintype σ] in
theorem iterate_der_eq_zero_iff (p : σ → K) (f : MvPolynomial σ K) (d : ℕ) :
    (der p)^[d] f = 0 ↔ ∀ k, d ≤ k → (shift p f).coeff k = 0 := by
  constructor
  · intro h k hk
    have h1 := factorial_mul_coeff_shift p f k
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h2 : (der p)^[d + e] f = 0 := by
      rw [add_comm, Function.iterate_add_apply, h]
      exact iterate_map_zero _ _
    rw [h2] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  · intro h
    rw [← factorial_mul_coeff_shift, h d le_rfl, mul_zero]

omit [Fintype σ] in
theorem iterate_der_eq_zero_iff_degree (p : σ → K) (f : MvPolynomial σ K) (d : ℕ) :
    (der p)^[d] f = 0 ↔ (shift p f).degree < d := by
  rw [iterate_der_eq_zero_iff, Polynomial.degree_lt_iff_coeff_zero]

omit [Fintype σ] in
theorem der_eq_zero_iff (p : σ → K) (f : MvPolynomial σ K) :
    der p f = 0 ↔ shift p f = Polynomial.C f := by
  have h := iterate_der_eq_zero_iff_degree p f 1
  rw [Function.iterate_one] at h
  rw [h]
  constructor
  · intro h'
    refine Polynomial.ext fun k => ?_
    rcases k with _ | k
    · rw [coeff_zero_shift, Polynomial.coeff_C_zero]
    · rw [(Polynomial.degree_lt_iff_coeff_zero _ 1).1 h' _ (by omega), Polynomial.coeff_C_succ]
  · intro h'
    rw [h']
    exact Polynomial.degree_C_le.trans_lt (by norm_num)

theorem coeff_shift_isHomogeneous (p : σ → K) {f : MvPolynomial σ K} {n : ℕ}
    (h : f.IsHomogeneous n) (k : ℕ) : ((shift p f).coeff k).IsHomogeneous (n - k) := by
  have h1 := der_iterate_isHomogeneous p h k
  rw [← factorial_mul_coeff_shift] at h1
  have h2 := h1.C_mul ((k.factorial : K)⁻¹)
  have h3 : (k.factorial : MvPolynomial σ K) = C (k.factorial : K) := by simp
  rwa [h3, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero), C_1,
    one_mul] at h2

omit [Fintype σ] [CharZero K] in
theorem aeval_mul_of_isHomogeneous {A : Type*} [CommRing A] [Algebra K A] {f : MvPolynomial σ K}
    {n : ℕ} (h : f.IsHomogeneous n) (t : A) (w : σ → A) :
    aeval (fun i => t * w i) f = t ^ n * aeval w f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [aeval_monomial, aeval_monomial, h.degree_eq_sum_deg_support hm]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

/-- A form of degree `n` whose `d`-th derivative in the direction `p` is zero vanishes to order
`n + 1 - d` at `p`: its value at `p + t w` is divisible by this power of `t`. -/
theorem pow_dvd_aeval {A : Type*} [CommRing A] [Algebra K A] (p : σ → K) {f : MvPolynomial σ K}
    {n d : ℕ} (h : f.IsHomogeneous n) (h' : (der p)^[d] f = 0) (t : A) (w : σ → A) :
    t ^ (n + 1 - d) ∣ aeval (fun i => algebraMap K A (p i) + t * w i) f := by
  have h1 : aeval (fun i => algebraMap K A (p i) + t * w i) f =
      (shift p f).eval₂ (aeval (R := K) fun i => t * w i).toRingHom 1 := by
    have : ((aeval (fun i => algebraMap K A (p i) + t * w i)).toRingHom : MvPolynomial σ K →+* A) =
        (Polynomial.eval₂RingHom (aeval (R := K) fun i => t * w i).toRingHom 1).comp
          (shift p).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
      · simp
      · simp [shift_X, add_comm]
    exact congrArg (fun F => F f) this
  rw [h1, Polynomial.eval₂_eq_sum_range]
  refine Finset.dvd_sum fun k _ => ?_
  rw [one_pow, mul_one]
  by_cases hk : d ≤ k
  · rw [(iterate_der_eq_zero_iff p f d).1 h' k hk, map_zero]
    exact dvd_zero _
  · change _ ∣ aeval (fun i => t * w i) _
    rw [aeval_mul_of_isHomogeneous (coeff_shift_isHomogeneous p h k)]
    exact (pow_dvd_pow t (by omega)).mul_right _

end GridWeakLefschetz
