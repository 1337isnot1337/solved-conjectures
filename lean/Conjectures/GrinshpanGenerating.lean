import Conjectures.GrinshpanSlitLimits

/-!
# Bivariate generating series for the first column

The outer variable is u and the inner one is z. Restoring the powers of z
removed in the definitions of row and factors gives respectively the series S
in (2) and its logarithmic derivative in u. All operations take place in the
iterated formal power series ring.
-/

namespace Grinshpan.Flow.Generating
open Finset PowerSeries
open Radial
noncomputable section

abbrev Series := PowerSeries ℂ
abbrev Bivariate := PowerSeries Series

/-- The series with coefficients [vᵖ]H(v) · f(z)ᵖ in the variable u. -/
def argument (f H : Series) : Bivariate := mk fun p => C (coeff p H) * f^p

/-- Restore zᵖ in every coefficient indexed by p. -/
def restore (r : ℕ → Series) : Bivariate := mk fun p => X^p * r p

/-- The Euler operator in u. -/
def outer (S : Bivariate) : Bivariate := mk fun p => (p:Series) * coeff p S

theorem coeff_argument (f H : Series) (p : ℕ) :
    coeff p (argument f H) = C (coeff p H) * f^p := coeff_mk _ _

theorem coeff_restore (r : ℕ → Series) (p : ℕ) :
    coeff p (restore r) = X^p * r p := coeff_mk _ _

theorem coeff_outer (S : Bivariate) (p : ℕ) :
    coeff p (outer S) = (p:Series) * coeff p S := coeff_mk _ _

variable {f g : Series}

/-- The shift in row discards only vanishing coefficients. -/
theorem recover_row (hf : constantCoeff f = 0)
    (hfg : ∀ n, coeff n (initial f g n) = coeff n X) {p : ℕ} (hp : 0 < p) :
    X^(p+1) * row f g p = remainder f g p 1 := by
  ext n
  rw [coeff_X_pow_mul']
  split
  · rw [row_coeff _ _ hp,show n-(p+1)+p+1=n by omega]
  · have he : coeff n (initial f (g^1) p) = coeff n X := by
      rw [pow_one,initial_low hf (by omega),hfg]
    have ht := coordinate f g p 1 n
    rw [he,coeff_X] at ht
    have hz : (-1:ℂ)^(p-1) * coeff n (remainder f g p 1) = 0 :=
      add_left_cancel (ht.symm.trans (add_zero _).symm)
    exact ((mul_eq_zero.mp hz).resolve_left (by simp)).symm

private theorem row_step (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hfg : ∀ n, coeff n (initial f g n) = coeff n X) (p : ℕ) :
    X * (X^(p+1) * row f g (p+1) + X^p * row f g p) =
      C (coeff (p+1) (reflect g)) * f^(p+1) := by
  rw [mul_add,← mul_assoc,← mul_assoc,← pow_succ',← pow_succ',recover_row hf hfg (by omega),
    coeff_reflect,map_neg,map_mul,map_pow,map_neg,map_one]
  cases p with
  | zero =>
    have h0 : initial f g 0 = 0 := by simp [initial,hg]
    rw [remainder,pow_one,initial_next,h0]
    simp [row]
  | succ p =>
    rw [recover_row hf hfg (Nat.succ_pos p),remainder,remainder,initial_next,
      show p.succ+1-1 = p+1 by omega,show p.succ-1 = p by omega,pow_one,pow_one]
    simp only [Nat.succ_eq_add_one,pow_succ]
    ring

/-- Equation (2) after multiplication by z(1+u). -/
theorem first_column (hf : constantCoeff f = 0) (h₁ : coeff 1 f = 1) :
    C X * ((1+X) * restore (row f (rev f))) = C X + argument f (reflect (rev f)) := by
  have hfg : ∀ n, coeff n (initial f (rev f) n) = coeff n X := by
    apply (initial_inverse_iff hf h₁).mpr
    rw [rev,dite_eq_left h₁]
    rfl
  ext p : 1
  rw [coeff_C_mul,add_mul,one_mul,map_add,map_add,coeff_argument,coeff_restore]
  cases p with
  | zero =>
    have hz : coeff 0 (reflect (rev f)) = 0 := by
      rw [coeff_reflect,coeff_zero_eq_constantCoeff_apply,rev_const]
      simp
    rw [hz]
    simp [row]
  | succ p =>
    rw [coeff_succ_X_mul,coeff_restore,coeff_C,ite_eq_right (Nat.succ_ne_zero _),zero_add]
    exact row_step hf (rev_const f) hfg p

/-- The existing factorization recurrence expresses u ∂ᵤ S = A S. -/
theorem logarithmic (r : ℕ → Series) (h : r 0 = 1) :
    outer (restore r) = restore (factors r) * restore r := by
  ext p : 1
  rw [coeff_outer,coeff_restore,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    mul_left_comm,← map_natCast (C : ℂ →+* Series),factorization r h,mul_sum]
  exact sum_congr rfl fun i hi => by
    rw [coeff_restore,coeff_restore]
    rw [show (X:Series)^p = X^i * X^(p-i) by
      rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]]
    ring

theorem argument_mul (f H K : Series) :
    argument f (H*K) = argument f H * argument f K := by
  ext p : 1
  rw [coeff_argument,coeff_mul,coeff_mul,map_sum,sum_mul]
  refine sum_congr rfl fun ij hij => ?_
  have he : f^p = f^ij.1 * f^ij.2 := by rw [← pow_add,mem_antidiagonal.mp hij]
  rw [coeff_argument,coeff_argument,map_mul,he]
  ring

theorem argument_pow (f H : Series) (i : ℕ) :
    argument f (H^i) = argument f H ^ i := by
  induction i with
  | zero =>
    ext j : 1
    rw [pow_zero,pow_zero,coeff_argument,coeff_one,coeff_one]
    split <;> simp_all
  | succ i ih => rw [pow_succ,argument_mul,ih,pow_succ]

/-- The sum of the positive powers of λH(uf). -/
def powers (l : ℂ) (f H : Series) := positivePowers (C (C l) * argument f H)

theorem coeff_powers (l : ℂ) (f H : Series) (p : ℕ) :
    coeff p (powers l f H) =
      C (∑ k ∈ range p, l^(k+1) * coeff p (H^(k+1))) * f^p := by
  rw [powers,positivePowers,coeff_mk,map_sum,map_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_pow,← map_pow,coeff_C_mul,← argument_pow,coeff_argument,map_mul,
    map_pow (C : ℂ →+* Series) l,mul_assoc]

private theorem truncate {Y : Bivariate} (hy : constantCoeff Y = 0) {n m : ℕ} (hm : n ≤ m) :
    coeff n (positivePowers Y) = coeff n (∑ j ∈ range m, Y^(j+1)) := by
  induction m,hm using Nat.le_induction with
  | base => rw [positivePowers,coeff_mk]
  | succ m hm ih => rw [sum_range_succ,map_add,power_zero hy (by omega),add_zero,ih]

private theorem geometric {Y : Bivariate} (hy : constantCoeff Y = 0) :
    (1-Y)*positivePowers Y = Y := by
  rw [sub_mul,one_mul,sub_eq_iff_eq_add]
  ext n : 1
  have hm : coeff n (Y * positivePowers Y) = coeff n (Y * ∑ j ∈ range n, Y^(j+1)) := by
    rw [coeff_mul,coeff_mul]
    refine sum_congr rfl fun ij hij => ?_
    have he := mem_antidiagonal.mp hij
    rw [truncate hy (show ij.2 ≤ n by omega)]
  rw [map_add,hm,← map_add,truncate hy (Nat.le_succ n),sum_range_succ',
    zero_add,pow_one,add_comm Y,mul_sum]
  simp only [pow_succ']

theorem powers_eq (l : ℂ) (f H : Series) (hz : constantCoeff H = 0) :
    (1-C (C l)*argument f H) * powers l f H = C (C l)*argument f H := by
  apply geometric
  rw [map_mul,← coeff_zero_eq_constantCoeff_apply (argument _ _),coeff_argument,
    coeff_zero_eq_constantCoeff_apply,hz,map_zero,zero_mul,mul_zero]

/-- Coefficients of the u-derivative of the geometric sum. The factor
p times the central binomial coefficient is the normalization in (4). -/
theorem source_coefficient (l : ℂ) (f H : Series) (p : ℕ) :
    coeff p (outer (2 * powers l f H)) =
      C ((p:ℂ) * p.centralBinom * sourceCoeff l H p) * f^p := by
  have he : (p:ℂ) * p.centralBinom * sourceCoeff l H p =
      (p:ℂ) * (2 * ∑ k ∈ range p, l^(k+1) * coeff p (H^(k+1))) := by
    unfold sourceCoeff
    have hn : (p.centralBinom:ℂ) ≠ 0 := by
      exact_mod_cast (Nat.centralBinom_pos p).ne'
    field_simp
  rw [coeff_outer,two_mul,map_add,coeff_powers,he,map_mul,map_natCast,map_mul,map_ofNat]
  ring

end
end Grinshpan.Flow.Generating
