import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Tactic

/-!
# Erdős #404, fixed start: rising-factorial moments

The functional `ℓ_y` on `ℚ[X]` with `ℓ_y(R_j) = y_j`, where `R_j = X(X+1)⋯(X+j-1)` is the
rising factorial, its integer moments `ℓ_y(X^k)`, and the exact shift identity
`ℓ_{y(·+1)}(P) = ℓ_y(X P(X+1))`.
-/

namespace Erdos404FactorialSums

open Polynomial Finset

/-- Coefficients of `X^k` in the rising-factorial basis:
`X^k = ∑_j σ k j • R_j` (signed Stirling numbers of the second kind). -/
def sig : ℕ → ℕ → ℤ
  | 0, j => if j = 0 then 1 else 0
  | k + 1, j => (if j = 0 then 0 else sig k (j - 1)) - (j : ℤ) * sig k j

theorem sig_eq_zero_of_lt : ∀ {k j : ℕ}, k < j → sig k j = 0
  | 0, j, h => by simp [sig, Nat.pos_iff_ne_zero.mp h]
  | k + 1, j, h => by
    have h1 : sig k (j - 1) = 0 := sig_eq_zero_of_lt (by omega)
    have h2 : sig k j = 0 := sig_eq_zero_of_lt (by omega)
    simp [sig, h1, h2]

theorem X_mul_asc (j : ℕ) :
    (X : ℤ[X]) * ascPochhammer ℤ j = ascPochhammer ℤ (j + 1) - (j : ℤ[X]) * ascPochhammer ℤ j := by
  rw [ascPochhammer_succ_right]; ring

theorem X_pow_eq_sum (k : ℕ) :
    (X : ℤ[X]) ^ k = ∑ j ∈ range (k + 1), C (sig k j) * ascPochhammer ℤ j := by
  induction k with
  | zero => simp [sig]
  | succ k ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    have : ∀ j ∈ range (k + 1), C (sig k j) * ascPochhammer ℤ j * X =
        C (sig k j) * ascPochhammer ℤ (j + 1) - C (sig k j * j) * ascPochhammer ℤ j := by
      intro j _
      have := X_mul_asc j
      rw [C_mul, mul_assoc, mul_comm _ X, this]
      simp only [map_natCast]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib]
    rw [Finset.sum_range_succ (fun j => C (sig (k + 1) j) * ascPochhammer ℤ j)]
    rw [Finset.sum_range_succ' (fun j => C (sig (k + 1) j) * ascPochhammer ℤ j)]
    rw [Finset.sum_range_succ (fun j => C (sig k j * j) * ascPochhammer ℤ j)]
    have hk : sig k (k + 1) = 0 := sig_eq_zero_of_lt (by omega)
    simp only [sig, ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero _)), Nat.add_sub_cancel, hk, mul_zero, sub_zero,
      zero_mul, add_zero, Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, ite_true, C_0]
    rw [Finset.sum_range_succ (fun j => C (sig k j) * ascPochhammer ℤ (j + 1))]
    have e2 : ∑ x ∈ range k, C (sig k x * (x : ℤ)) * ascPochhammer ℤ x +
        C (sig k k * (k : ℤ)) * ascPochhammer ℤ k =
        ∑ x ∈ range k, C (sig k (x + 1) * ((x : ℤ) + 1)) * ascPochhammer ℤ (x + 1) := by
      rw [← Finset.sum_range_succ (fun x => C (sig k x * (x : ℤ)) * ascPochhammer ℤ x),
        Finset.sum_range_succ']
      simp
    rw [e2]
    simp only [C_sub, C_mul, sub_mul, Finset.sum_sub_distrib]
    ring_nf
    congr 1
    refine Finset.sum_congr rfl fun x _ => by ring

theorem sig_abs_sum_le (k : ℕ) : ∑ j ∈ range (k + 1), |sig k j| ≤ (k.factorial : ℤ) := by
  induction k with
  | zero => simp [sig]
  | succ k ih =>
    have hb : ∀ j ∈ range (k + 2), |sig (k + 1) j| ≤
        |if j = 0 then 0 else sig k (j - 1)| + (k : ℤ) * |sig k j| := by
      intro j hj
      simp only [sig]
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]
      rcases lt_or_ge k j with h | h
      · rw [sig_eq_zero_of_lt h]; simp
      · gcongr; simp; exact_mod_cast h
    refine (Finset.sum_le_sum hb).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_range_succ' (fun j => |if j = 0 then 0 else sig k (j - 1)|)]
    rw [Finset.sum_range_succ (fun j => |sig k j|)]
    have hk : sig k (k + 1) = 0 := sig_eq_zero_of_lt (by omega)
    simp only [ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero _)), Nat.add_sub_cancel, ite_true, abs_zero, add_zero, hk]
    rw [Nat.factorial_succ]; push_cast
    nlinarith [ih]

/-! ### The rising-factorial basis of `ℚ[X]` -/

/-- The sequence `R_j = ascPochhammer ℚ j`. -/
noncomputable def riseSeq : Polynomial.Sequence ℚ where
  elems' j := ascPochhammer ℚ j
  degree_eq' j := by
    rw [degree_eq_natDegree (monic_ascPochhammer ℚ j).ne_zero, ascPochhammer_natDegree]

theorem riseSeq_lc (j : ℕ) : IsUnit (riseSeq j).leadingCoeff := by
  change IsUnit (ascPochhammer ℚ j).leadingCoeff
  rw [(monic_ascPochhammer ℚ j).leadingCoeff]; exact isUnit_one

noncomputable def riseBasis : Module.Basis ℕ ℚ ℚ[X] := riseSeq.basis riseSeq_lc

theorem riseBasis_apply (j : ℕ) : riseBasis j = ascPochhammer ℚ j :=
  Polynomial.Sequence.basis_eq_self _ _ _

/-- The functional with `ℓ_y(R_j) = y_j`. -/
noncomputable def ell (y : ℕ → ℚ) : ℚ[X] →ₗ[ℚ] ℚ := riseBasis.constr ℚ y

theorem ell_asc (y : ℕ → ℚ) (j : ℕ) : ell y (ascPochhammer ℚ j) = y j := by
  rw [← riseBasis_apply, ell, Module.Basis.constr_basis]

theorem X_pow_eq_sum_rat (k : ℕ) :
    (X : ℚ[X]) ^ k = ∑ j ∈ range (k + 1), C ((sig k j : ℚ)) * ascPochhammer ℚ j := by
  have := congrArg (Polynomial.map (Int.castRingHom ℚ)) (X_pow_eq_sum k)
  simpa [Polynomial.map_sum, ascPochhammer_map] using this

theorem ell_X_pow (y : ℕ → ℚ) (k : ℕ) :
    ell y (X ^ k) = ∑ j ∈ range (k + 1), (sig k j : ℚ) * y j := by
  rw [X_pow_eq_sum_rat, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_C_mul, map_smul, ell_asc, smul_eq_mul]

/-- The shift map `P ↦ X P(X+1)` as a linear map. -/
noncomputable def shiftMap : ℚ[X] →ₗ[ℚ] ℚ[X] :=
  (LinearMap.mulLeft ℚ (X : ℚ[X])) ∘ₗ (Polynomial.aeval (X + 1 : ℚ[X])).toLinearMap

theorem shiftMap_apply (P : ℚ[X]) : shiftMap P = X * P.comp (X + 1) := by
  simp [shiftMap, comp_eq_aeval]

theorem ell_shift (y : ℕ → ℚ) (P : ℚ[X]) :
    ell (fun j => y (j + 1)) P = ell y (X * P.comp (X + 1)) := by
  rw [← shiftMap_apply, ← LinearMap.comp_apply]
  congr 1
  refine riseBasis.ext fun j => ?_
  rw [LinearMap.comp_apply, riseBasis_apply, shiftMap_apply, ell_asc,
    ← ascPochhammer_succ_left, ell_asc]

end Erdos404FactorialSums
