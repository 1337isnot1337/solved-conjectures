import Conjectures.CentralSetsHierarchy.Tree
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The choice of input blocks

The lemma of Section 2 of `PROOF.md`. The main theorems do not use it, since in our version of the
construction all rows are divisible by a large number. The proof here uses the same idea: for a
polynomial with integer coefficients, a nonzero value at zero persists at all points divisible by
a sufficiently large number.
-/

open MvPolynomial

namespace CentralSetsHierarchy

/-- Some positive integer multiple of a rational polynomial has integer coefficients. -/
theorem exists_int_multiple {k : ℕ} (R : MvPolynomial (Fin k) ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ R' : MvPolynomial (Fin k) ℤ, map (Int.castRingHom ℚ) R' = C (N : ℚ) * R := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, a.den_pos, C a.num, ?_⟩
    rw [map_C, ← C_mul, mul_comm, Rat.mul_den_eq_num]
    rfl
  | add p q hp hq =>
    obtain ⟨N, hN, P, hP⟩ := hp
    obtain ⟨N', hN', Q, hQ⟩ := hq
    refine ⟨N * N', Nat.mul_pos hN hN', C (N' : ℤ) * P + C (N : ℤ) * Q, ?_⟩
    simp only [_root_.map_add, _root_.map_mul, map_C, hP, hQ, Nat.cast_mul]
    simp only [eq_intCast, Int.cast_natCast]
    ring
  | mul_X p i hp =>
    obtain ⟨N, hN, P, hP⟩ := hp
    exact ⟨N, hN, P * X i, by rw [_root_.map_mul, hP, map_X, mul_assoc]⟩

/-- If `R(0) ≠ 0`, then every tail of a sequence of integer vectors contains a finite nonempty
block whose sum `y` is divisible by `q` and satisfies `R(y) ≠ 0`. -/
theorem exists_block_eval_ne_zero {k : ℕ} (R : MvPolynomial (Fin k) ℚ) (hR : eval 0 R ≠ 0)
    (f : ℕ → Fin k → ℤ) (s q : ℕ) (hq : 0 < q) :
    ∃ H : Finset ℕ, H.Nonempty ∧ (∀ t ∈ H, s ≤ t) ∧ (∀ j, (q : ℤ) ∣ ∑ t ∈ H, f t j) ∧
      eval (fun j => ((∑ t ∈ H, f t j : ℤ) : ℚ)) R ≠ 0 := by
  obtain ⟨N, hN, R', hR'⟩ := exists_int_multiple R
  have hev : ∀ y : Fin k → ℤ, ((eval y R' : ℤ) : ℚ) = N * eval (fun j => (y j : ℚ)) R := by
    intro y
    have := congrArg (eval fun j => (y j : ℚ)) hR'
    rw [_root_.map_mul, eval_C] at this
    rw [← this, eval_map]
    exact eval₂_comp_left (Int.castRingHom ℚ) (RingHom.id ℤ) y R'
  have h0 : eval 0 R' ≠ 0 := by
    intro h
    have := hev 0
    rw [h, Int.cast_zero] at this
    have h1 : (fun j => (((0 : Fin k → ℤ) j : ℤ) : ℚ)) = 0 := by ext; simp
    rw [h1] at this
    exact mul_ne_zero (by exact_mod_cast hN.ne') hR this.symm
  let m : ℕ := (eval 0 R').natAbs + 1
  obtain ⟨H, h1, h2, h3⟩ := exists_block (q * m) (Nat.mul_pos hq (Nat.succ_pos _)) k s
    fun j t => if hj : j < k then f t ⟨j, hj⟩ else 0
  have h4 : ∀ j : Fin k, ((q * m : ℕ) : ℤ) ∣ ∑ t ∈ H, f t j := fun j => by
    simpa using h3 j j.2
  refine ⟨H, h1, h2, fun j => (Int.natCast_dvd_natCast.2 ⟨m, rfl⟩).trans (h4 j), fun h => ?_⟩
  have h5 : eval (fun j => ∑ t ∈ H, f t j) R' = 0 := by
    have := hev fun j => ∑ t ∈ H, f t j
    rw [h, mul_zero] at this
    exact_mod_cast this
  have h6 : ∀ y : Fin k → ℤ, (Int.castRingHom (ZMod m)) (eval y R') =
      eval₂ (Int.castRingHom (ZMod m)) (fun j => ((y j : ℤ) : ZMod m)) R' := fun y =>
    eval₂_comp_left (Int.castRingHom (ZMod m)) (RingHom.id ℤ) y R'
  have h7 : (fun j => ((∑ t ∈ H, f t j : ℤ) : ZMod m)) =
      fun j => (((0 : Fin k → ℤ) j : ℤ) : ZMod m) := by
    ext j
    rw [Pi.zero_apply, Int.cast_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (Int.natCast_dvd_natCast.2 ⟨q, mul_comm _ _⟩).trans (h4 j)
  have h8 := h6 fun j => ∑ t ∈ H, f t j
  rw [h7, ← h6, h5, map_zero, eq_comm, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h8
  exact h0 (Int.eq_zero_of_abs_lt_dvd h8 (by simp only [m]; push_cast; exact lt_add_one _))

end CentralSetsHierarchy
