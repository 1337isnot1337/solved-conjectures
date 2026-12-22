import Conjectures.Erdos1194PerfectDifferences.CloseLevels
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Erdős #1194: balanced digits in the label base `q`

Labels are written in balanced base `q` (an odd prime): `x = Σ t_j q^j` with
`|t_j| ≤ (q-1)/2` (codes.md §1).  We construct the digits (`tdig`), prove the value formula,
the vanishing beyond the length, antisymmetry, and introduce the digit polynomial
`poly x = Σ (t_j mod q) X^j` over `ZMod q`.  The projections of the construction,
`P ↦ P mod (X - c_i)^{r_i}` with `c_i = 0, 1, -1`, are defined in `Endpoints` (`Gp`, `proj`).
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Erdos1194PerfectDifferences

section Balanced

variable (q : ℕ)

/-- Half of `q - 1`. -/
def hq : ℤ := ((q : ℤ) - 1) / 2

/-- The balanced digit of `x`: the residue of `x` modulo `q` in `[-(q-1)/2, (q-1)/2]`. -/
def bdig (x : ℤ) : ℤ := (x + hq q) % q - hq q

/-- `(x - bdig x)/q`. -/
def bnext (x : ℤ) : ℤ := (x - bdig q x) / q

/-- The `j`-th balanced digit of `x`. -/
def tdig (x : ℤ) (j : ℕ) : ℤ := bdig q ((bnext q)^[j] x)

variable {q} (hq3 : 3 ≤ q) (hodd : q % 2 = 1)
include hq3 hodd

theorem two_hq : 2 * hq q = (q : ℤ) - 1 := by
  unfold hq; have : (q : ℤ) % 2 = 1 := by exact_mod_cast hodd
  omega

theorem bdig_bound (x : ℤ) : 2 * |bdig q x| ≤ (q : ℤ) - 1 := by
  have h2 := two_hq hq3 hodd
  have hq0 : (0 : ℤ) < q := by omega
  have a := Int.emod_nonneg (x + hq q) hq0.ne'
  have b := Int.emod_lt_of_pos (x + hq q) hq0
  have : |bdig q x| ≤ hq q := by unfold bdig; rw [abs_le]; constructor <;> omega
  linarith

theorem dvd_sub_bdig (x : ℤ) : (q : ℤ) ∣ x - bdig q x := by
  unfold bdig
  have h := Int.mul_ediv_add_emod (x + hq q) q
  exact ⟨(x + hq q) / q, by linarith⟩

theorem bdig_add (x : ℤ) : x = bdig q x + q * bnext q x := by
  unfold bnext
  rw [Int.mul_ediv_cancel' (dvd_sub_bdig hq3 hodd x)]; ring

theorem bdig_zero : bdig q 0 = 0 := by
  have h2 := two_hq hq3 hodd
  unfold bdig
  rw [zero_add, Int.emod_eq_of_lt (by omega) (by omega)]; ring

theorem bnext_zero : bnext q 0 = 0 := by
  unfold bnext; rw [bdig_zero hq3 hodd]; simp

theorem bdig_neg (x : ℤ) : bdig q (-x) = - bdig q x := by
  have h2 := two_hq hq3 hodd
  have hq0 : (0 : ℤ) < q := by omega
  unfold bdig
  have e : -x + hq q = (q - 1 - (x + hq q) % q) + q * (-((x + hq q) / q)) := by
    have := Int.mul_ediv_add_emod (x + hq q) q
    linarith
  have a := Int.emod_nonneg (x + hq q) hq0.ne'
  have b := Int.emod_lt_of_pos (x + hq q) hq0
  rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  linarith

theorem bnext_neg (x : ℤ) : bnext q (-x) = - bnext q x := by
  unfold bnext
  rw [bdig_neg hq3 hodd, show -x - -bdig q x = -(x - bdig q x) by ring, Int.neg_ediv_of_dvd
    (dvd_sub_bdig hq3 hodd x)]

theorem iterate_bnext_zero (j : ℕ) : (bnext q)^[j] 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, bnext_zero hq3 hodd]

theorem iterate_bnext_neg (j : ℕ) (x : ℤ) : (bnext q)^[j] (-x) = - (bnext q)^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      bnext_neg hq3 hodd]

theorem tdig_neg (x : ℤ) (j : ℕ) : tdig q (-x) j = - tdig q x j := by
  unfold tdig; rw [iterate_bnext_neg hq3 hodd, bdig_neg hq3 hodd]

theorem tdig_bound (x : ℤ) (j : ℕ) : 2 * |tdig q x j| ≤ (q : ℤ) - 1 := bdig_bound hq3 hodd _

/-- One step lowers the bound `2|x| ≤ q^{J+1} - 1` to `2|x'| ≤ q^J - 1`. -/
theorem bnext_small {x : ℤ} {J : ℕ} (hx : 2 * |x| ≤ (q : ℤ) ^ (J + 1) - 1) :
    2 * |bnext q x| ≤ (q : ℤ) ^ J - 1 := by
  have hb := bdig_bound hq3 hodd x
  have he := bdig_add hq3 hodd x
  set m := bnext q x
  set Y : ℤ := (q : ℤ) ^ J
  have hY : (q : ℤ) ^ (J + 1) = q * Y := by rw [pow_succ]; ring
  rw [hY] at hx
  have hYodd : Y % 2 = 1 := by
    have : Odd ((q : ℤ) ^ J) := Odd.pow (by rw [Int.odd_iff]; exact_mod_cast hodd)
    exact Int.odd_iff.mp this
  have hY0 : 0 < Y := by positivity
  have hqm : (q : ℤ) * |m| ≤ |x| + |bdig q x| := by
    rw [← abs_of_pos (show (0 : ℤ) < q by omega), ← abs_mul,
      show (q : ℤ) * m = x - bdig q x by linarith]
    exact abs_sub _ _
  have hq0 : (3 : ℤ) ≤ q := by exact_mod_cast hq3
  have h1 : 2 * ((q : ℤ) * |m|) < (q : ℤ) * (Y + 1) := by nlinarith
  have h2 : 2 * |m| < Y + 1 := by
    by_contra hc; push Not at hc; nlinarith
  omega

theorem iterate_bnext_eq_zero {x : ℤ} {J : ℕ} (hx : 2 * |x| ≤ (q : ℤ) ^ J - 1) :
    (bnext q)^[J] x = 0 := by
  induction J generalizing x with
  | zero =>
    simp at hx
    have : |x| = 0 := by have := abs_nonneg x; omega
    simpa using this
  | succ J ih =>
    rw [Function.iterate_succ_apply]
    exact ih (bnext_small hq3 hodd hx)

theorem tdig_eq_zero {x : ℤ} {J : ℕ} (hx : 2 * |x| ≤ (q : ℤ) ^ J - 1) {j : ℕ} (hj : J ≤ j) :
    tdig q x j = 0 := by
  unfold tdig
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm, Function.iterate_add_apply, iterate_bnext_eq_zero hq3 hodd hx,
    iterate_bnext_zero hq3 hodd, bdig_zero hq3 hodd]

theorem value_eq (x : ℤ) (J : ℕ) :
    x = ∑ j ∈ range J, tdig q x j * (q : ℤ) ^ j + (q : ℤ) ^ J * (bnext q)^[J] x := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, Function.iterate_succ_apply']
    have := bdig_add hq3 hodd ((bnext q)^[J] x)
    rw [show tdig q x J = bdig q ((bnext q)^[J] x) from rfl]
    rw [pow_succ]
    nth_rewrite 1 [ih]
    nth_rewrite 1 [this]
    ring

theorem digitValue_tdig {x : ℤ} {J : ℕ} (hx : 2 * |x| ≤ (q : ℤ) ^ J - 1) :
    digitValue q J (tdig q x) = x := by
  have := value_eq hq3 hodd x J
  rw [iterate_bnext_eq_zero hq3 hodd hx, mul_zero, add_zero] at this
  unfold digitValue; exact this.symm

theorem two_abs_le_pow_natAbs (x : ℤ) : 2 * |x| ≤ (q : ℤ) ^ (x.natAbs + 1) - 1 := by
  have h1 : (x.natAbs : ℤ) + 1 < (2 : ℤ) ^ (x.natAbs + 1) := by
    have := Nat.lt_two_pow_self (n := x.natAbs + 1)
    exact_mod_cast (show x.natAbs + 1 < 2 ^ (x.natAbs + 1) by omega)
  have h2 : (2 : ℤ) ^ (x.natAbs + 1) ≤ (q : ℤ) ^ (x.natAbs + 1) :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (show 2 ≤ q by omega)) _
  have h3 : |x| = (x.natAbs : ℤ) := Int.abs_eq_natAbs x
  have h4 : (2 : ℤ) * (x.natAbs + 1) ≤ 3 ^ (x.natAbs + 1) := by
    have : 2 * (x.natAbs + 1) ≤ 3 ^ (x.natAbs + 1) := by
      induction x.natAbs with
      | zero => norm_num
      | succ m ih => rw [pow_succ]; omega
    exact_mod_cast this
  have h5 : (3 : ℤ) ^ (x.natAbs + 1) ≤ (q : ℤ) ^ (x.natAbs + 1) :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq3) _
  rw [h3]; linarith

/-- Two numbers with the same balanced digits are equal. -/
theorem eq_of_tdig_eq {x y : ℤ} (h : ∀ j, tdig q x j = tdig q y j) : x = y := by
  set J := max x.natAbs y.natAbs + 1
  have hx : 2 * |x| ≤ (q : ℤ) ^ J - 1 := (two_abs_le_pow_natAbs hq3 hodd x).trans
    (by gcongr; · exact_mod_cast (show 1 ≤ q by omega)
        · omega)
  have hy : 2 * |y| ≤ (q : ℤ) ^ J - 1 := (two_abs_le_pow_natAbs hq3 hodd y).trans
    (by gcongr; · exact_mod_cast (show 1 ≤ q by omega)
        · omega)
  rw [← digitValue_tdig hq3 hodd hx, ← digitValue_tdig hq3 hodd hy]
  unfold digitValue; simp only [h]

/-- A balanced digit is determined by its residue modulo `q`. -/
theorem eq_of_cast_eq {a b : ℤ} (ha : 2 * |a| ≤ (q : ℤ) - 1) (hb : 2 * |b| ≤ (q : ℤ) - 1)
    (h : (a : ZMod q) = b) : a = b := by
  have h' := (ZMod.intCast_eq_intCast_iff_dvd_sub b a q).mp h.symm
  obtain ⟨c, hc⟩ := h'
  have : |(q : ℤ) * c| ≤ (q : ℤ) - 1 := by
    rw [← hc]; have := abs_sub a b
    linarith
  rw [abs_mul, abs_of_pos (show (0 : ℤ) < q by omega)] at this
  have hc0 : c = 0 := by
    by_contra hne
    have := Int.one_le_abs hne
    nlinarith
  rw [hc0] at hc; linarith

end Balanced

/-! ## The digit polynomial -/

section Poly

variable (q : ℕ)

/-- The digit polynomial `Σ_j (t_j mod q) X^j` of `x`. -/
noncomputable def poly (x : ℤ) : (ZMod q)[X] :=
  ∑ j ∈ range (x.natAbs + 1), C ((tdig q x j : ℤ) : ZMod q) * X ^ j

variable {q} (hq3 : 3 ≤ q) (hodd : q % 2 = 1)
include hq3 hodd

theorem poly_eq_sum {x : ℤ} {J : ℕ} (hx : 2 * |x| ≤ (q : ℤ) ^ J - 1) :
    poly q x = ∑ j ∈ range J, C ((tdig q x j : ℤ) : ZMod q) * X ^ j := by
  unfold poly
  have hz : ∀ (K : ℕ), 2 * |x| ≤ (q : ℤ) ^ K - 1 → ∀ j, K ≤ j →
      C ((tdig q x j : ℤ) : ZMod q) * X ^ j = 0 := by
    intro K hK j hj; rw [tdig_eq_zero hq3 hodd hK hj]; simp
  rcases le_total J (x.natAbs + 1) with h | h
  · refine (sum_subset (range_subset_range.mpr h) fun j _ hj => ?_).symm
    exact hz J hx j (by simp at hj; omega)
  · refine (sum_subset (range_subset_range.mpr h) fun j _ hj => ?_)
    exact hz _ (two_abs_le_pow_natAbs hq3 hodd x) j (by simp at hj; omega)

theorem coeff_poly (x : ℤ) (j : ℕ) : (poly q x).coeff j = ((tdig q x j : ℤ) : ZMod q) := by
  rw [poly_eq_sum hq3 hodd (J := max (x.natAbs + 1) (j + 1))
    ((two_abs_le_pow_natAbs hq3 hodd x).trans (by
      gcongr
      · exact_mod_cast (show 1 ≤ q by omega)
      · omega))]
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [sum_eq_single j]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (mem_range.mpr (by omega)) h

theorem poly_neg (x : ℤ) : poly q (-x) = - poly q x := by
  ext j; rw [coeff_neg, coeff_poly hq3 hodd, coeff_poly hq3 hodd, tdig_neg hq3 hodd]; simp

theorem poly_injective {x y : ℤ} (h : poly q x = poly q y) : x = y := by
  refine eq_of_tdig_eq hq3 hodd fun j => ?_
  have := congrArg (fun P => P.coeff j) h
  simp only [coeff_poly hq3 hodd] at this
  exact eq_of_cast_eq hq3 hodd (tdig_bound hq3 hodd _ _) (tdig_bound hq3 hodd _ _) this

theorem degree_poly_lt {x : ℤ} {J : ℕ} (hx : 2 * |x| ≤ (q : ℤ) ^ J - 1) :
    (poly q x).degree < J := by
  rw [poly_eq_sum hq3 hodd hx]
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro j hj
  refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
  exact_mod_cast mem_range.mp hj

end Poly

end Erdos1194PerfectDifferences
