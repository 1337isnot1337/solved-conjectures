import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Label positions, lines and progression families (positions.md)

The lower positions of positions.md decode a sum of two digits by elementary algebra.

* `label_pair_decode`: over a field with `2 ≠ 0`, the sum of two points `(x, x²)` and `(y, y²)`
  determines the unordered pair `{x, y}` (the sum and product identity).
* `line_label_decode`: the sum of a point `(u, m u)` of a line and a label point `(x, x²)`
  determines both points once the slope `m` is known, provided no two distinct abscissae of the
  label range sum to `m`.
* `label_range_sum_ne`: abscissae in `[p/4, p/3]` and slopes below `p/10` satisfy this.
* `two_lines_decode`: the sum of points of two lines with different slopes determines both.
* `progression_decode`: in a family of options `{λ a x mod q : x < R}` with steps `a > R`, the
  sum of a digit from the option with step `a` and a digit from the option with a different
  coprime step `a'` determines both digits, when `a R + a' R ≤ q`.
-/

namespace CillerueloQuasiSidon

section Field

variable {F : Type*} [Field F]

/-- The sum of two label points determines the unordered pair of labels. -/
theorem label_pair_decode (h2 : (2 : F) ≠ 0) {x y x' y' : F} (h1 : x + y = x' + y')
    (hsq : x ^ 2 + y ^ 2 = x' ^ 2 + y' ^ 2) :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  have hprod : x * y = x' * y' := by
    have : 2 * (x * y) = 2 * (x' * y') := by linear_combination (x + y + x' + y') * h1 - hsq
    exact mul_left_cancel₀ h2 this
  have key : (x - x') * (x - y') = 0 := by linear_combination x * h1 - hprod
  rcases mul_eq_zero.1 key with h | h
  · left; constructor
    · exact sub_eq_zero.1 h
    · linear_combination h1 - h
  · right; constructor
    · exact sub_eq_zero.1 h
    · linear_combination h1 - h

/-- A point of the line of slope `m` plus a label point: both are determined by the sum. -/
theorem line_label_decode {m u u' x x' : F} (h1 : u + x = u' + x')
    (h2 : m * u + x ^ 2 = m * u' + x' ^ 2) (hm : x ≠ x' → x + x' ≠ m) :
    x = x' ∧ u = u' := by
  have key : (x - x') * (x + x' - m) = 0 := by linear_combination h2 - m * h1
  have hx : x = x' := by
    by_contra hne
    rcases mul_eq_zero.1 key with h | h
    · exact hne (sub_eq_zero.1 h)
    · exact hm hne (sub_eq_zero.1 h)
  subst hx
  exact ⟨rfl, by linear_combination h1⟩

/-- Points of two lines with different slopes: both are determined by the sum. -/
theorem two_lines_decode {m m' u v u' v' : F} (hm : m ≠ m') (h1 : u + v = u' + v')
    (h2 : m * u + m' * v = m * u' + m' * v') : u = u' ∧ v = v' := by
  have key : (m - m') * (u - u') = 0 := by linear_combination h2 - m' * h1
  have hu : u = u' := sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left (sub_ne_zero.2 hm))
  subst hu
  exact ⟨rfl, by linear_combination h1⟩

end Field

/-- Abscissae between `p/4` and `p/3` never sum to a slope below `p/10` modulo `p`. -/
theorem label_range_sum_ne {p x x' m : ℕ} (hx : p ≤ 4 * x) (hx' : p ≤ 4 * x') (hx3 : 3 * x ≤ p)
    (hx3' : 3 * x' ≤ p) (hm : 10 * m < p) :
    ((x + x' : ℕ) : ZMod p) ≠ (m : ZMod p) := by
  intro h
  rw [ZMod.natCast_eq_natCast_iff'] at h
  have h1 : x + x' < p := by omega
  have h2 : m < p := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
  omega

/-- **Progression families.** Digits `λ a x mod q` and `λ a' y mod q` with coprime steps
`a, a' > R`, parameters `x, y < R` and `a R + a' R ≤ q`: the integer sum of the two digits
determines `x` and `y`. -/
theorem progression_decode {q : ℕ} [Fact q.Prime] {lam : ZMod q} (hlam : lam ≠ 0) {a a' R : ℕ}
    (hcop : Nat.Coprime a a') (ha : R < a) (ha' : R < a') (hq : a * R + a' * R ≤ q)
    {x y x' y' : ℕ} (hx : x < R) (hy : y < R) (hx' : x' < R) (hy' : y' < R)
    (h : (lam * (a * x : ℕ)).val + (lam * (a' * y : ℕ)).val =
      (lam * (a * x' : ℕ)).val + (lam * (a' * y' : ℕ)).val) :
    x = x' ∧ y = y' := by
  -- reduce modulo `q` and cancel the multiplier
  have hz : ((((lam * (a * x : ℕ)).val + (lam * (a' * y : ℕ)).val : ℕ)) : ZMod q) =
      (((lam * (a * x' : ℕ)).val + (lam * (a' * y' : ℕ)).val : ℕ) : ZMod q) := by rw [h]
  push_cast at hz
  simp only [ZMod.natCast_val, ZMod.cast_id', id] at hz
  have hz' : (((a * x + a' * y : ℕ)) : ZMod q) = ((a * x' + a' * y' : ℕ) : ZMod q) := by
    have : lam * (((a * x + a' * y : ℕ)) : ZMod q) = lam * ((a * x' + a' * y' : ℕ) : ZMod q) := by
      push_cast; linear_combination hz
    exact mul_left_cancel₀ hlam this
  rw [ZMod.natCast_eq_natCast_iff'] at hz'
  have b1 : a * x + a' * y < q := by nlinarith
  have b2 : a * x' + a' * y' < q := by nlinarith
  rw [Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2] at hz'
  -- `a (x - x') = a' (y' - y)` in the integers
  have hint : (a : ℤ) * ((x : ℤ) - x') = (a' : ℤ) * ((y' : ℤ) - y) := by
    have : ((a * x + a' * y : ℕ) : ℤ) = ((a * x' + a' * y' : ℕ) : ℤ) := by rw [hz']
    push_cast at this; linarith
  have hdvd : (a' : ℤ) ∣ (x : ℤ) - x' := by
    have h1 : (a' : ℤ) ∣ (a : ℤ) * ((x : ℤ) - x') := ⟨_, hint⟩
    exact (Int.isCoprime_iff_gcd_eq_one.2 (by simpa [Int.gcd_natCast_natCast] using
      hcop.symm)).dvd_of_dvd_mul_left h1
  have hxx : x = x' := by
    obtain ⟨c, hc⟩ := hdvd
    have : c = 0 := by
      by_contra hc0
      have h1 : (a' : ℤ) ≤ |(a' : ℤ) * c| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hc0)
      rw [← hc] at h1
      have : |(x : ℤ) - x'| < R := by rw [abs_lt]; constructor <;> omega
      omega
    rw [this, mul_zero] at hc; omega
  subst hxx
  refine ⟨rfl, ?_⟩
  have : (a' : ℤ) * ((y' : ℤ) - y) = 0 := by rw [← hint]; ring
  have ha0 : (a' : ℤ) ≠ 0 := by have : 0 < a' := by omega
                                exact_mod_cast this.ne'
  have := (mul_eq_zero.1 this).resolve_left ha0
  omega

end CillerueloQuasiSidon
