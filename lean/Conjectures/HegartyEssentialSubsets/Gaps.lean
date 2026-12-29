import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic steps of the gap theorem

`gaps.md`, sections "A necessary quadratic condition", "Attaining the minimum" and
"Testing a shift": the identity `n^2 - c n + c^2 - 3p = Q(l - 2y - c, h - 2y - c)` for the
parameters of an L-shaped diagram, its consequence `3p ≤ n^2`, the fact that a prime
`q ≡ 2 (mod 3)` divides a nonzero value of `Q(u, v) = u^2 - u v + v^2` to an even power,
the parameters of the minimal diagram for `p = 3a^2 - b^2` with `ceil(sqrt(3p)) = 3a`, and
the shift identities.  The diagram classification itself, the sieve and the prime sector
estimate are not formalized here.
-/

namespace HegartyEssentialSubsets

/-- The Löschian form `Q(u, v) = u^2 - u v + v^2`. -/
def loesch (u v : ℤ) : ℤ := u ^ 2 - u * v + v ^ 2

theorem loesch_nonneg (u v : ℤ) : 0 ≤ loesch u v := by
  unfold loesch; nlinarith [sq_nonneg (u - v), sq_nonneg u, sq_nonneg v]

/-- `gaps.md`: with `p = l h - w y`, `n = l + h - y`, `c = w - y`,
`n^2 - c n + c^2 - 3 p = Q(l - 2y - c, h - 2y - c)`. -/
theorem gap_quadratic_identity (l h w y : ℤ) :
    (l + h - y) ^ 2 - (w - y) * (l + h - y) + (w - y) ^ 2 - 3 * (l * h - w * y) =
      loesch (l - 2 * y - (w - y)) (h - 2 * y - (w - y)) := by
  unfold loesch; ring

/-- Consequence: if `0 ≤ c ≤ n` then `3 p ≤ n^2`. -/
theorem three_mul_le_sq (l h w y : ℤ) (hc0 : 0 ≤ w - y) (hcn : w - y ≤ l + h - y) :
    3 * (l * h - w * y) ≤ (l + h - y) ^ 2 := by
  have h1 := gap_quadratic_identity l h w y
  have h2 := loesch_nonneg (l - 2 * y - (w - y)) (h - 2 * y - (w - y))
  nlinarith

theorem loesch_zmod_two : ∀ U W : ZMod 2, U ^ 2 - U * W + W ^ 2 = 0 → U = 0 ∧ W = 0 := by
  decide

/-- `Q` has no nontrivial zero modulo a prime `q ≡ 2 (mod 3)`. -/
theorem dvd_of_dvd_loesch {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2) {u v : ℤ}
    (h : (q : ℤ) ∣ loesch u v) : (q : ℤ) ∣ u ∧ (q : ℤ) ∣ v := by
  have : Fact q.Prime := ⟨hq⟩
  have hz : ((u : ZMod q)) ^ 2 - (u : ZMod q) * v + (v : ZMod q) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 h
    simpa [loesch] using this
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_cases hq2 : q = 2
  · subst hq2
    exact loesch_zmod_two _ _ hz
  set U := (u : ZMod q)
  set W := (v : ZMod q)
  have hq3' : q ≠ 3 := by intro h; subst h; norm_num at hq3
  have hodd : q % 2 = 1 := Nat.odd_iff.1 (hq.odd_of_ne_two hq2)
  have h3 : (3 : ZMod q) ≠ 0 := by
    intro h3
    have := (ZMod.natCast_eq_zero_iff 3 q).1 (by exact_mod_cast h3)
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 this
    exact hq3' this
  by_cases hW : W = 0
  · rw [hW] at hz ⊢
    simp at hz
    exact ⟨hz, rfl⟩
  exfalso
  set x := U / W
  have hx : x ^ 2 - x + 1 = 0 := by
    have hxW : x * W = U := div_mul_cancel₀ U hW
    have h0 : (x ^ 2 - x + 1) * W ^ 2 = 0 := by
      rw [← hz, ← hxW]; ring
    exact (mul_eq_zero.1 h0).resolve_right (pow_ne_zero 2 hW)
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0] at hx; simp at hx
  have hx3 : x ^ 3 = -1 := by linear_combination (x + 1) * hx
  have hx6 : x ^ 6 = 1 := by
    have : x ^ 6 = (x ^ 3) ^ 2 := by ring
    rw [this, hx3]; ring
  have hferm : x ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hq6 : q - 1 = 6 * ((q - 1) / 6) + 4 := by omega
  have hx4 : x ^ 4 = 1 := by
    rw [hq6, pow_add, pow_mul, hx6, one_pow, one_mul] at hferm
    exact hferm
  have hx2 : x ^ 2 = 1 := by
    have : x ^ 6 = x ^ 4 * x ^ 2 := by ring
    rw [hx6, hx4, one_mul] at this
    exact this.symm
  have : (3 : ZMod q) = 0 := by
    have hx' : x = 2 := by linear_combination -hx + hx2
    rw [hx'] at hx2
    linear_combination hx2
  exact h3 this

/-- A prime `q ≡ 2 (mod 3)` dividing a value of `Q` divides it at least twice. -/
theorem sq_dvd_of_dvd_loesch {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2) {u v : ℤ}
    (h : (q : ℤ) ∣ loesch u v) : (q : ℤ) ^ 2 ∣ loesch u v := by
  obtain ⟨⟨u', rfl⟩, ⟨v', rfl⟩⟩ := dvd_of_dvd_loesch hq hq3 h
  exact ⟨loesch u' v', by unfold loesch; ring⟩

/-- A prime `q ≡ 2 (mod 3)` divides a positive value of `Q` to an even power. -/
theorem even_padicValNat_loesch {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2) :
    ∀ m : ℕ, ∀ u v : ℤ, loesch u v = m → 0 < m → Even (padicValNat q m) := by
  have : Fact q.Prime := ⟨hq⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro u v huv hm
    by_cases hdvd : q ∣ m
    · have hd : (q : ℤ) ∣ loesch u v := by rw [huv]; exact_mod_cast hdvd
      obtain ⟨⟨u', rfl⟩, ⟨v', rfl⟩⟩ := dvd_of_dvd_loesch hq hq3 hd
      have hval : loesch (q * u') (q * v') = q ^ 2 * loesch u' v' := by
        unfold loesch; ring
      have hnn := loesch_nonneg u' v'
      set m' := (loesch u' v').toNat
      have hm' : loesch u' v' = m' := (Int.toNat_of_nonneg hnn).symm
      have hmeq : m = q ^ 2 * m' := by
        have : (m : ℤ) = q ^ 2 * m' := by rw [← huv, hval, hm']
        exact_mod_cast this
      have hq1 : 1 < q := hq.one_lt
      have hm'pos : 0 < m' := by
        rcases Nat.eq_zero_or_pos m' with h0 | h0
        · rw [h0] at hmeq; omega
        · exact h0
      have hlt : m' < m := by
        rw [hmeq]
        have : 1 < q ^ 2 := Nat.one_lt_pow (by norm_num) hq1
        nlinarith
      have := ih m' hlt u' v' hm' hm'pos
      rw [hmeq, padicValNat.mul (by positivity) hm'pos.ne', padicValNat.prime_pow]
      exact Even.add (by decide) this
    · rw [padicValNat.eq_zero_of_not_dvd hdvd]
      exact ⟨0, rfl⟩

/-- `gaps.md`, testing a shift: with `n = 3a + s` and `p = 3a^2 - b^2`,
`n^2 - c n + c^2 - 3p = 3b^2 + 3(2s - c) a + s^2 - s c + c^2`. -/
theorem shift_identity (a b s c : ℤ) :
    (3 * a + s) ^ 2 - c * (3 * a + s) + c ^ 2 - 3 * (3 * a ^ 2 - b ^ 2) =
      3 * b ^ 2 + 3 * (2 * s - c) * a + s ^ 2 - s * c + c ^ 2 := by ring

/-- At `c = 2s + 1` the left side equals `3b^2 - 3a + 3s^2 + 3s + 1`. -/
theorem shift_identity_at (a b s : ℤ) :
    (3 * a + s) ^ 2 - (2 * s + 1) * (3 * a + s) + (2 * s + 1) ^ 2 - 3 * (3 * a ^ 2 - b ^ 2) =
      3 * b ^ 2 - 3 * a + 3 * s ^ 2 + 3 * s + 1 := by ring

/-- `gaps.md`, attaining the minimum: the diagram `l = 2a + b`, `h = 2a - b`, `w = y = a`
has `l h - w y = 3a^2 - b^2` cells and `l + h - y = 3a`. -/
theorem minimal_diagram (a b : ℤ) :
    (2 * a + b) * (2 * a - b) - a * a = 3 * a ^ 2 - b ^ 2 ∧
      (2 * a + b) + (2 * a - b) - a = 3 * a := by
  constructor <;> ring

/-- For `p = 3a^2 - b^2` with `4 b^2 ≤ a`, `a ≥ 1`: `(3a - 1)^2 < 3p ≤ (3a)^2`, hence
`ceil(sqrt(3p)) = 3a`. -/
theorem ceil_sqrt_three_p {a b : ℕ} (ha : 1 ≤ a) (hb : 4 * b ^ 2 ≤ a) :
    (3 * a - 1) ^ 2 < 3 * (3 * a ^ 2 - b ^ 2) ∧ 3 * (3 * a ^ 2 - b ^ 2) ≤ (3 * a) ^ 2 ∧
      ⌈Real.sqrt (3 * ((3 * a ^ 2 - b ^ 2 : ℕ) : ℝ))⌉₊ = 3 * a := by
  have hba : b ^ 2 ≤ 3 * a ^ 2 := by nlinarith
  have h1 : (3 * a - 1) ^ 2 < 3 * (3 * a ^ 2 - b ^ 2) := by
    zify [hba, (by omega : 1 ≤ 3 * a)]
    nlinarith
  have h2 : 3 * (3 * a ^ 2 - b ^ 2) ≤ (3 * a) ^ 2 := by
    zify [hba]
    nlinarith
  refine ⟨h1, h2, ?_⟩
  rw [Nat.ceil_eq_iff (by omega)]
  set P : ℝ := 3 * ((3 * a ^ 2 - b ^ 2 : ℕ) : ℝ)
  have hP : P = ((3 * (3 * a ^ 2 - b ^ 2) : ℕ) : ℝ) := by simp [P]
  have hP0 : 0 ≤ P := by positivity
  constructor
  · rw [Real.lt_sqrt (by positivity), hP]
    have : ((3 * a - 1 : ℕ) : ℝ) ^ 2 < ((3 * (3 * a ^ 2 - b ^ 2) : ℕ) : ℝ) := by
      exact_mod_cast h1
    simpa [Nat.cast_sub (by omega : 1 ≤ 3 * a)] using this
  · rw [Real.sqrt_le_left (by positivity), hP]
    have : ((3 * (3 * a ^ 2 - b ^ 2) : ℕ) : ℝ) ≤ ((3 * a : ℕ) : ℝ) ^ 2 := by exact_mod_cast h2
    simpa using this

end HegartyEssentialSubsets
