import Conjectures.UnitriangularCliques.OddBound
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Pairwise noncommuting elements of upper unitriangular groups

Fix `n ≥ 5` and write `ω_n(q)` (`omega n F` for the field `F` of order `q`) for the largest number
of pairwise noncommuting elements of the group `U_n(q)` of upper unitriangular matrices. Put
`M = C(n-1, 2)` (`expo n`) and let `μ(q)` (`ovoidNumber F`) be the largest size of a partial ovoid
of the symplectic quadrangle `W(3,q)`, with deficiency `δ(q) = q² + 1 - μ(q)`.

This file collects the main statements. The submodules prove:

* `ncMax_topSet_eq`: the exact maximum `A + B + D (μ(q) - 1)` on the elements `g` for which
  `g - 1` has nilpotency index `n` or `n - 1`;
* `omega_bounds`: `0 ≤ ω_n(q) - (A + B + D (μ(q) - 1)) ≤ C q^(M-2)` for every finite field;
* `omega_expansion`: `ω_n(q) = q^M + q^(M-1) - (n-3) q^(M-3) δ(q) + O_n(q^(M-2))`;
* `omega_leading`: `ω_n(q) / q^M → 1` through all prime powers;
* `chartNumber_le`, `chartNumber_of_char_two`: `μ(q) - 1 ≤ q²` with equality for even `q`;
* `deficiency_lower_bound`: `δ(q) ≥ q^(9/8) / 32` for all large odd `q`.

Here we derive the bound on odd orders and the theorem that no single polynomial gives `ω_n(q)` for
all large prime powers. The source derives the odd-order bound with exponent `M - 7/4` from a
deficiency `δ(q) ≥ c q^(5/4)`; that version is `omega_odd_bound_of_deficiency`, which assumes the
deficiency theorem as the hypothesis `DeficiencyTheorem`. The unconditional `omega_odd_bound` uses
the weaker deficiency proved here and has exponent `M - 15/8`, which suffices for `no_polynomial`.
-/

namespace UnitriangularCliques

open Filter Asymptotics Polynomial

universe u

/-- A deficiency `δ(q) ≥ c q^e` on large odd orders with `e > 1` gives
`ω_n(q) ≤ q^M + q^(M-1) - (1/2)(n-3) c q^(M-3+e)` on large odd orders. -/
theorem omega_le_of_deficiency {n : ℕ} (hn : 5 ≤ n) {c e : ℝ} (hc : 0 < c) (he : 1 < e)
    (Q₀ : ℕ) (h : ∀ (F : Type u) [Field F] [Fintype F], Odd (Fintype.card F) →
      Q₀ ≤ Fintype.card F → c * (Fintype.card F : ℝ) ^ e ≤ deficiency F) :
    ∃ Q : ℕ, ∀ (F : Type u) [Field F] [Fintype F], Odd (Fintype.card F) → Q ≤ Fintype.card F →
      (omega n F : ℝ) ≤ (Fintype.card F : ℝ) ^ expo n + (Fintype.card F : ℝ) ^ (expo n - 1) -
        1 / 2 * ((n : ℝ) - 3) * c * (Fintype.card F : ℝ) ^ ((expo n : ℝ) - 3 + e) := by
  obtain ⟨C, hC⟩ := omega_expansion.{u} hn
  have hn3 : (2 : ℝ) ≤ (n : ℝ) - 3 := by
    have : (5 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnc : 0 < ((n : ℝ) - 3) * c := by positivity
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (show 0 < e - 1 by linarith)).eventually_ge_atTop
      (2 * |C| / (((n : ℝ) - 3) * c)))
  refine ⟨max Q₀ (max ⌈x₀⌉₊ 1), fun F _ _ hodd hq => ?_⟩
  have h6 := six_le_expo hn
  set x : ℝ := (Fintype.card F : ℝ)
  have hq1 : 1 ≤ Fintype.card F := (le_max_right _ _).trans ((le_max_right _ _).trans hq)
  have hx1 : (1 : ℝ) ≤ x := Nat.one_le_cast.2 hq1
  have hx0 : 0 < x := by linarith
  have hxx : x₀ ≤ x := by
    have hc : ⌈x₀⌉₊ ≤ Fintype.card F := (le_max_left _ _).trans ((le_max_right _ _).trans hq)
    have : (⌈x₀⌉₊ : ℝ) ≤ x := Nat.cast_le.2 hc
    exact (Nat.le_ceil x₀).trans this
  have hK := hx₀ x hxx
  rw [div_le_iff₀ hnc] at hK
  have hdef := h F hodd ((le_max_left _ _).trans hq)
  have h1 := (abs_le.1 (hC F)).2
  set M := expo n
  have e1 : x ^ ((M : ℝ) - 3 + e) = x ^ (M - 3) * x ^ e := by
    rw [show (M : ℝ) - 3 + e = ((M - 3 : ℕ) : ℝ) + e by push_cast [show 3 ≤ M by omega]; ring,
      Real.rpow_add hx0, Real.rpow_natCast]
  have e2 : x ^ ((M : ℝ) - 3 + e) = x ^ (M - 2) * x ^ (e - 1) := by
    rw [show (M : ℝ) - 3 + e = ((M - 2 : ℕ) : ℝ) + (e - 1) by
      push_cast [show 2 ≤ M by omega]; ring, Real.rpow_add hx0, Real.rpow_natCast]
  have h3 : ((n : ℝ) - 3) * c * x ^ ((M : ℝ) - 3 + e) ≤
      ((n : ℝ) - 3) * x ^ (M - 3) * deficiency F := by
    rw [e1]
    have : 0 ≤ ((n : ℝ) - 3) * x ^ (M - 3) := by positivity
    nlinarith
  have h4 : C * x ^ (M - 2) ≤ 1 / 2 * ((n : ℝ) - 3) * c * x ^ ((M : ℝ) - 3 + e) := by
    rw [e2]
    have h5 : 0 < x ^ (M - 2) := by positivity
    have h7 : C ≤ |C| := le_abs_self C
    nlinarith
  linarith

/-- **The bound on odd orders.** For all sufficiently large odd `q`,
`ω_n(q) ≤ q^M + q^(M-1) - (1/64)(n-3) q^(M-15/8)`. -/
theorem omega_odd_bound {n : ℕ} (hn : 5 ≤ n) :
    ∃ Q : ℕ, ∀ (F : Type u) [Field F] [Fintype F], Odd (Fintype.card F) → Q ≤ Fintype.card F →
      (omega n F : ℝ) ≤ (Fintype.card F : ℝ) ^ expo n + (Fintype.card F : ℝ) ^ (expo n - 1) -
        1 / 64 * ((n : ℝ) - 3) * (Fintype.card F : ℝ) ^ ((expo n : ℝ) - 15 / 8) := by
  obtain ⟨Q₀, hQ₀⟩ := deficiency_lower_bound.{u}
  obtain ⟨Q, hQ⟩ := omega_le_of_deficiency.{u} hn (c := 1 / 32) (e := 9 / 8) (by norm_num)
    (by norm_num) Q₀ hQ₀
  refine ⟨Q, fun F _ _ hodd hq => ?_⟩
  have := hQ F hodd hq
  rw [show (expo n : ℝ) - 3 + 9 / 8 = (expo n : ℝ) - 15 / 8 by ring] at this
  linarith

/-- The deficiency theorem used by the source: there is an absolute `c > 0` such that for all
sufficiently large odd prime powers `q`, every partial ovoid of `W(3,q)` has at most
`q² + 1 - c q^(5/4)` points. It is not proved here; `deficiency_lower_bound` proves the exponent
`9/8`. -/
def DeficiencyTheorem : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ Q : ℕ, ∀ (F : Type u) [Field F] [Fintype F], Odd (Fintype.card F) →
    Q ≤ Fintype.card F →
      (ovoidNumber F : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 + 1 - c * (Fintype.card F : ℝ) ^ ((5 : ℝ) / 4)

/-- **The bound on odd orders as in the source**, assuming the deficiency theorem: there
is `c > 0` such that for all sufficiently large odd `q`,
`ω_n(q) ≤ q^M + q^(M-1) - (1/2)(n-3) c q^(M-7/4)`. -/
theorem omega_odd_bound_of_deficiency {n : ℕ} (hn : 5 ≤ n) (h : DeficiencyTheorem.{u}) :
    ∃ c : ℝ, 0 < c ∧ ∃ Q : ℕ, ∀ (F : Type u) [Field F] [Fintype F], Odd (Fintype.card F) →
      Q ≤ Fintype.card F →
      (omega n F : ℝ) ≤ (Fintype.card F : ℝ) ^ expo n + (Fintype.card F : ℝ) ^ (expo n - 1) -
        1 / 2 * ((n : ℝ) - 3) * c * (Fintype.card F : ℝ) ^ ((expo n : ℝ) - 7 / 4) := by
  obtain ⟨c, hc, Q₀, hQ₀⟩ := h
  obtain ⟨Q, hQ⟩ := omega_le_of_deficiency.{u} hn (e := 5 / 4) hc (by norm_num) Q₀
    fun F _ _ hodd hq => by have := hQ₀ F hodd hq; rw [deficiency]; linarith
  refine ⟨c, hc, Q, fun F _ _ hodd hq => ?_⟩
  have := hQ F hodd hq
  rwa [show (expo n : ℝ) - 3 + 5 / 4 = (expo n : ℝ) - 7 / 4 by ring] at this

/-- **No single polynomial.** For `n ≥ 5` there is no real polynomial `P` with
`ω_n(q) = P(q)` for all sufficiently large prime powers `q`. -/
theorem no_polynomial {n : ℕ} (hn : 5 ≤ n) :
    ¬ ∃ (P : ℝ[X]) (Q : ℕ), ∀ (F : Type) [Field F] [Fintype F], Q ≤ Fintype.card F →
      (omega n F : ℝ) = P.eval (Fintype.card F : ℝ) := by
  rintro ⟨P, Q, hP⟩
  obtain ⟨C₂, hC₂⟩ := omega_char_two.{0} hn
  obtain ⟨Q₃, hQ₃⟩ := omega_odd_bound.{0} hn
  have h6 := six_le_expo hn
  set M := expo n
  set R : ℝ[X] := P - X ^ M - X ^ (M - 1)
  have hn3 : (2 : ℝ) ≤ (n : ℝ) - 3 := by
    have : (5 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  -- values at large odd primes
  have hodd : ∀ p : ℕ, p.Prime → max Q (max Q₃ 3) ≤ p →
      1 / 64 * ((n : ℝ) - 3) * (p : ℝ) ^ (M - 2) * (p : ℝ) ^ ((1 : ℝ) / 8) ≤ -R.eval (p : ℝ) := by
    intro p hp hpQ
    have := Fact.mk hp
    have hcard : Fintype.card (ZMod p) = p := ZMod.card p
    have hp3 : 3 ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans hpQ)
    have hpodd : Odd (Fintype.card (ZMod p)) := by
      rw [hcard]; exact hp.odd_of_ne_two (by omega)
    have hQ3p : Q₃ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hpQ)
    have hQp : Q ≤ p := (le_max_left _ _).trans hpQ
    have h1 := hQ₃ (ZMod p) hpodd (by rw [hcard]; exact hQ3p)
    have h2 := hP (ZMod p) (by rw [hcard]; exact hQp)
    rw [hcard] at h1 h2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have e : (p : ℝ) ^ ((M : ℝ) - 15 / 8) = (p : ℝ) ^ (M - 2) * (p : ℝ) ^ ((1 : ℝ) / 8) := by
      rw [show (M : ℝ) - 15 / 8 = ((M - 2 : ℕ) : ℝ) + 1 / 8 by
        push_cast [show 2 ≤ M by omega]; ring, Real.rpow_add hp0, Real.rpow_natCast]
    rw [e] at h1
    simp only [R, eval_sub, eval_pow, eval_X]
    linarith
  -- values at large powers of two
  have heven : ∀ k : ℕ, k ≠ 0 → Q ≤ 2 ^ k →
      |R.eval ((2 : ℝ) ^ k)| ≤ C₂ * ((2 : ℝ) ^ k) ^ (M - 2) := by
    intro k hk hkQ
    let : Fintype (GaloisField 2 k) := Fintype.ofFinite _
    have hcard : Fintype.card (GaloisField 2 k) = 2 ^ k := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 k hk]
    have h1 := hC₂ (GaloisField 2 k)
    have h2 := hP (GaloisField 2 k) (by rw [hcard]; exact hkQ)
    rw [hcard] at h1 h2
    push_cast at h1 h2
    simp only [R, eval_sub, eval_pow, eval_X]
    rw [← h2]
    convert h1 using 2; ring
  -- the polynomial is not zero
  have hR0 : R ≠ 0 := by
    intro h0
    obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max Q (max Q₃ 3))
    have := hodd p hp hpN
    rw [h0, eval_zero, neg_zero] at this
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have : 0 < 1 / 64 * ((n : ℝ) - 3) * (p : ℝ) ^ (M - 2) * (p : ℝ) ^ ((1 : ℝ) / 8) := by
      have := Real.rpow_pos_of_pos hp0 ((1 : ℝ) / 8)
      positivity
    linarith
  set a := R.leadingCoeff
  have ha : a ≠ 0 := leadingCoeff_ne_zero.2 hR0
  have ha0 : 0 < |a| := abs_pos.2 ha
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.1 ((isEquivalent_atTop_lead R).isLittleO.bound
    (show (0 : ℝ) < 1 / 2 by norm_num))
  have hlow : ∀ x : ℝ, max x₁ 1 ≤ x →
      1 / 2 * |a| * x ^ R.natDegree ≤ |R.eval x| ∧ |R.eval x| ≤ 3 / 2 * |a| * x ^ R.natDegree := by
    intro x hx
    have h1 := hx₁ x ((le_max_left _ _).trans hx)
    have hx0 : 0 ≤ x := by linarith [le_max_right x₁ 1]
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx0] at h1
    have h2 := abs_sub_abs_le_abs_sub (R.eval x) (a * x ^ R.natDegree)
    have h3 := abs_sub_abs_le_abs_sub (a * x ^ R.natDegree) (R.eval x)
    rw [abs_sub_comm] at h3
    rw [abs_mul, abs_pow, abs_of_nonneg hx0] at h2 h3
    constructor <;> linarith
  by_cases hD : M - 1 ≤ R.natDegree
  · -- along powers of two the polynomial grows too fast
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max (max x₁ 1) (max (Q : ℝ) (2 * |C₂| / |a| + 1)))
      (show (1 : ℝ) < 2 by norm_num)
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hk
      linarith [le_max_right x₁ 1, le_max_left (max x₁ 1) (max (Q : ℝ) (2 * |C₂| / |a| + 1))]
    set x : ℝ := (2 : ℝ) ^ k
    have hx1 : 1 ≤ x := by
      have := (le_max_right x₁ 1).trans ((le_max_left _ _).trans hk.le); exact this
    have hxQ : Q ≤ 2 ^ k := by
      have h1 : (Q : ℝ) < x := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hk
      have h2 : ((Q : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by push_cast; exact h1.le
      exact_mod_cast h2
    have h1 := (hlow x ((le_max_left _ _).trans hk.le)).1
    have h2 := heven k hk0 hxQ
    have h3 : x ^ (M - 1) ≤ x ^ R.natDegree := pow_le_pow_right₀ hx1 hD
    have h4 : x ^ (M - 1) = x ^ (M - 2) * x := by
      rw [← pow_succ]; congr 1; omega
    have h5 : 2 * |C₂| / |a| + 1 < x :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hk
    have h7 : 0 < x ^ (M - 2) := by positivity
    have h8 : 2 * |C₂| < |a| * x := by
      rw [div_add_one ha0.ne', div_lt_iff₀ ha0] at h5; nlinarith
    have h9 : C₂ ≤ |C₂| := le_abs_self _
    nlinarith
  · -- along odd primes the deficiency is too large
    rw [not_le] at hD
    set K : ℝ := 96 * |a| / ((n : ℝ) - 3) + 1
    obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max (max Q (max Q₃ 3))
      (max ⌈max x₁ 1⌉₊ ⌈K ^ 8⌉₊))
    have hpQ : max Q (max Q₃ 3) ≤ p := (le_max_left _ _).trans hpN
    have hpx : max x₁ 1 ≤ (p : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hpN))
    have hpK : K ^ 8 ≤ (p : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hpN))
    have h1 := hodd p hp hpQ
    have h2 := (hlow p hpx).2
    have hp1 : (1 : ℝ) ≤ p := (le_max_right _ _).trans hpx
    have h3 : (p : ℝ) ^ R.natDegree ≤ (p : ℝ) ^ (M - 2) := pow_le_pow_right₀ hp1 (by omega)
    have h4 : -R.eval (p : ℝ) ≤ |R.eval (p : ℝ)| := neg_le_abs _
    have h7 : 0 < (p : ℝ) ^ (M - 2) := by positivity
    -- the eighth root of `p`
    set s := (p : ℝ) ^ ((1 : ℝ) / 8)
    have hs0 : 0 ≤ s := Real.rpow_nonneg (by linarith) _
    have hs8 : s ^ 8 = p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have hsK : s ≤ 96 * |a| / ((n : ℝ) - 3) := by
      have h8 : 1 / 64 * ((n : ℝ) - 3) * s ≤ 3 / 2 * |a| := by
        have : 1 / 64 * ((n : ℝ) - 3) * (p : ℝ) ^ (M - 2) * s ≤ 3 / 2 * |a| * (p : ℝ) ^ (M - 2) := by
          nlinarith
        nlinarith
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hK0 : 0 ≤ 96 * |a| / ((n : ℝ) - 3) := by positivity
    have : s ^ 8 < K ^ 8 := pow_lt_pow_left₀ (by linarith) hs0 (by norm_num)
    linarith

/-- **The bound on odd orders, with the constant of the deficiency theorem.** If
`μ(q) ≤ q² + 1 - c q^(5/4)` for all large odd `q`, then the source's inequality holds with the
same `c`. -/
theorem omega_odd_bound_same_constant {n : ℕ} (hn : 5 ≤ n) {c : ℝ} (hc : 0 < c)
    (h : ∃ Q : ℕ, ∀ (F : Type u) [Field F] [Fintype F], Odd (Fintype.card F) →
      Q ≤ Fintype.card F →
      (ovoidNumber F : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 + 1 -
        c * (Fintype.card F : ℝ) ^ ((5 : ℝ) / 4)) :
    ∃ Q : ℕ, ∀ (F : Type u) [Field F] [Fintype F], Odd (Fintype.card F) →
      Q ≤ Fintype.card F →
      (omega n F : ℝ) ≤ (Fintype.card F : ℝ) ^ expo n + (Fintype.card F : ℝ) ^ (expo n - 1) -
        1 / 2 * ((n : ℝ) - 3) * c * (Fintype.card F : ℝ) ^ ((expo n : ℝ) - 7 / 4) := by
  obtain ⟨Q₀, hQ₀⟩ := h
  obtain ⟨Q, hQ⟩ := omega_le_of_deficiency.{u} hn (e := 5 / 4) hc (by norm_num) Q₀
    fun F _ _ hodd hq => by have := hQ₀ F hodd hq; rw [deficiency]; linarith
  refine ⟨Q, fun F _ _ hodd hq => ?_⟩
  have := hQ F hodd hq
  rwa [show (expo n : ℝ) - 3 + 5 / 4 = (expo n : ℝ) - 7 / 4 by ring] at this

/-- In dimension five over a field with two elements the maximum on the two largest indices is
`44`, as in the direct matrix check. -/
theorem ncMax_topSet_five_two (F : Type*) [Field F] [Fintype F] [CharP F 2]
    (h : Fintype.card F = 2) : ncMax (topSet 5 F) = 44 := by
  rw [ncMax_topSet_eq le_rfl, ovoidNumber_eq, chartNumber_of_char_two, h]
  rfl

end UnitriangularCliques
