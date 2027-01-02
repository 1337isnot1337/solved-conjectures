module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# The exponents in the divisor theorem

For `b > 1` the equation `α log α - α + 1 = α log b` has exactly one root `α > b`. The other
parameters are `r = log α / log b`, `κ = α log b` and `β = 1 / (2 (r - 1))`.
-/

@[expose] public section

namespace ErdosBarrierHeights

open Set

theorem existsUnique_alpha {b : ℝ} (hb : 1 < b) :
    ∃! α : ℝ, b < α ∧ α * Real.log α - α + 1 = α * Real.log b := by
  have hb0 : 0 < b := by linarith
  set g : ℝ → ℝ := fun x => x * Real.log x - x + 1 - x * Real.log b with hg
  have hcont : ContinuousOn g (Ici b) := by
    intro x hx
    have hx0 : x ≠ 0 := (hb0.trans_le hx).ne'
    exact (((continuousAt_id.mul (Real.continuousAt_log hx0)).sub continuousAt_id).add_const 1
      |>.sub (continuousAt_id.mul_const _)).continuousWithinAt
  have hmono : StrictMonoOn g (Ici b) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici b) hcont fun x hx => ?_
    rw [interior_Ici, mem_Ioi] at hx
    have hx0 : 0 < x := hb0.trans hx
    have hd : HasDerivAt g (1 * Real.log x + x * x⁻¹ - 1 - 1 * Real.log b) x :=
      ((((hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')).sub (hasDerivAt_id x)).add_const
        1).sub ((hasDerivAt_id x).mul_const _)
    rw [hd.deriv, mul_inv_cancel₀ hx0.ne']
    have := Real.log_lt_log hb0 hx
    linarith
  have hb1 : g b = 1 - b := by simp only [hg]; ring
  have he : g (b * Real.exp 1) = 1 := by
    simp only [hg]
    rw [Real.log_mul hb0.ne' (Real.exp_pos 1).ne', Real.log_exp]; ring
  have hbe : b ≤ b * Real.exp 1 :=
    le_mul_of_one_le_right hb0.le (Real.one_le_exp zero_le_one)
  obtain ⟨α, hα, h0⟩ := intermediate_value_Icc hbe (hcont.mono Icc_subset_Ici_self)
    (show (0 : ℝ) ∈ Icc (g b) (g (b * Real.exp 1)) by
      rw [hb1, he]; exact ⟨by linarith, zero_le_one⟩)
  have hαb : b < α := lt_of_le_of_ne hα.1 (by rintro rfl; rw [hb1] at h0; linarith)
  refine ⟨α, ⟨hαb, by simp only [hg] at h0; linarith⟩, ?_⟩
  rintro y ⟨hy, hy0⟩
  exact hmono.injOn hy.le hαb.le (by rw [h0]; simp only [hg]; linarith)

/-- The root `α > b` of `α log α - α + 1 = α log b`, for `b > 1` (and `1` otherwise). -/
noncomputable def alphaRoot (b : ℝ) : ℝ :=
  if h : 1 < b then (existsUnique_alpha h).choose else 1

/-- The tail exponent `r = log α / log b`. -/
noncomputable def tailExp (b : ℝ) : ℝ := Real.log (alphaRoot b) / Real.log b

/-- The exponent `κ = α log b` of `log X`. -/
noncomputable def kappa (b : ℝ) : ℝ := alphaRoot b * Real.log b

/-- The exponent `β = 1 / (2 (r - 1))` of `log log X`. -/
noncomputable def betaExp (b : ℝ) : ℝ := 1 / (2 * (tailExp b - 1))

theorem alphaRoot_spec {b : ℝ} (hb : 1 < b) : b < alphaRoot b ∧
    alphaRoot b * Real.log (alphaRoot b) - alphaRoot b + 1 = alphaRoot b * Real.log b := by
  unfold alphaRoot
  rw [dite_eq_left hb]
  exact (existsUnique_alpha hb).choose_spec.1

theorem one_lt_tailExp {b : ℝ} (hb : 1 < b) : 1 < tailExp b := by
  unfold tailExp
  rw [one_lt_div (Real.log_pos hb)]
  exact Real.log_lt_log (by linarith) (alphaRoot_spec hb).1

theorem alpha_sub_one {b : ℝ} (hb : 1 < b) : alphaRoot b - 1 = (tailExp b - 1) * kappa b := by
  have h := (alphaRoot_spec hb).2
  have hl := (Real.log_pos hb).ne'
  unfold tailExp kappa
  field_simp
  linarith

theorem betaExp_pos {b : ℝ} (hb : 1 < b) : 0 < betaExp b := by
  have := one_lt_tailExp hb
  unfold betaExp
  have : 0 < tailExp b - 1 := by linarith
  positivity

theorem kappa_pos {b : ℝ} (hb : 1 < b) : 0 < kappa b := by
  have := (alphaRoot_spec hb).1
  exact mul_pos (by linarith) (Real.log_pos hb)

theorem rpow_tailExp {b : ℝ} (hb : 1 < b) : b ^ tailExp b = alphaRoot b := by
  have h := (alphaRoot_spec hb).1
  rw [Real.rpow_def_of_pos (by linarith), tailExp, mul_div_cancel₀ _ (Real.log_pos hb).ne',
    Real.exp_log (by linarith)]

/-- The functions of the divisor theorem: nonnegative and multiplicative with `f 1 = 1`, equal to
`b` at every prime, and with `b ≤ f (p ^ j) ≤ C (j + 1) ^ C` for `j ≥ 1`. -/
structure DivisorLike (b C : ℝ) (f : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ f n
  one : f 1 = 1
  mul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n
  prime : ∀ p : ℕ, p.Prime → f p = b
  pow : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 1 ≤ j → b ≤ f (p ^ j) ∧ f (p ^ j) ≤ C * ((j : ℝ) + 1) ^ C

/-- Polynomial growth of a power of the prime-power bound is absorbed by `(3/2) ^ j`. -/
theorem poly_le_geometric (C r : ℝ) (hC : 0 ≤ C) : ∃ A : ℝ, 0 ≤ A ∧ ∀ j : ℕ,
    (C * ((j : ℝ) + 1) ^ C) ^ r ≤ A * (3 / 2) ^ j := by
  set k := ⌈C * r⌉₊
  have h1 := (tendsto_pow_const_div_const_pow_of_one_lt k (show (1 : ℝ) < 3 / 2 by norm_num)).comp
    (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨B, hB⟩ := h1.bddAbove_range
  have hB' : ∀ j : ℕ, ((j : ℝ) + 1) ^ k ≤ B * (3 / 2) ^ (j + 1) := by
    intro j
    have h2 := hB ⟨j, rfl⟩
    simp only [Function.comp] at h2
    rw [div_le_iff₀ (by positivity)] at h2
    exact_mod_cast h2
  have hB0 : 0 ≤ B := by
    have h3 := hB' 0
    norm_num at h3
    linarith
  refine ⟨C ^ r * B * (3 / 2), by positivity, fun j => ?_⟩
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul (by positivity)]
  have h4 : ((j : ℝ) + 1) ^ (C * r) ≤ ((j : ℝ) + 1) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hj (Nat.le_ceil _)
  calc C ^ r * ((j : ℝ) + 1) ^ (C * r) ≤ C ^ r * (B * (3 / 2) ^ (j + 1)) := by
        gcongr; exact h4.trans (hB' j)
    _ = _ := by rw [pow_succ]; ring

theorem DivisorLike.C_pos {b C : ℝ} {f : ℕ → ℝ} (hf : DivisorLike b C f) (hb : 1 < b) : 0 < C := by
  have h := hf.pow 2 Nat.prime_two 1 le_rfl
  by_contra hC
  have : C * (((1 : ℕ) : ℝ) + 1) ^ C ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hC) (by positivity)
  linarith

theorem DivisorLike.squarefree {b C : ℝ} {f : ℕ → ℝ} (hf : DivisorLike b C f) {t : ℕ}
    (ht : Squarefree t) : f t = b ^ t.primeFactors.card := by
  induction t using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd ht not_squarefree_zero
  | one => simp [hf.one]
  | prime_pow p n hp hn =>
    have hn1 : n = 1 := by
      rcases Nat.squarefree_pow_iff hp.ne_one hn.ne' |>.1 ht with ⟨-, h⟩
      exact h
    subst hn1
    rw [pow_one, hf.prime p hp, hp.primeFactors, Finset.card_singleton, pow_one]
  | coprime a c ha hc hac iha ihc =>
    have h := (Nat.squarefree_mul hac).1 ht
    rw [hf.mul hac, iha h.1, ihc h.2, hac.primeFactors_mul,
      Finset.card_union_of_disjoint hac.disjoint_primeFactors, pow_add]

end ErdosBarrierHeights
