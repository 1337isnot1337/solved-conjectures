import Conjectures.BksSkewNormality.Limit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Straight shapes with a fixed number of cells outside a longest line

The characteristic function of the centered major index is a quotient of products of `sinc`
factors.  For large shapes with exactly `m` cells outside a longest line it is close to the `m`-th
power of one factor.
-/

open scoped Classical
open Finset

namespace BksSkewNormality

open Straight

theorem one_sub_cexp (x : ℝ) : 1 - Complex.exp (Complex.I * x) =
    -Complex.I * x * Complex.exp (Complex.I * x / 2) * (Real.sinc (x / 2) : ℝ) := by
  by_cases hx : x = 0
  · subst hx; simp
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [Real.sinc_of_ne_zero (by simpa using hx)]
  push_cast
  have e1 : Complex.exp (Complex.I * x) = Complex.exp (Complex.I * x / 2) *
      Complex.exp (Complex.I * x / 2) := by rw [← Complex.exp_add]; ring_nf
  have e2 : Complex.exp (Complex.I * x / 2) * Complex.exp (-(x / 2) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; ring_nf; simp
  have e3 : Complex.exp (x / 2 * Complex.I) = Complex.exp (Complex.I * x / 2) := by ring_nf
  unfold Complex.sin
  rw [e3, e1]
  generalize Complex.exp (Complex.I * x / 2) = E at *
  generalize Complex.exp (-(x / 2) * Complex.I) = E' at *
  have : -Complex.I * x * E * ((E' - E) * Complex.I / 2 / (x / 2)) =
      -(Complex.I * Complex.I) * (E * E' - E * E) := by field_simp
  rw [this, Complex.I_mul_I, e2]; ring

theorem prod_one_sub {ι : Type*} (A : Finset ι) (g : ι → ℕ) (z : ℝ) :
    ∏ a ∈ A, (1 - Complex.exp (Complex.I * z) ^ g a) =
      (-Complex.I * z) ^ A.card * ((∏ a ∈ A, (g a : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * z * ((∑ a ∈ A, (g a : ℝ) : ℝ) : ℂ) / 2) *
          ((∏ a ∈ A, Real.sinc (g a * z / 2) : ℝ) : ℂ) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    have e1 : Complex.exp (Complex.I * z) ^ g a = Complex.exp (Complex.I * ((g a * z : ℝ) : ℂ)) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [prod_insert ha, prod_insert ha, prod_insert ha, sum_insert ha, card_insert_of_notMem ha, ih,
      e1, one_sub_cexp]
    have e2 : Complex.exp (Complex.I * z * (((g a : ℝ) + ∑ a ∈ A, (g a : ℝ) : ℝ) : ℂ) / 2) =
        Complex.exp (Complex.I * ((g a * z : ℝ) : ℂ) / 2) *
          Complex.exp (Complex.I * z * ((∑ a ∈ A, (g a : ℝ) : ℝ) : ℂ) / 2) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e2]; push_cast; ring

/-- The characteristic function as a quotient of products of `sinc` factors. -/
theorem straight.Ph_sinc {ν : Diagram} (hν : straight ν) (h0 : 0 < ν.card) :
    ∃ (S : Finset ℕ) (N : Finset (ℕ × ℕ)) (h : ℕ × ℕ → ℕ), S.card = aft ν ∧ N.card = aft ν ∧
      (∀ j ∈ S, ν.card < j + 2 * aft ν ∧ j ≤ ν.card) ∧ (∀ p ∈ N, h p ≤ aft ν) ∧
        ∀ z : ℝ, Ph ν z * ((∏ p ∈ N, Real.sinc (h p * z / 2) : ℝ) : ℂ) =
          ((∏ j ∈ S, Real.sinc (j * z / 2) : ℝ) : ℂ) := by
  obtain ⟨s, l, lam, cn, h1, h2, h3, h4, -⟩ := exists_SD ν hν (card_pos.1 h0)
  obtain ⟨-, -, -, k3, k4⟩ := small_arc hν h1 h2 h4
  obtain ⟨-, hb⟩ := hook_red hν h1 h2 h4
  have ha : s.card - lam 0 = aft ν := by rw [aft, h3, h2]
  have hcS := h1.cardS
  have hcN := h1.cardnu
  rw [ha] at hcS hcN
  refine ⟨SS s (lam 0), nu s, hk s, hcS, hcN, fun j hj => ⟨?_, h2 ▸ (h1.Sle hj).2⟩,
    fun p hp => hcN ▸ nu_le s hp, fun z => ?_⟩
  · -- short hooks of the first row
    by_contra hc
    have hj1 := (h1.Sle hj).1
    have hle : j + aft ν ≤ lam 0 := by have := h1.legsum; omega
    have hlt : lam 0 - j < lam 0 := by omega
    have hk0 := h1.hk0 hlt
    have hcn : cn (lam 0 - j) = 1 := by
      by_contra hne
      have h5 : (range (lam 0 - j + 1)).image (fun i => (1, i)) ⊆ nu s := fun p hp => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
        have := h1.canti i (lam 0 - j) (by have := mem_range.1 hi; omega)
        exact mem_filter.2 ⟨(h1.col 1 i).2 (by omega), by simp⟩
      have h6 := card_le_card h5
      rw [card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2, card_range, hcN] at h6
      omega
    refine (mem_sdiff.1 hj).2 (mem_image.2 ⟨lam 0 - j, mem_range.2 hlt, ?_⟩)
    rw [hk0.1, hcn]; omega
  · by_cases hz : z = 0
    · subst hz
      have h5 : ((tabs ν).card : ℂ) ≠ 0 := by exact_mod_cast (card_tabs_pos ν).ne'
      simp [Ph, h5]
    have hF : ∑ f ∈ tabs ν, Complex.exp (Complex.I * ((major f : ℂ) - avg ν) * z) =
        FF ν (Complex.exp (Complex.I * z)) * Complex.exp (-(Complex.I * avg ν * z)) := by
      rw [FF, sum_mul]
      refine sum_congr rfl fun f _ => ?_
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
    have h5 := hb (Complex.exp (Complex.I * z))
    rw [prod_one_sub, prod_one_sub, hcS, hcN] at h5
    have hz' : (-Complex.I * z) ^ aft ν ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (by exact_mod_cast hz))
    have hN : ((∏ p ∈ nu s, (hk s p : ℝ) : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < ∏ p ∈ nu s, (hk s p : ℝ) :=
        prod_pos fun p _ => by exact_mod_cast hk_pos s p
      exact_mod_cast this.ne'
    have hT : ((tabs ν).card : ℂ) ≠ 0 := by exact_mod_cast (card_tabs_pos ν).ne'
    have k4' : ((tabs ν).card : ℂ) * ((∏ p ∈ nu s, (hk s p : ℝ) : ℝ) : ℂ) =
        ((∏ j ∈ SS s (lam 0), (j : ℝ) : ℝ) : ℂ) := by exact_mod_cast k4
    rw [Ph, hF, k3]
    set HN := ((∏ p ∈ nu s, (hk s p : ℝ) : ℝ) : ℂ)
    set HS := ((∏ j ∈ SS s (lam 0), (j : ℝ) : ℝ) : ℂ)
    set QN := ((∏ p ∈ nu s, Real.sinc (hk s p * z / 2) : ℝ) : ℂ)
    set QS := ((∏ j ∈ SS s (lam 0), Real.sinc (j * z / 2) : ℝ) : ℂ)
    set b : ℕ := ∑ p ∈ ν, p.1
    set a₁ : ℝ := ∑ j ∈ SS s (lam 0), (j : ℝ)
    set a₂ : ℝ := ∑ p ∈ nu s, (hk s p : ℝ)
    have e1 : Complex.exp (Complex.I * z) ^ b = Complex.exp (Complex.I * z * b) := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have e2 : Complex.exp (-(Complex.I * ((b + (a₁ - a₂) / 2 : ℝ) : ℂ) * z)) *
        (Complex.exp (Complex.I * z * b) * Complex.exp (Complex.I * z * a₁ / 2)) =
          Complex.exp (Complex.I * z * a₂ / 2) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have e3 : Complex.exp (Complex.I * z * a₂ / 2) ≠ 0 := Complex.exp_ne_zero _
    rw [e1] at h5
    rw [div_mul_eq_mul_div, div_eq_iff hT]
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hz' hN) e3) ?_
    set F := FF ν (Complex.exp (Complex.I * z))
    set X := Complex.exp (-(Complex.I * ((b + (a₁ - a₂) / 2 : ℝ) : ℂ) * z))
    linear_combination X * h5 + QS * (-Complex.I * z) ^ aft ν * HS * e2 -
      QS * (-Complex.I * z) ^ aft ν * Complex.exp (Complex.I * z * a₂ / 2) * k4'

theorem prod_sub_pow_le {ι : Type*} (A : Finset ι) (x : ι → ℝ) (c : ℝ) {ω : ℝ} (hc : |c| ≤ 1)
    (hx : ∀ i ∈ A, |x i| ≤ 1) (h : ∀ i ∈ A, |x i - c| ≤ ω) :
    |∏ i ∈ A, x i - c ^ A.card| ≤ A.card * ω := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    have h1 := ih (fun i hi => hx i (mem_insert_of_mem hi)) fun i hi => h i (mem_insert_of_mem hi)
    rw [prod_insert ha, card_insert_of_notMem ha, pow_succ]
    have h2 : |c ^ A.card| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hc
    calc _ = |x a * (∏ i ∈ A, x i - c ^ A.card) + (x a - c) * c ^ A.card| := by congr 1; ring
      _ ≤ 1 * (A.card * ω) + ω * 1 := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            exact mul_le_mul (hx a (mem_insert_self _ _)) h1 (abs_nonneg _) zero_le_one
          · rw [abs_mul]
            exact mul_le_mul (h a (mem_insert_self _ _)) h2 (abs_nonneg _)
              ((abs_nonneg _).trans (h a (mem_insert_self _ _)))
      _ = _ := by push_cast; ring

theorem norm_Ph_le (s : Diagram) (z : ℝ) : ‖Ph s z‖ ≤ 1 := by
  rw [Ph, norm_div, Complex.norm_natCast,
    div_le_one (by exact_mod_cast card_tabs_pos s)]
  refine (norm_sum_le _ _).trans ?_
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine sum_le_sum fun f _ => le_of_eq ?_
  have : Complex.I * ((major f : ℂ) - avg s) * z =
      Complex.I * ((((major f : ℝ) - avg s) * z : ℝ) : ℂ) := by push_cast; ring
  rw [this, norm_exp_I_mul]; simp

/-- The characteristic function of a large straight shape with `m` cells outside a longest line. -/
theorem Ph_near_sinc (m : ℕ) (τ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ ν : Diagram,
    straight ν → 0 < ν.card → aft ν = m → ∀ z : ℝ, |ν.card * z / 2 - τ| ≤ δ → m * |z| ≤ δ →
      ‖Ph ν z - ((Real.sinc τ ^ m : ℝ) : ℂ)‖ ≤ ε := by
  set ω := ε / (2 * (m + 1)) with hω
  have hω0 : 0 < ω := by positivity
  obtain ⟨δ₁, h1, H1⟩ := Metric.continuousAt_iff.1 (Real.continuous_sinc.continuousAt (x := τ)) ω hω0
  obtain ⟨δ₂, h2, H2⟩ := Metric.continuousAt_iff.1 (Real.continuous_sinc.continuousAt (x := 0)) ω hω0
  refine ⟨min δ₁ δ₂ / 3, by positivity, fun ν hν h0 ha z hz1 hz2 => ?_⟩
  have hd1 : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
  have hd2 : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
  obtain ⟨S, N, h, k1, k2, k3, k4, k5⟩ := hν.Ph_sinc h0
  rw [ha] at k1 k2 k3 k4
  have hS : |∏ j ∈ S, Real.sinc (j * z / 2) - Real.sinc τ ^ S.card| ≤ S.card * ω := by
    refine prod_sub_pow_le S _ _ (Real.abs_sinc_le_one _) (fun _ _ => Real.abs_sinc_le_one _)
      fun j hj => ?_
    have h3 := k3 j hj
    refine le_of_lt (H1 (x := j * z / 2) ?_)
    rw [Real.dist_eq]
    have h4 : |((j : ℝ) - ν.card) * z| ≤ 2 * m * |z| := by
      rw [abs_mul]
      gcongr
      have h5 : (ν.card : ℝ) ≤ j + 2 * m := by exact_mod_cast h3.1.le
      have h6 : (j : ℝ) ≤ ν.card := by exact_mod_cast h3.2
      rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have e : (j : ℝ) * z / 2 - τ = (ν.card * z / 2 - τ) + (j - ν.card) * z / 2 := by ring
    rw [e]
    have h7 : |((j : ℝ) - ν.card) * z / 2| ≤ m * |z| := by
      rw [abs_div, abs_two]; linarith
    have := abs_add_le (ν.card * z / 2 - τ) ((j - ν.card) * z / 2)
    have : 0 < min δ₁ δ₂ := lt_min h1 h2
    linarith
  have hN : |∏ p ∈ N, Real.sinc (h p * z / 2) - 1 ^ N.card| ≤ N.card * ω := by
    refine prod_sub_pow_le N _ _ (by simp) (fun _ _ => Real.abs_sinc_le_one _) fun p hp => ?_
    rw [← Real.sinc_zero]
    refine le_of_lt (H2 (x := h p * z / 2) ?_)
    rw [Real.dist_eq, sub_zero, abs_div, abs_mul, abs_two, Nat.abs_cast]
    have h3 : (h p : ℝ) * |z| ≤ m * |z| := by
      gcongr; exact_mod_cast k4 p hp
    have : 0 < min δ₁ δ₂ := lt_min h1 h2
    have : 0 ≤ (h p : ℝ) * |z| := by positivity
    linarith
  rw [k1] at hS
  rw [k2, one_pow] at hN
  set A := ∏ j ∈ S, Real.sinc (j * z / 2)
  set B := ∏ p ∈ N, Real.sinc (h p * z / 2)
  have e : Ph ν z - ((Real.sinc τ ^ m : ℝ) : ℂ) =
      -(Ph ν z * ((B - 1 : ℝ) : ℂ)) + ((A - Real.sinc τ ^ m : ℝ) : ℂ) := by
    have := k5 z
    push_cast; linear_combination this
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h8 : ‖Ph ν z‖ * |B - 1| ≤ 1 * (m * ω) :=
    mul_le_mul (norm_Ph_le ν z) hN (abs_nonneg _) zero_le_one
  have h9 : 2 * (m * ω) ≤ ε := by
    have : 2 * (((m : ℝ) + 1) * ω) = ε := by rw [hω]; field_simp
    linarith
  linarith

end BksSkewNormality
