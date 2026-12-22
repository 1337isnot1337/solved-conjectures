import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Finite Tutte identities and angular comparison

At degree four the angular expression at π/2 exceeds a uniform finite-graph
upper bound. Other results include the Bethe derivative, conversion to the
random-cluster sum, and cancellation at the origin or at a bridge. Component
counts use Mathlib connected components of the spanning subgraph.
-/

namespace RandomClusterRegular

open Finset SimpleGraph
open scoped Classical

noncomputable section

/-! ## 1. Bethe functions and fixed-point algebra -/

def cVal (q : ℝ) : ℝ := q - 1

def A (q w t : ℝ) : ℝ := 1 + w + (q - 1) * t

def B (q w t : ℝ) : ℝ := 1 + (w + (q - 1)) * t

def J (q w t : ℝ) : ℝ := A q w t + (q - 1) * t * B q w t

def f (q w t : ℝ) : ℝ := B q w t / A q w t

def betheF (d : ℕ) (q w t : ℝ) : ℝ :=
  (A q w t ^ d + (q - 1) * B q w t ^ d) / (J q w t) ^ ((d : ℝ) / 2)

/-- The angular function `Φ(θ)` from `limit.md` / Bencs–Borbényi–Csikvári p. 247. -/
def Phi (d : ℕ) (q w θ : ℝ) : ℝ :=
  (Real.sqrt (1 + w / q) * Real.cos θ +
      Real.sqrt ((q - 1) * w / q) * Real.sin θ) ^ d +
    (q - 1) *
      (Real.sqrt (1 + w / q) * Real.cos θ -
        Real.sqrt (w / (q * (q - 1))) * Real.sin θ) ^ d

theorem J_eq_quad (q w t : ℝ) :
    J q w t = (1 + (q - 1) * t) ^ 2 + w * (1 + (q - 1) * t ^ 2) := by
  unfold J A B
  ring

theorem A_sub_B (q w t : ℝ) : A q w t - B q w t = w * (1 - t) := by
  unfold A B
  ring

theorem B_mul_A_sub (q w t : ℝ) :
    (w + (q - 1)) * A q w t - (q - 1) * B q w t = w * (q + w) := by
  unfold A B
  ring

theorem f_sub_self (q w t : ℝ) (hA : A q w t ≠ 0) :
    f q w t - t = (1 - t) * (1 + (q - 1) * t) / A q w t := by
  unfold f A B at *
  field_simp [hA]
  ring

theorem f_one (q w : ℝ) (h : q + w ≠ 0) : f q w 1 = 1 := by
  unfold f A B
  rw [show 1 + (w + (q - 1)) * 1 = q + w by ring,
    show 1 + w + (q - 1) * 1 = q + w by ring, div_self h]

theorem betheF_at_one (d : ℕ) {q w : ℝ} (hq : 0 < q) (hw : 0 ≤ w) :
    betheF d q w 1 = q * (1 + w / q) ^ ((d : ℝ) / 2) := by
  have hqw : 0 < q + w := by linarith
  have hA : A q w 1 = q + w := by unfold A; ring
  have hB : B q w 1 = q + w := by unfold B; ring
  have hJ : J q w 1 = q * (q + w) := by unfold J A B; ring
  unfold betheF
  rw [hA, hB, hJ]
  have hnum : (q + w) ^ d + (q - 1) * (q + w) ^ d = q * (q + w) ^ d := by ring
  rw [hnum]
  have h1 : (q * (q + w)) ^ ((d : ℝ) / 2) = q ^ ((d : ℝ) / 2) * (q + w) ^ ((d : ℝ) / 2) :=
    Real.mul_rpow (le_of_lt hq) (le_of_lt hqw)
  have h2 : (1 + w / q) ^ ((d : ℝ) / 2) = (q + w) ^ ((d : ℝ) / 2) / q ^ ((d : ℝ) / 2) := by
    have hrew : 1 + w / q = (q + w) / q := by field_simp [ne_of_gt hq]
    rw [hrew, Real.div_rpow (le_of_lt hqw) (le_of_lt hq)]
  have h3 : (q + w) ^ d = (q + w) ^ ((d : ℝ) / 2) * (q + w) ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add hqw, add_halves, Real.rpow_natCast]
  rw [h1, h2, h3]
  have hqpow : q ^ ((d : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hq _)
  have hqwpow : (q + w) ^ ((d : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hqw _)
  field_simp [hqpow, hqwpow]

/-- Reciprocal parametrization equivalence with Bencs–Borbényi–Csikvári §4.1 (`limit.md`). -/
theorem reciprocal_fixed_point_iff (d : ℕ) {q w R : ℝ} (hR : 0 < R)
    (h1 : R + q + w - 1 ≠ 0) (h2 : (1 + w) * R + (q - 1) ≠ 0) :
    R = (((1 + w) * R + (q - 1)) / (R + q + w - 1)) ^ (d - 1) ↔
      R⁻¹ = (f q w R⁻¹) ^ (d - 1) := by
  have hRne : R ≠ 0 := ne_of_gt hR
  have hA : A q w R⁻¹ = ((1 + w) * R + (q - 1)) / R := by
    unfold A; field_simp [hRne]
  have hB : B q w R⁻¹ = (R + q + w - 1) / R := by
    unfold B; field_simp [hRne]; ring
  have hf : f q w R⁻¹ = (R + q + w - 1) / ((1 + w) * R + (q - 1)) := by
    unfold f; rw [hA, hB]; field_simp [hRne, h2]
  rw [hf]
  constructor
  · intro h
    calc
      R⁻¹ = ((((1 + w) * R + (q - 1)) / (R + q + w - 1)) ^ (d - 1))⁻¹ := by rw [← h]
      _ = (((1 + w) * R + (q - 1)) / (R + q + w - 1))⁻¹ ^ (d - 1) := by rw [inv_pow]
      _ = ((R + q + w - 1) / ((1 + w) * R + (q - 1))) ^ (d - 1) := by rw [inv_div]
  · intro h
    calc
      R = (R⁻¹)⁻¹ := (inv_inv R).symm
      _ = (((R + q + w - 1) / ((1 + w) * R + (q - 1))) ^ (d - 1))⁻¹ := by rw [h]
      _ = ((R + q + w - 1) / ((1 + w) * R + (q - 1)))⁻¹ ^ (d - 1) := by rw [inv_pow]
      _ = (((1 + w) * R + (q - 1)) / (R + q + w - 1)) ^ (d - 1) := by rw [inv_div]

theorem bethe_numerator_at_fixed_point (d : ℕ) (hd : 1 ≤ d) {q w z r : ℝ}
    (hfp : z * B q w r ^ (d - 1) = r * A q w r ^ (d - 1)) :
    A q w r ^ d + (q - 1) * z * B q w r ^ d = A q w r ^ (d - 1) * J q w r := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hfp ⊢
  calc
    A q w r ^ (k + 1) + (q - 1) * z * B q w r ^ (k + 1)
        = A q w r ^ k * A q w r + (q - 1) * (z * B q w r ^ k) * B q w r := by ring
    _ = A q w r ^ k * A q w r + (q - 1) * (r * A q w r ^ k) * B q w r := by rw [hfp]
    _ = A q w r ^ k * J q w r := by unfold J; ring

/-- Exact identity for the `w → 0` rewrite in `signed.md` §7. -/
theorem bethe_line_at_one_rewrite (d : ℕ) (hd : 1 ≤ d) {q w u : ℝ}
    (hA : 0 < A q w (u ^ (d - 1))) (hw : 0 < w)
    (hcu : 0 < 1 + (q - 1) * u ^ d)
    (hBu : B q w (u ^ (d - 1)) = u * A q w (u ^ (d - 1))) :
    betheF d q w (u ^ (d - 1)) / w =
      (A q w (u ^ (d - 1)) / w) ^ ((d : ℝ) / 2) *
        ((1 + (q - 1) * u ^ d) / w) ^ (1 - (d : ℝ) / 2) := by
  set r := u ^ (d - 1)
  have hru : r * u = u ^ d := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    simp [r, pow_succ]
  have hJ : J q w r = A q w r * (1 + (q - 1) * u ^ d) := by
    unfold J
    rw [hBu]
    calc
      A q w r + (q - 1) * r * (u * A q w r)
          = A q w r * (1 + (q - 1) * (r * u)) := by ring
      _ = A q w r * (1 + (q - 1) * u ^ d) := by rw [hru]
  have hnum : A q w r ^ d + (q - 1) * B q w r ^ d = A q w r ^ d * (1 + (q - 1) * u ^ d) := by
    rw [hBu, mul_pow]
    ring
  unfold betheF
  rw [hJ, hnum, Real.mul_rpow (le_of_lt hA) (le_of_lt hcu),
    Real.div_rpow (le_of_lt hA) (le_of_lt hw),
    Real.div_rpow (le_of_lt hcu) (le_of_lt hw)]
  have hAd : A q w r ^ d = A q w r ^ ((d : ℝ) / 2) * A q w r ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add hA, add_halves, Real.rpow_natCast]
  have hcu1 : (1 + (q - 1) * u ^ d) ^ (1 - (d : ℝ) / 2) =
      (1 + (q - 1) * u ^ d) / (1 + (q - 1) * u ^ d) ^ ((d : ℝ) / 2) := by
    rw [Real.rpow_sub hcu, Real.rpow_one]
  have hw1 : w ^ (1 - (d : ℝ) / 2) = w / w ^ ((d : ℝ) / 2) := by
    rw [Real.rpow_sub hw, Real.rpow_one]
  rw [hAd, hcu1, hw1]
  have hApow : A q w r ^ ((d : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hA _)
  have hcupow : (1 + (q - 1) * u ^ d) ^ ((d : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hcu _)
  have hwpow : w ^ ((d : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hw _)
  have hwne : w ≠ 0 := ne_of_gt hw
  field_simp [hApow, hcupow, hwpow, hwne]

theorem hasDerivAt_A (q w t : ℝ) : HasDerivAt (A q w) (q - 1) t := by
  unfold A
  simpa using ((hasDerivAt_id t).const_mul (q - 1)).const_add (1 + w)

theorem hasDerivAt_B (q w t : ℝ) : HasDerivAt (B q w) (w + (q - 1)) t := by
  unfold B
  simpa using ((hasDerivAt_id t).const_mul (w + (q - 1))).const_add 1

theorem hasDerivAt_J (q w t : ℝ) : HasDerivAt (J q w) (2 * (q - 1) * B q w t) t := by
  have h1 : HasDerivAt (fun s => A q w s + (q - 1) * s * B q w s)
      ((q - 1) + ((q - 1) * B q w t + (q - 1) * t * (w + (q - 1)))) t := by
    refine (hasDerivAt_A q w t).add ?_
    have hm : HasDerivAt (fun s => (q - 1) * s) (q - 1) t := by
      simpa using (hasDerivAt_id t).const_mul (q - 1)
    exact hm.mul (hasDerivAt_B q w t)
  exact h1.congr_deriv (by unfold B; ring)

/-- Exact derivative formula (`limit.md` eq. (3)). -/
theorem hasDerivAt_betheF (d : ℕ) (hd : 1 ≤ d) {q w t : ℝ} (hJ : 0 < J q w t) :
    HasDerivAt (betheF d q w)
      ((d : ℝ) * (q - 1) * w * (q + w) * (B q w t ^ (d - 1) - t * A q w t ^ (d - 1)) /
        (J q w t) ^ ((d : ℝ) / 2 + 1)) t := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hnum : HasDerivAt (fun s => A q w s ^ (k + 1) + (q - 1) * B q w s ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * A q w t ^ k * (q - 1) +
        (q - 1) * (((k + 1 : ℕ) : ℝ) * B q w t ^ k * (w + (q - 1)))) t := by
    refine ((hasDerivAt_A q w t).pow (k + 1)).add ?_
    exact ((hasDerivAt_B q w t).pow (k + 1)).const_mul (q - 1)
  have hden : HasDerivAt (fun s => (J q w s) ^ (((k + 1 : ℕ) : ℝ) / 2))
      (2 * (q - 1) * B q w t * (((k + 1 : ℕ) : ℝ) / 2) *
        (J q w t) ^ ((((k + 1 : ℕ) : ℝ) / 2) - 1)) t :=
    (hasDerivAt_J q w t).rpow_const (Or.inl (ne_of_gt hJ))
  have hJpow_ne : (J q w t) ^ (((k + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hJ _)
  have hdiv := hnum.div hden hJpow_ne
  refine hdiv.congr_deriv ?_
  have hJpow_mul :
      (J q w t) ^ (((k + 1 : ℕ) : ℝ) / 2) * (J q w t) ^ (((k + 1 : ℕ) : ℝ) / 2) =
        (J q w t) ^ (((k + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_add hJ, add_halves]
  have hJpow_sub :
      (J q w t) ^ ((((k + 1 : ℕ) : ℝ) / 2) - 1) =
        (J q w t) ^ (((k + 1 : ℕ) : ℝ) / 2) / J q w t := by
    rw [Real.rpow_sub hJ, Real.rpow_one]
  have hJpow_add :
      (J q w t) ^ ((((k + 1 : ℕ) : ℝ) / 2) + 1) =
        (J q w t) ^ (((k + 1 : ℕ) : ℝ) / 2) * J q w t := by
    rw [Real.rpow_add hJ, Real.rpow_one]
  rw [hJpow_sub, hJpow_add]
  have hJne : J q w t ≠ 0 := ne_of_gt hJ
  simp only [Nat.add_sub_cancel]
  field_simp [hJpow_ne, hJne]
  unfold J A B
  ring

/-! ## 2. Disproof of the published angular formula on `[0, π/2]` and corrected interval -/

/-- Exact evaluation of `Φ(π/2)` at the counterexample `d = 4, q = 17/16, w = 1` (`limit.md`). -/
theorem angular_counterexample_value :
    Phi 4 (17 / 16 : ℝ) 1 (Real.pi / 2) = 4097 / 289 := by
  unfold Phi
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp only [mul_zero, zero_add, zero_sub, mul_one]
  have h1 : (17 / 16 - 1 : ℝ) / (17 / 16) = 1 / 17 := by norm_num
  have h2 : (1 : ℝ) / (17 / 16 * (17 / 16 - 1)) = 256 / 17 := by norm_num
  rw [h1, h2]
  have hs1 : Real.sqrt (1 / 17 : ℝ) ^ 4 = (1 / 17 : ℝ) ^ 2 := by
    calc
      Real.sqrt (1 / 17 : ℝ) ^ 4 = (Real.sqrt (1 / 17 : ℝ) ^ 2) ^ 2 := by ring
      _ = (1 / 17 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
  have hs2 : (-Real.sqrt (256 / 17 : ℝ)) ^ 4 = (256 / 17 : ℝ) ^ 2 := by
    calc
      (-Real.sqrt (256 / 17 : ℝ)) ^ 4 = (Real.sqrt (256 / 17 : ℝ) ^ 2) ^ 2 := by ring
      _ = (256 / 17 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
  rw [hs1, hs2]
  norm_num

theorem angular_counterexample_exceeds_bound :
    (17 / 4 : ℝ) < Phi 4 (17 / 16 : ℝ) 1 (Real.pi / 2) := by
  rw [angular_counterexample_value]
  norm_num

/-- Corrected angular reparametrization satisfies `cos² θ + sin² θ = 1` (`limit.md` eq. (4)). -/
theorem angular_reparametrization_sq_sum {q w t : ℝ} (hq : 0 < q) (hw : 0 < w)
    (hc : 0 < q - 1) (hJ : 0 < J q w t) :
    (Real.sqrt ((q + w) / q) * (1 + (q - 1) * t) / Real.sqrt (J q w t)) ^ 2 +
      (Real.sqrt (w * (q - 1) / q) * (1 - t) / Real.sqrt (J q w t)) ^ 2 = 1 := by
  have hqw : 0 ≤ (q + w) / q := by positivity
  have hwc : 0 ≤ w * (q - 1) / q := by positivity
  rw [div_pow, div_pow, mul_pow, mul_pow,
    Real.sq_sqrt hqw, Real.sq_sqrt hwc, Real.sq_sqrt (le_of_lt hJ)]
  have hJne : J q w t ≠ 0 := ne_of_gt hJ
  have hqne : q ≠ 0 := ne_of_gt hq
  field_simp [hJne, hqne]
  rw [J_eq_quad]
  ring

/-- Corrected angular reparametrization reproduces `betheF` identically (`limit.md` eq. (4)). -/
theorem angular_reparametrization_eq_betheF (d : ℕ) {q w t θ : ℝ}
    (hq : 0 < q) (hw : 0 < w) (hc : 0 < q - 1) (hJ : 0 < J q w t)
    (hcos : Real.cos θ = Real.sqrt ((q + w) / q) * (1 + (q - 1) * t) / Real.sqrt (J q w t))
    (hsin : Real.sin θ = Real.sqrt (w * (q - 1) / q) * (1 - t) / Real.sqrt (J q w t)) :
    Phi d q w θ = betheF d q w t := by
  unfold Phi betheF
  rw [hcos, hsin]
  have hqne : q ≠ 0 := ne_of_gt hq
  have hcne : q - 1 ≠ 0 := ne_of_gt hc
  have hsqrtJne : Real.sqrt (J q w t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hJ)
  have hrew : 1 + w / q = (q + w) / q := by field_simp [hqne]
  have hbase1 :
      Real.sqrt (1 + w / q) *
          (Real.sqrt ((q + w) / q) * (1 + (q - 1) * t) / Real.sqrt (J q w t)) +
        Real.sqrt ((q - 1) * w / q) *
          (Real.sqrt (w * (q - 1) / q) * (1 - t) / Real.sqrt (J q w t)) =
      A q w t / Real.sqrt (J q w t) := by
    rw [hrew]
    have hmul : (q - 1) * w / q = w * (q - 1) / q := by ring
    rw [hmul]
    have hs1 : Real.sqrt ((q + w) / q) * Real.sqrt ((q + w) / q) = (q + w) / q :=
      Real.mul_self_sqrt (by positivity)
    have hs2 : Real.sqrt (w * (q - 1) / q) * Real.sqrt (w * (q - 1) / q) = w * (q - 1) / q :=
      Real.mul_self_sqrt (by positivity)
    calc
      Real.sqrt ((q + w) / q) *
            (Real.sqrt ((q + w) / q) * (1 + (q - 1) * t) / Real.sqrt (J q w t)) +
          Real.sqrt (w * (q - 1) / q) *
            (Real.sqrt (w * (q - 1) / q) * (1 - t) / Real.sqrt (J q w t))
          = ((Real.sqrt ((q + w) / q) * Real.sqrt ((q + w) / q)) * (1 + (q - 1) * t) +
              (Real.sqrt (w * (q - 1) / q) * Real.sqrt (w * (q - 1) / q)) * (1 - t)) /
            Real.sqrt (J q w t) := by ring
      _ = (((q + w) / q) * (1 + (q - 1) * t) + (w * (q - 1) / q) * (1 - t)) /
            Real.sqrt (J q w t) := by rw [hs1, hs2]
      _ = A q w t / Real.sqrt (J q w t) := by
            unfold A; field_simp [hqne, hsqrtJne]; ring
  have hbase2 :
      Real.sqrt (1 + w / q) *
          (Real.sqrt ((q + w) / q) * (1 + (q - 1) * t) / Real.sqrt (J q w t)) -
        Real.sqrt (w / (q * (q - 1))) *
          (Real.sqrt (w * (q - 1) / q) * (1 - t) / Real.sqrt (J q w t)) =
      B q w t / Real.sqrt (J q w t) := by
    rw [hrew]
    have hs1 : Real.sqrt ((q + w) / q) * Real.sqrt ((q + w) / q) = (q + w) / q :=
      Real.mul_self_sqrt (by positivity)
    have hs2 : Real.sqrt (w / (q * (q - 1))) * Real.sqrt (w * (q - 1) / q) = w / q := by
      rw [← Real.sqrt_mul (by positivity)]
      have hprod : w / (q * (q - 1)) * (w * (q - 1) / q) = (w / q) ^ 2 := by
        field_simp [hqne, hcne]
      rw [hprod, Real.sqrt_sq (by positivity)]
    calc
      Real.sqrt ((q + w) / q) *
            (Real.sqrt ((q + w) / q) * (1 + (q - 1) * t) / Real.sqrt (J q w t)) -
          Real.sqrt (w / (q * (q - 1))) *
            (Real.sqrt (w * (q - 1) / q) * (1 - t) / Real.sqrt (J q w t))
          = ((Real.sqrt ((q + w) / q) * Real.sqrt ((q + w) / q)) * (1 + (q - 1) * t) -
              (Real.sqrt (w / (q * (q - 1))) * Real.sqrt (w * (q - 1) / q)) * (1 - t)) /
            Real.sqrt (J q w t) := by ring
      _ = (((q + w) / q) * (1 + (q - 1) * t) - (w / q) * (1 - t)) /
            Real.sqrt (J q w t) := by rw [hs1, hs2]
      _ = B q w t / Real.sqrt (J q w t) := by
            unfold B; field_simp [hqne, hsqrtJne]; ring
  rw [hbase1, hbase2, div_pow, div_pow]
  have hsqrtpow : Real.sqrt (J q w t) ^ d = (J q w t) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hJ)]
    ring_nf
  rw [hsqrtpow]
  ring

/-! ## 3. Finite-graph Tutte polynomial, random-cluster conversion, and bridge obstruction -/

local instance componentFintype {V : Type*} [Finite V] (G : SimpleGraph V) :
    Fintype G.ConnectedComponent := Fintype.ofFinite _

/-- Number of connected components of the spanning subgraph with edge set `A`. -/
def numComponents (V : Type*) [Fintype V] (A : Finset (Sym2 V)) : ℕ :=
  Fintype.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent

/-- Random-cluster partition function `Z_G(q, w) = ∑_{A ⊆ E} q^{k(A)} w^{|A|}`. -/
def randomCluster {V : Type*} [Fintype V] (G : SimpleGraph V) (q w : ℝ) : ℝ :=
  ∑ A ∈ G.edgeFinset.powerset, q ^ numComponents V A * w ^ A.card

/-- Tutte polynomial `T_G(x, y) = ∑_{A ⊆ E} (x - 1)^{k(A) - k(E)} (y - 1)^{|A| + k(A) - |V|}`. -/
def tuttePoly {V : Type*} [Fintype V] (G : SimpleGraph V) (x y : ℝ) : ℝ :=
  ∑ A ∈ G.edgeFinset.powerset,
    (x - 1) ^ (numComponents V A - numComponents V G.edgeFinset) *
      (y - 1) ^ (A.card + numComponents V A - Fintype.card V)

lemma numComponents_le_card (V : Type*) [Fintype V] (A : Finset (Sym2 V)) :
    numComponents V A ≤ Fintype.card V := by
  unfold numComponents
  refine Fintype.card_le_of_surjective
    (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).connectedComponentMk ?_
  intro c
  exact c.exists_rep

lemma numComponents_empty (V : Type*) [Fintype V] :
    numComponents V (∅ : Finset (Sym2 V)) = Fintype.card V := by
  unfold numComponents
  have hbot : SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 V)) : Set (Sym2 V)) = ⊥ := by
    ext u v
    simp [SimpleGraph.fromEdgeSet]
  rw [hbot]
  symm
  refine Fintype.card_congr
    (Equiv.ofBijective (⊥ : SimpleGraph V).connectedComponentMk ⟨?_, ?_⟩)
  · intro u v h
    have hr : (⊥ : SimpleGraph V).Reachable u v :=
      SimpleGraph.ConnectedComponent.exact h
    obtain ⟨p⟩ := hr
    cases p with
    | nil => rfl
    | cons hadj _ => exact False.elim hadj
  · intro c
    exact c.exists_rep

lemma numComponents_le_of_subset {V : Type*} [Fintype V] {A B : Finset (Sym2 V)}
    (hAB : A ⊆ B) : numComponents V B ≤ numComponents V A := by
  unfold numComponents
  have hle : SimpleGraph.fromEdgeSet (A : Set (Sym2 V)) ≤
      SimpleGraph.fromEdgeSet (B : Set (Sym2 V)) := by
    intro u v h
    exact ⟨hAB h.1, h.2⟩
  refine Fintype.card_le_of_surjective
    (SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)) ?_
  intro c
  obtain ⟨v, rfl⟩ := c.exists_rep
  exact ⟨(SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).connectedComponentMk v, rfl⟩

lemma walk_insert_edge_dichotomy {V : Type*} {A : Finset (Sym2 V)} {u v x y : V}
    (p : (SimpleGraph.fromEdgeSet ((insert s(u, v) A : Finset (Sym2 V)) : Set (Sym2 V))).Walk x y) :
    (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).Reachable x y ∨
      (((SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).Reachable x u ∨
          (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).Reachable x v) ∧
        ((SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).Reachable y u ∨
          (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).Reachable y v)) := by
  set H := SimpleGraph.fromEdgeSet (A : Set (Sym2 V))
  induction p with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons a b c hadj p' ih =>
    have hcase : H.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
      rcases hadj with ⟨hmem, hne⟩
      simp only [Finset.coe_insert] at hmem
      rcases hmem with heq | hA
      · rw [Sym2.eq_iff] at heq
        exact Or.inr heq
      · exact Or.inl ⟨hA, hne⟩
    rcases hcase with hHA | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases ih with hbc | ⟨hbuv, hcuv⟩
      · exact Or.inl (hHA.reachable.trans hbc)
      · refine Or.inr ⟨?_, hcuv⟩
        rcases hbuv with hbu | hbv
        · exact Or.inl (hHA.reachable.trans hbu)
        · exact Or.inr (hHA.reachable.trans hbv)
    · refine Or.inr ⟨Or.inl (SimpleGraph.Reachable.refl _), ?_⟩
      rcases ih with hvc | ⟨_, hcuv⟩
      · exact Or.inr hvc.symm
      · exact hcuv
    · refine Or.inr ⟨Or.inr (SimpleGraph.Reachable.refl _), ?_⟩
      rcases ih with huc | ⟨_, hcuv⟩
      · exact Or.inl huc.symm
      · exact hcuv

lemma numComponents_le_insert_succ {V : Type*} [Fintype V] (A : Finset (Sym2 V)) (e : Sym2 V) :
    numComponents V A ≤ numComponents V (insert e A) + 1 := by
  induction e using Sym2.ind with
  | _ u v =>
    set H := SimpleGraph.fromEdgeSet (A : Set (Sym2 V))
    set H' := SimpleGraph.fromEdgeSet ((insert s(u, v) A : Finset (Sym2 V)) : Set (Sym2 V))
    have hle : H ≤ H' := by
      intro x y h
      exact ⟨Finset.mem_insert_of_mem h.1, h.2⟩
    let φ : H.ConnectedComponent → H'.ConnectedComponent :=
      SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
    let f : H.ConnectedComponent → H'.ConnectedComponent ⊕ Unit :=
      fun c => if c = H.connectedComponentMk u then Sum.inr () else Sum.inl (φ c)
    have hf : Function.Injective f := by
      intro c₁ c₂ heq
      by_cases h1 : c₁ = H.connectedComponentMk u <;> by_cases h2 : c₂ = H.connectedComponentMk u
      · exact h1.trans h2.symm
      · simp [f, h1, h2] at heq
      · simp [f, h1, h2] at heq
      · simp only [f, h1, h2, ↓reduceIte, Sum.inl.injEq] at heq
        obtain ⟨x₁, rfl⟩ := c₁.exists_rep
        obtain ⟨x₂, rfl⟩ := c₂.exists_rep
        have hreach' : H'.Reachable x₁ x₂ := SimpleGraph.ConnectedComponent.exact heq
        obtain ⟨p⟩ := hreach'
        rcases walk_insert_edge_dichotomy p with hreach | ⟨hx1, hx2⟩
        · exact SimpleGraph.ConnectedComponent.sound hreach
        · have hx1v : H.Reachable x₁ v := by
            rcases hx1 with hxu | hxv
            · exact False.elim (h1 (SimpleGraph.ConnectedComponent.sound hxu))
            · exact hxv
          have hx2v : H.Reachable x₂ v := by
            rcases hx2 with hxu | hxv
            · exact False.elim (h2 (SimpleGraph.ConnectedComponent.sound hxu))
            · exact hxv
          exact SimpleGraph.ConnectedComponent.sound (hx1v.trans hx2v.symm)
    have hcard := Fintype.card_le_of_injective f hf
    simpa only [numComponents, Fintype.card_sum, Fintype.card_unit] using hcard

lemma card_le_card_add_numComponents {V : Type*} [Fintype V] (A : Finset (Sym2 V)) :
    Fintype.card V ≤ A.card + numComponents V A := by
  induction A using Finset.induction_on with
  | empty =>
    simp [numComponents_empty]
  | @insert e A he ih =>
    rw [Finset.card_insert_of_notMem he]
    have hstep := numComponents_le_insert_succ A e
    omega

/-- Exact Tutte–random-cluster conversion identity (`tutte.md`). -/
theorem tutte_mul_eq_randomCluster {V : Type*} [Fintype V] (G : SimpleGraph V) (x w : ℝ) :
    (x - 1) ^ numComponents V G.edgeFinset * w ^ Fintype.card V * tuttePoly G x (1 + w) =
      randomCluster G ((x - 1) * w) w := by
  unfold tuttePoly randomCluster
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro A hA
  have hsub : A ⊆ G.edgeFinset := Finset.mem_powerset.mp hA
  have hk : numComponents V G.edgeFinset ≤ numComponents V A := numComponents_le_of_subset hsub
  have hn : Fintype.card V ≤ A.card + numComponents V A := card_le_card_add_numComponents A
  have h1 : 1 + w - 1 = w := by ring
  rw [h1]
  calc
    (x - 1) ^ numComponents V G.edgeFinset * w ^ Fintype.card V *
        ((x - 1) ^ (numComponents V A - numComponents V G.edgeFinset) *
          w ^ (A.card + numComponents V A - Fintype.card V))
        = ((x - 1) ^ numComponents V G.edgeFinset *
            (x - 1) ^ (numComponents V A - numComponents V G.edgeFinset)) *
          (w ^ Fintype.card V * w ^ (A.card + numComponents V A - Fintype.card V)) := by ring
    _ = (x - 1) ^ (numComponents V G.edgeFinset +
            (numComponents V A - numComponents V G.edgeFinset)) *
          w ^ (Fintype.card V + (A.card + numComponents V A - Fintype.card V)) := by
            rw [← pow_add, ← pow_add]
    _ = (x - 1) ^ numComponents V A * w ^ (A.card + numComponents V A) := by
            rw [Nat.add_sub_of_le hk, Nat.add_sub_of_le hn]
    _ = ((x - 1) * w) ^ numComponents V A * w ^ A.card := by
            rw [pow_add, mul_pow]; ring

/-- Universal upper bound `Z_G(q, 1) ≤ (4q)^n` for any finite simple 4-regular graph (`limit.md`). -/
theorem randomCluster_four_regular_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hreg : G.IsRegularOfDegree 4) {q : ℝ} (hq : 1 ≤ q) :
    randomCluster G q 1 ≤ (4 * q) ^ Fintype.card V := by
  have hdeg : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, G.degree v = 4 * Fintype.card V := by
    calc
      ∑ v : V, G.degree v = ∑ _v : V, 4 := Finset.sum_congr rfl (fun v _ => hreg v)
      _ = Fintype.card V * 4 := by simp
      _ = 4 * Fintype.card V := by ring
  have hedges : G.edgeFinset.card = 2 * Fintype.card V := by omega
  unfold randomCluster
  calc
    ∑ A ∈ G.edgeFinset.powerset, q ^ numComponents V A * 1 ^ A.card
        ≤ ∑ _A ∈ G.edgeFinset.powerset, q ^ Fintype.card V := by
          refine Finset.sum_le_sum ?_
          intro A _
          rw [one_pow, mul_one]
          exact pow_le_pow_right₀ hq (numComponents_le_card V A)
    _ = (G.edgeFinset.powerset.card : ℝ) * q ^ Fintype.card V := by simp
    _ = (2 ^ G.edgeFinset.card : ℝ) * q ^ Fintype.card V := by
          rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    _ = (4 * q) ^ Fintype.card V := by
          rw [hedges, mul_pow, pow_mul]
          norm_num

/-- For every nonempty 4-regular graph `G`, `Z_G(17/16, 1)^(1/n) ≤ 17/4 < Φ(π/2)` (`limit.md`). -/
theorem randomCluster_four_regular_rpow_lt_angular {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hreg : G.IsRegularOfDegree 4) :
    (randomCluster G (17 / 16 : ℝ) 1) ^ (1 / (Fintype.card V : ℝ)) <
      Phi 4 (17 / 16 : ℝ) 1 (Real.pi / 2) := by
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnonneg : 0 ≤ randomCluster G (17 / 16 : ℝ) 1 := by
    unfold randomCluster
    refine Finset.sum_nonneg ?_
    intro A _
    positivity
  have hle : randomCluster G (17 / 16 : ℝ) 1 ≤ (17 / 4 : ℝ) ^ Fintype.card V := by
    have h := randomCluster_four_regular_le G hreg (q := 17 / 16) (by norm_num)
    have h4 : (4 : ℝ) * (17 / 16) = 17 / 4 := by norm_num
    rwa [h4] at h
  have hrpow : (randomCluster G (17 / 16 : ℝ) 1) ^ (1 / (Fintype.card V : ℝ)) ≤ 17 / 4 := by
    calc
      (randomCluster G (17 / 16 : ℝ) 1) ^ (1 / (Fintype.card V : ℝ))
          ≤ ((17 / 4 : ℝ) ^ Fintype.card V) ^ (1 / (Fintype.card V : ℝ)) :=
            Real.rpow_le_rpow hnonneg hle (by positivity)
      _ = ((17 / 4 : ℝ) ^ (Fintype.card V : ℝ)) ^ (1 / (Fintype.card V : ℝ)) := by
            rw [Real.rpow_natCast]
      _ = (17 / 4 : ℝ) ^ ((Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ))) := by
            rw [← Real.rpow_mul (by norm_num)]
      _ = 17 / 4 := by
            rw [mul_one_div_cancel (ne_of_gt hn), Real.rpow_one]
  exact lt_of_le_of_lt hrpow angular_counterexample_exceeds_bound

lemma numComponents_of_bridge {V : Type*} [Fintype V] {G : SimpleGraph V} {e : Sym2 V}
    (he : G.IsBridge e) {A : Finset (Sym2 V)} (hA : A ⊆ G.edgeFinset.erase e) :
    numComponents V A = numComponents V (insert e A) + 1 := by
  induction e using Sym2.ind with
  | _ u v =>
    have hbridge : ¬ (G.deleteEdges {s(u, v)}).Reachable u v :=
      SimpleGraph.isBridge_iff.mp he
    set H := SimpleGraph.fromEdgeSet (A : Set (Sym2 V))
    set H' := SimpleGraph.fromEdgeSet ((insert s(u, v) A : Finset (Sym2 V)) : Set (Sym2 V))
    have hH_le : H ≤ G.deleteEdges {s(u, v)} := by
      intro x y h
      have hmem : s(x, y) ∈ G.edgeFinset.erase s(u, v) := hA h.1
      rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem
      exact ⟨hmem.2, fun hxy => (hmem.1 hxy.1).elim⟩
    have hnotreach : ¬ H.Reachable u v := fun hr =>
      hbridge (hr.mono hH_le)
    have hle : H ≤ H' := fun x y h => ⟨Finset.mem_insert_of_mem h.1, h.2⟩
    let φ : H.ConnectedComponent → H'.ConnectedComponent :=
      SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
    let f : H.ConnectedComponent → H'.ConnectedComponent ⊕ Unit :=
      fun c => if c = H.connectedComponentMk u then Sum.inr () else Sum.inl (φ c)
    have hbij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro c₁ c₂ heq
        by_cases h1 : c₁ = H.connectedComponentMk u <;> by_cases h2 : c₂ = H.connectedComponentMk u
        · exact h1.trans h2.symm
        · simp [f, h1, h2] at heq
        · simp [f, h1, h2] at heq
        · simp only [f, h1, h2, ↓reduceIte, Sum.inl.injEq] at heq
          obtain ⟨x₁, rfl⟩ := c₁.exists_rep
          obtain ⟨x₂, rfl⟩ := c₂.exists_rep
          obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact heq
          rcases walk_insert_edge_dichotomy p with hreach | ⟨hx1, hx2⟩
          · exact SimpleGraph.ConnectedComponent.sound hreach
          · have hx1v : H.Reachable x₁ v := by
              rcases hx1 with hxu | hxv
              · exact False.elim (h1 (SimpleGraph.ConnectedComponent.sound hxu))
              · exact hxv
            have hx2v : H.Reachable x₂ v := by
              rcases hx2 with hxu | hxv
              · exact False.elim (h2 (SimpleGraph.ConnectedComponent.sound hxu))
              · exact hxv
            exact SimpleGraph.ConnectedComponent.sound (hx1v.trans hx2v.symm)
      · intro y
        rcases y with d | ⟨⟩
        · obtain ⟨x, rfl⟩ := d.exists_rep
          by_cases hxu : H.connectedComponentMk x = H.connectedComponentMk u
          · refine ⟨H.connectedComponentMk v, ?_⟩
            have hvu : H.connectedComponentMk v ≠ H.connectedComponentMk u := fun h =>
              hnotreach (SimpleGraph.ConnectedComponent.exact h).symm
            simp only [f, hvu, ↓reduceIte]
            have huv' : H'.Adj u v := ⟨Finset.mem_insert_self _ _, fun h => hnotreach (h ▸ SimpleGraph.Reachable.refl _)⟩
            have hxu' : H'.connectedComponentMk x = H'.connectedComponentMk u :=
              SimpleGraph.ConnectedComponent.sound
                ((SimpleGraph.ConnectedComponent.exact hxu).mono hle)
            exact congrArg Sum.inl ((SimpleGraph.ConnectedComponent.sound huv'.reachable.symm).trans hxu'.symm)
          · exact ⟨H.connectedComponentMk x, by simp only [f, hxu, ↓reduceIte]; rfl⟩
        · exact ⟨H.connectedComponentMk u, by simp [f]⟩
    have hcard := Fintype.card_of_bijective hbij
    simpa only [numComponents, Fintype.card_sum, Fintype.card_unit] using hcard

/-- A single bridge forces `T_G(0, y) = 0` for all `y` (`README.md`, `signed.md` §9). -/
theorem tutte_at_x_zero_eq_zero_of_bridge {V : Type*} [Fintype V] {G : SimpleGraph V}
    {e : Sym2 V} (hemem : e ∈ G.edgeFinset) (he : G.IsBridge e) (y : ℝ) :
    tuttePoly G 0 y = 0 := by
  have hsplit : G.edgeFinset.powerset =
      (G.edgeFinset.erase e).powerset ∪
        ((G.edgeFinset.erase e).powerset.image (insert e)) := by
    ext A
    simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hA
      by_cases heA : e ∈ A
      · right
        refine ⟨A.erase e, Finset.erase_subset_erase e hA, Finset.insert_erase heA⟩
      · left
        exact Finset.subset_erase.mpr ⟨hA, heA⟩
    · rintro (hA | ⟨B, hB, rfl⟩)
      · exact hA.trans (Finset.erase_subset e G.edgeFinset)
      · exact Finset.insert_subset hemem (hB.trans (Finset.erase_subset e G.edgeFinset))
  have hdisj : Disjoint (G.edgeFinset.erase e).powerset
      ((G.edgeFinset.erase e).powerset.image (insert e)) := by
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    rw [Finset.mem_powerset] at hA1
    rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
    exact (Finset.notMem_erase e G.edgeFinset) (hA1 (Finset.mem_insert_self e B))
  have hinj : Set.InjOn (insert e) ((G.edgeFinset.erase e).powerset : Set (Finset (Sym2 V))) := by
    intro B₁ hB₁ B₂ hB₂ heq
    have h1 : e ∉ B₁ := fun h =>
      (Finset.notMem_erase e G.edgeFinset) ((Finset.mem_powerset.mp hB₁) h)
    have h2 : e ∉ B₂ := fun h =>
      (Finset.notMem_erase e G.edgeFinset) ((Finset.mem_powerset.mp hB₂) h)
    have := congrArg (fun s => s.erase e) heq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  unfold tuttePoly
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero ?_
  intro A hA
  have hsub : A ⊆ G.edgeFinset.erase e := Finset.mem_powerset.mp hA
  have heA : e ∉ A := fun h => (Finset.notMem_erase e G.edgeFinset) (hsub h)
  have hk_eq : numComponents V A = numComponents V (insert e A) + 1 :=
    numComponents_of_bridge he hsub
  have hins_sub : insert e A ⊆ G.edgeFinset :=
    Finset.insert_subset hemem (hsub.trans (Finset.erase_subset e G.edgeFinset))
  have hk_le : numComponents V G.edgeFinset ≤ numComponents V (insert e A) :=
    numComponents_le_of_subset hins_sub
  have hcard_eq : (insert e A).card + numComponents V (insert e A) = A.card + numComponents V A := by
    rw [Finset.card_insert_of_notMem heA, hk_eq]
    omega
  have hsub_eq : numComponents V A - numComponents V G.edgeFinset =
      (numComponents V (insert e A) - numComponents V G.edgeFinset) + 1 := by
    omega
  rw [hcard_eq, hsub_eq, zero_sub, pow_succ]
  ring

/-- At the origin, `T_G(0, 0) = 0` whenever `G` has at least one edge (`signed.md` §9). -/
theorem tutte_at_origin_eq_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hE : G.edgeFinset.Nonempty) :
    tuttePoly G 0 0 = 0 := by
  obtain ⟨e, hemem⟩ := hE
  have hsplit : G.edgeFinset.powerset =
      (G.edgeFinset.erase e).powerset ∪
        ((G.edgeFinset.erase e).powerset.image (insert e)) := by
    ext A
    simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hA
      by_cases heA : e ∈ A
      · right
        exact ⟨A.erase e, Finset.erase_subset_erase e hA, Finset.insert_erase heA⟩
      · left
        exact Finset.subset_erase.mpr ⟨hA, heA⟩
    · rintro (hA | ⟨B, hB, rfl⟩)
      · exact hA.trans (Finset.erase_subset e G.edgeFinset)
      · exact Finset.insert_subset hemem (hB.trans (Finset.erase_subset e G.edgeFinset))
  have hdisj : Disjoint (G.edgeFinset.erase e).powerset
      ((G.edgeFinset.erase e).powerset.image (insert e)) := by
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    rw [Finset.mem_powerset] at hA1
    rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
    exact (Finset.notMem_erase e G.edgeFinset) (hA1 (Finset.mem_insert_self e B))
  have hinj : Set.InjOn (insert e) ((G.edgeFinset.erase e).powerset : Set (Finset (Sym2 V))) := by
    intro B₁ hB₁ B₂ hB₂ heq
    have h1 : e ∉ B₁ := fun h =>
      (Finset.notMem_erase e G.edgeFinset) ((Finset.mem_powerset.mp hB₁) h)
    have h2 : e ∉ B₂ := fun h =>
      (Finset.notMem_erase e G.edgeFinset) ((Finset.mem_powerset.mp hB₂) h)
    have := congrArg (fun s => s.erase e) heq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  unfold tuttePoly
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero ?_
  intro A hA
  have hsub : A ⊆ G.edgeFinset.erase e := Finset.mem_powerset.mp hA
  have heA : e ∉ A := fun h => (Finset.notMem_erase e G.edgeFinset) (hsub h)
  have hA_sub : A ⊆ G.edgeFinset := hsub.trans (Finset.erase_subset e G.edgeFinset)
  have hins_sub : insert e A ⊆ G.edgeFinset := Finset.insert_subset hemem hA_sub
  have hkA : numComponents V G.edgeFinset ≤ numComponents V A := numComponents_le_of_subset hA_sub
  have hkI : numComponents V G.edgeFinset ≤ numComponents V (insert e A) :=
    numComponents_le_of_subset hins_sub
  have hnA : Fintype.card V ≤ A.card + numComponents V A := card_le_card_add_numComponents A
  have hnI : Fintype.card V ≤ (insert e A).card + numComponents V (insert e A) :=
    card_le_card_add_numComponents (insert e A)
  have hstep1 : numComponents V (insert e A) ≤ numComponents V A :=
    numComponents_le_of_subset (Finset.subset_insert e A)
  have hstep2 : numComponents V A ≤ numComponents V (insert e A) + 1 :=
    numComponents_le_insert_succ A e
  have hcard : (insert e A).card = A.card + 1 := Finset.card_insert_of_notMem heA
  rw [zero_sub, ← pow_add, ← pow_add]
  have hpar : (numComponents V A - numComponents V G.edgeFinset) +
      (A.card + numComponents V A - Fintype.card V) + 1 =
      (numComponents V (insert e A) - numComponents V G.edgeFinset) +
        ((insert e A).card + numComponents V (insert e A) - Fintype.card V) ∨
      (numComponents V A - numComponents V G.edgeFinset) +
        (A.card + numComponents V A - Fintype.card V) =
      (numComponents V (insert e A) - numComponents V G.edgeFinset) +
        ((insert e A).card + numComponents V (insert e A) - Fintype.card V) + 1 := by
    omega
  rcases hpar with h | h
  · rw [← h, pow_succ]; ring
  · rw [h, pow_succ]; ring

end

end RandomClusterRegular
