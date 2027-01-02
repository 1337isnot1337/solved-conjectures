import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Parseval bound for convolutions

`sum_sq_conv_le` bounds the squares of the values of a convolution `g * 1_P` by the supremum of
the exponential sums of `g`.
-/

namespace AckelsbergRichterStability

open Finset

theorem parseval {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M) (hζ1 : ‖ζ‖ = 1)
    (a : ℕ → ℂ) :
    ∑ j ∈ range M, ‖∑ k ∈ range M, a k * (ζ ^ j) ^ k‖ ^ 2 = M * ∑ k ∈ range M, ‖a k‖ ^ 2 := by
  have hz : ∀ k < M, ∀ l < M, ∑ j ∈ range M, (ζ ^ j) ^ k * starRingEnd ℂ ((ζ ^ j) ^ l)
      = if k = l then (M : ℂ) else 0 := by
    intro k hk l hl
    have h1 : ∀ j, (ζ ^ j) ^ k * starRingEnd ℂ ((ζ ^ j) ^ l)
        = (ζ ^ k * starRingEnd ℂ (ζ ^ l)) ^ j := by
      intro j
      simp only [map_pow, mul_pow, ← pow_mul, mul_comm]
    simp_rw [h1]
    have hn : ∀ l : ℕ, ζ ^ l * starRingEnd ℂ (ζ ^ l) = 1 := fun l => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hζ1]; simp
    split_ifs with h
    · subst h; rw [hn]; simp
    · have hne : ζ ^ k * starRingEnd ℂ (ζ ^ l) ≠ 1 := by
        intro h2
        apply h
        apply hζ.pow_inj hk hl
        have : ζ ^ k * (ζ ^ l * starRingEnd ℂ (ζ ^ l)) = ζ ^ l := by
          calc _ = ζ ^ l * (ζ ^ k * starRingEnd ℂ (ζ ^ l)) := by ring
            _ = ζ ^ l := by rw [h2, mul_one]
        rwa [hn, mul_one] at this
      rw [geom_sum_eq hne]
      have : (ζ ^ k * starRingEnd ℂ (ζ ^ l)) ^ M = 1 := by
        rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm k, mul_comm l, pow_mul, pow_mul,
          hζ.pow_eq_one]
        simp
      rw [this]; simp
  have h : ((∑ j ∈ range M, ‖∑ k ∈ range M, a k * (ζ ^ j) ^ k‖ ^ 2 : ℝ) : ℂ)
      = ((M * ∑ k ∈ range M, ‖a k‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have h1 : ∀ j, ((‖∑ k ∈ range M, a k * (ζ ^ j) ^ k‖ : ℂ)) ^ 2
        = ∑ k ∈ range M, ∑ l ∈ range M, a k * starRingEnd ℂ (a l) *
          ((ζ ^ j) ^ k * starRingEnd ℂ ((ζ ^ j) ^ l)) := by
      intro j
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
        sum_mul_sum]
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      rw [map_mul]; ring
    simp_rw [h1]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [sum_comm]
    have h2 : ∀ l ∈ range M, ∑ j ∈ range M, a k * starRingEnd ℂ (a l) *
        ((ζ ^ j) ^ k * starRingEnd ℂ ((ζ ^ j) ^ l))
        = if k = l then a k * starRingEnd ℂ (a l) * M else 0 := by
      intro l hl
      rw [← mul_sum, hz k (mem_range.1 hk) l (mem_range.1 hl)]
      split_ifs <;> simp
    rw [sum_congr rfl h2, sum_ite_eq, ite_eq_left hk, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  exact_mod_cast h

/-- The convolution of `g`, supported on `[0, H)`, with the indicator of `P`. -/
noncomputable def conv (g : ℕ → ℂ) (H : ℕ) (P : Finset ℕ) (k : ℕ) : ℂ :=
  ∑ b ∈ P, ∑ u ∈ range H, if u + b = k then g u else 0

theorem sum_conv (g : ℕ → ℂ) {H M : ℕ} {P : Finset ℕ} (hP : ∀ b ∈ P, b + H ≤ M) (z : ℂ) :
    ∑ k ∈ range M, conv g H P k * z ^ k = (∑ u ∈ range H, g u * z ^ u) * ∑ b ∈ P, z ^ b := by
  calc ∑ k ∈ range M, conv g H P k * z ^ k
      = ∑ k ∈ range M, ∑ b ∈ P, ∑ u ∈ range H, (if u + b = k then g u * z ^ k else 0) := by
        simp only [conv, sum_mul, ite_mul, zero_mul]
    _ = ∑ b ∈ P, ∑ u ∈ range H, ∑ k ∈ range M, (if u + b = k then g u * z ^ k else 0) := by
        rw [sum_comm]; exact sum_congr rfl fun b _ => sum_comm
    _ = ∑ b ∈ P, ∑ u ∈ range H, g u * z ^ (u + b) := by
        refine sum_congr rfl fun b hb => sum_congr rfl fun u hu => ?_
        have h1 : u + b ∈ range M :=
          mem_range.2 (by have := hP b hb; have := mem_range.1 hu; omega)
        rw [sum_ite_eq, ite_eq_left h1]
    _ = _ := by
        rw [sum_comm, sum_mul_sum]
        exact sum_congr rfl fun u _ => sum_congr rfl fun b _ => by rw [pow_add]; ring

theorem sum_sq_conv_le {g : ℕ → ℂ} {H M : ℕ} {P : Finset ℕ} (hH : 0 < H) (hM : 0 < M)
    (hP : ∀ b ∈ P, b + H ≤ M) {E : ℝ}
    (hg : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ u ∈ range H, g u * z ^ u‖ ≤ E) :
    ∑ k ∈ range M, ‖conv g H P k‖ ^ 2 ≤ E ^ 2 * #P := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ M := ⟨_, Complex.isPrimitiveRoot_exp M hM.ne'⟩
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hM.ne'
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := parseval hζ hζ1 (conv g H P)
  have h2 := parseval hζ hζ1 (fun k => if k ∈ P then 1 else 0)
  have h3 : ∀ z : ℂ, ∑ k ∈ range M, (if k ∈ P then (1 : ℂ) else 0) * z ^ k = ∑ b ∈ P, z ^ b := by
    intro z
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext b; simp only [mem_filter, mem_range]
    exact ⟨fun h => h.2, fun hb => ⟨by have := hP b hb; omega, hb⟩⟩
  have h4 : ∑ k ∈ range M, ‖(if k ∈ P then (1 : ℂ) else 0)‖ ^ 2 = #P := by
    have : ∀ k, ‖(if k ∈ P then (1 : ℂ) else 0)‖ ^ 2 = if k ∈ P then (1 : ℝ) else 0 := by
      intro k; split_ifs <;> simp
    simp_rw [this]
    rw [← sum_filter]
    have h5 : (range M).filter (· ∈ P) = P := by
      ext b; simp only [mem_filter, mem_range]
      exact ⟨fun h => h.2, fun hb => ⟨by have := hP b hb; omega, hb⟩⟩
    rw [h5]; simp
  rw [h4] at h2
  simp_rw [h3] at h2
  simp_rw [sum_conv g hP] at h1
  have h5 : ∑ j ∈ range M, ‖(∑ u ∈ range H, g u * (ζ ^ j) ^ u) * ∑ b ∈ P, (ζ ^ j) ^ b‖ ^ 2
      ≤ E ^ 2 * (M * #P) := by
    rw [← h2, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [norm_mul, mul_pow]
    have := hg (ζ ^ j) (by rw [norm_pow, hζ1, one_pow])
    gcongr
  rw [h1] at h5
  refine le_of_mul_le_mul_left ?_ hM'
  linarith

end AckelsbergRichterStability
