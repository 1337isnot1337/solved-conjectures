import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Chow–Yu in independent bases: the variance of a block (`LIMIT.md`, equation (3))

For a correlation function `r(h) = ∫ f(z) f(p^h z) dz` with `∑ h |r(h)| < ∞`, `LIMIT.md`
uses that the second moment of `m` consecutive terms of a stationary sequence equals
`m σ² + O(1)` with `σ² = r(0) + 2 ∑_{h ≥ 1} r(h)`, and deduces `σ² ≥ 0`.

* `blockSum r m = ∑_{i,j < m} r(|i - j|)`;
* `blockSum_eq`: `blockSum r m = m r(0) + 2 ∑_{1 ≤ h < m} (m - h) r(h)`;
* `abs_blockSum_sub_le`: `|blockSum r m - m σ²| ≤ 2 ∑_h h |r(h)|`, which is (3);
* `integral_sq_sum_eq_blockSum`: for random variables with `∫ φ_i φ_j = r(|i - j|)`, the
  second moment of `∑_{k<m} φ_k` is `blockSum r m`;
* `sigmaSq_nonneg`: if every `blockSum r m` is nonnegative (as it is, being a second moment)
  then `σ² ≥ 0` ("This also proves that the displayed variance is nonnegative").
-/

namespace ChowYuIndependentBases

open Filter Topology MeasureTheory

/-- `∑_{i,j < m} r(|i - j|)`. -/
def blockSum (r : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, r (Nat.dist i j)

/-- `σ² = r(0) + 2 ∑_{h ≥ 1} r(h)`. -/
noncomputable def sigmaSq (r : ℕ → ℝ) : ℝ := r 0 + 2 * ∑' h : ℕ, r (h + 1)

lemma blockSum_succ (r : ℕ → ℝ) (m : ℕ) :
    blockSum r (m + 1) = blockSum r m + 2 * ∑ h ∈ Finset.range m, r (h + 1) + r 0 := by
  unfold blockSum
  rw [Finset.sum_range_succ]
  simp only [Finset.sum_range_succ, Finset.sum_add_distrib, Nat.dist_self]
  have h1 : ∑ i ∈ Finset.range m, r (Nat.dist i m) = ∑ h ∈ Finset.range m, r (h + 1) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    congr 1
    simp only [Nat.dist]
    omega
  have h2 : ∑ j ∈ Finset.range m, r (Nat.dist m j) = ∑ h ∈ Finset.range m, r (h + 1) := by
    rw [← h1]; refine Finset.sum_congr rfl fun i _ => by rw [Nat.dist_comm]
  rw [h1, h2]
  ring

/-- The expansion by differences. -/
theorem blockSum_eq (r : ℕ → ℝ) (m : ℕ) :
    blockSum r m = m * r 0 + 2 * ∑ h ∈ Finset.range m, ((m : ℝ) - (h + 1)) * r (h + 1) := by
  induction m with
  | zero => simp [blockSum]
  | succ m ih =>
    rw [blockSum_succ, ih, Finset.sum_range_succ]
    have : ∑ h ∈ Finset.range m, (((m + 1 : ℕ) : ℝ) - (h + 1)) * r (h + 1) =
        ∑ h ∈ Finset.range m, ((m : ℝ) - (h + 1)) * r (h + 1) +
          ∑ h ∈ Finset.range m, r (h + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      push_cast; ring
    rw [this]
    push_cast
    ring

/-- Equation (3) of `LIMIT.md`: `|∑_{i,j<m} r(|i-j|) - m σ²| ≤ 2 ∑_h h |r(h)|`. -/
theorem abs_blockSum_sub_le (r : ℕ → ℝ) (hr : Summable fun h : ℕ => (h : ℝ) * |r h|) (m : ℕ) :
    |blockSum r m - m * sigmaSq r| ≤ 2 * ∑' h : ℕ, (h : ℝ) * |r h| := by
  set r' : ℕ → ℝ := fun h => r (h + 1) with hr'
  have hw : Summable fun h : ℕ => ((h : ℝ) + 1) * |r' h| := by
    have := (summable_nat_add_iff 1).mpr hr
    simpa [hr'] using this
  have habs : Summable fun h : ℕ => |r' h| :=
    hw.of_nonneg_of_le (fun h => abs_nonneg _) fun h => by
      have : (0 : ℝ) ≤ h := h.cast_nonneg
      nlinarith [abs_nonneg (r' h)]
  have hs : Summable r' := habs.of_abs
  have hT : ∑' h : ℕ, (h : ℝ) * |r h| = ∑' h : ℕ, ((h : ℝ) + 1) * |r' h| := by
    rw [hr.tsum_eq_zero_add]; simp [hr']
  rw [hT]
  have hsplit := hs.sum_add_tsum_nat_add m
  have hsplitw := hw.sum_add_tsum_nat_add m
  have hm : Summable fun h => |r' (h + m)| := (summable_nat_add_iff m).mpr habs
  have hmw : Summable fun h => ((h + m : ℕ) + 1 : ℝ) * |r' (h + m)| :=
    (summable_nat_add_iff m).mpr hw
  rw [blockSum_eq, sigmaSq]
  change |↑m * r 0 + 2 * ∑ h ∈ Finset.range m, (↑m - (↑h + 1)) * r' h -
    ↑m * (r 0 + 2 * ∑' h, r' h)| ≤ _
  rw [← hsplit, ← hsplitw]
  have key : ↑m * r 0 + 2 * ∑ h ∈ Finset.range m, ((m : ℝ) - (↑h + 1)) * r' h -
      ↑m * (r 0 + 2 * (∑ h ∈ Finset.range m, r' h + ∑' h, r' (h + m))) =
      -(2 * ∑ h ∈ Finset.range m, ((h : ℝ) + 1) * r' h) - 2 * ∑' h, (m : ℝ) * r' (h + m) := by
    have e1 : ∑ h ∈ Finset.range m, ((m : ℝ) - (↑h + 1)) * r' h =
        m * ∑ h ∈ Finset.range m, r' h - ∑ h ∈ Finset.range m, ((h : ℝ) + 1) * r' h := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun h _ => by ring
    rw [e1, tsum_mul_left]
    ring
  rw [key]
  calc |-(2 * ∑ h ∈ Finset.range m, ((h : ℝ) + 1) * r' h) - 2 * ∑' h, (m : ℝ) * r' (h + m)|
      ≤ 2 * ∑ h ∈ Finset.range m, ((h : ℝ) + 1) * |r' h| +
          2 * ∑' h, ((h + m : ℕ) + 1 : ℝ) * |r' (h + m)| := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_neg, abs_mul, abs_two]
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [abs_mul, abs_of_nonneg (by positivity)]
        · rw [abs_mul, abs_two]
          gcongr
          have hmm : Summable fun h => (m : ℝ) * r' (h + m) :=
            ((summable_nat_add_iff m).mpr hs).mul_left _
          have hmn : Summable fun h => ‖(m : ℝ) * r' (h + m)‖ := by
            simpa only [Real.norm_eq_abs] using hmm.abs
          refine (norm_tsum_le_tsum_norm hmn).trans ?_
          · refine Summable.tsum_le_tsum (fun h => ?_) hmn hmw
            rw [Real.norm_eq_abs]
            rw [abs_mul, abs_of_nonneg (by positivity)]
            gcongr
            push_cast
            linarith [h.cast_nonneg (α := ℝ)]
    _ = 2 * (∑ h ∈ Finset.range m, ((h : ℝ) + 1) * |r' h| +
          ∑' h, ((h + m : ℕ) + 1 : ℝ) * |r' (h + m)|) := by ring

/-- The second moment of `∑_{k<m} φ_k` equals `blockSum r m` when `∫ φ_i φ_j = r(|i-j|)`. -/
theorem integral_sq_sum_eq_blockSum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (φ : ℕ → Ω → ℝ) (r : ℕ → ℝ) (hint : ∀ i j, Integrable (fun ω => φ i ω * φ j ω) P)
    (hcorr : ∀ i j, ∫ ω, φ i ω * φ j ω ∂P = r (Nat.dist i j)) (m : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range m, φ k ω) ^ 2 ∂P = blockSum r m := by
  have : ∀ ω, (∑ k ∈ Finset.range m, φ k ω) ^ 2 =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, φ i ω * φ j ω := by
    intro ω; rw [sq, Finset.sum_mul_sum]
  simp_rw [this]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  exact Finset.sum_congr rfl fun j _ => hcorr i j

/-- Nonnegativity of the Green–Kubo variance. -/
theorem sigmaSq_nonneg (r : ℕ → ℝ) (hr : Summable fun h : ℕ => (h : ℝ) * |r h|)
    (hpos : ∀ m, 0 ≤ blockSum r m) : 0 ≤ sigmaSq r := by
  set T := 2 * ∑' h : ℕ, (h : ℝ) * |r h|
  by_contra hneg
  push Not at hneg
  obtain ⟨m, hm⟩ := exists_nat_gt (T / (-sigmaSq r))
  have h1 := abs_blockSum_sub_le r hr m
  have h2 := (abs_le.mp h1).2
  have h3 := hpos m
  rw [div_lt_iff₀ (by linarith)] at hm
  nlinarith

end ChowYuIndependentBases
