import Conjectures.TutteGrowth.Local
import Conjectures.TutteGrowth.Iteration

/-!
# Stability of one deletion step

An exact pair of comparison values gives a new comparison value by multiplication.
The pinned denominator bound controls the error even if a signed boundary makes
the actual incoming ratio leave the unit interval. The error tolerance is
independent of the graph, the mark budget and the number of remaining deletions.
-/

namespace TutteGrowth

open Filter Topology Set

variable {w c z K : ℝ}

theorem Regime.tail_tendsto (p : Regime w c z K) (M : ℕ) :
    Tendsto (tailSize z K M) atTop (𝓝 0) := by
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one p.field.le p.strict
  change Tendsto (fun n => tailSize z K M n) atTop (𝓝 0)
  simpa only [tailSize, pow_succ, zero_mul, mul_zero] using (hz.mul_const z).const_mul (K ^ M)

theorem Regime.light (p : Regime w c z K) (M : ℕ) :
    ∀ᶠ L in atTop, Light c z K M L := by
  have ht := p.tail_tendsto M
  have hc := ht.const_mul (-c)
  rw [mul_zero] at hc
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),
    hc.eventually (gt_mem_nhds zero_lt_one)] with L ha hb
  exact ⟨ha.le, hb⟩

theorem Regime.step_small (p : Regime w c z K) (M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L in atTop,
      |w * (1 - 1 / c)| * tailSize z K M L / rootFloor w c ≤ δ := by
  have ht := ((p.tail_tendsto M).const_mul |w * (1 - 1 / c)|).div_const (rootFloor w c)
  rw [mul_zero, zero_div] at ht
  exact (ht.eventually (gt_mem_nhds hδ)).mono fun _ h => h.le

theorem Regime.stable (p : Regime w c z K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y a b r : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      rootFloor w c ≤ rootDen w c y → |x - a| ≤ δ → |y - b| ≤ δ →
      |r - x * rootMap w c y| ≤ δ → |r - a * rootMap w c b| ≤ ε := by
  let C := w * (1 + w + c) / rootFloor w c ^ 2
  have hC : 0 ≤ C := div_nonneg (mul_nonneg p.edge.le (by linarith [p.lower])) (sq_nonneg _)
  have hp : 0 < 2 + 2 * C := by positivity
  let δ := min 1 (ε / (2 + 2 * C))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hp)
  have h₁ : δ ≤ 1 := min_le_left _ _
  have h₂ : δ * (2 + 2 * C) ≤ ε := (le_div_iff₀ hp).mp (min_le_right _ _)
  refine ⟨δ, hδ, ?_⟩
  intro x y a b r ha hb hd hx hy hr
  have ha' : |a| ≤ 1 := by rw [abs_of_nonneg ha.1]; exact ha.2
  have hx' : |x| ≤ 2 := by
    have h := abs_add_le (x - a) a
    rw [sub_add_cancel] at h
    linarith
  have hf := rootMap_interval p.edge p.lower hb
  have hfb : |rootMap w c b| ≤ 1 := by
    have hw := p.edge
    rw [abs_of_nonneg (le_trans (by positivity) hf.1)]
    exact hf.2
  have hdiff : |rootMap w c y - rootMap w c b| ≤ C * δ :=
    (rootMap_error p.edge p.lower hd (rootDen_floor hb)).trans (mul_le_mul_of_nonneg_left hy hC)
  calc
    |r - a * rootMap w c b| =
        |(r - x * rootMap w c y) + x * (rootMap w c y - rootMap w c b) +
          (x - a) * rootMap w c b| := by congr 1; ring
    _ ≤ |r - x * rootMap w c y| + |x * (rootMap w c y - rootMap w c b)| +
          |(x - a) * rootMap w c b| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ δ + 2 * (C * δ) + δ * 1 := by
        rw [abs_mul, abs_mul]
        exact add_le_add (add_le_add hr (mul_le_mul hx' hdiff (abs_nonneg _) (by norm_num)))
          (mul_le_mul hx hfb (abs_nonneg _) hδ.le)
    _ ≤ ε := by linarith

theorem response_succ (w c z : ℝ) (h : ℕ) (x : ℝ) :
    response w c z (h + 1) x = response w c z h x * rootMap w c x := by
  rw [response, response, pow_succ, mul_assoc]

end TutteGrowth
