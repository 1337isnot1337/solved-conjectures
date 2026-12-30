import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Dyadic squares

The half-open dyadic squares of the unit square, their areas, and the approximation of measurable
sets by unions of dyadic squares.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

/-- The half-open dyadic square of side `2⁻ⁿ` with lower left corner `(k, l) / 2ⁿ`. -/
def cell (n : ℕ) (c : ℕ × ℕ) : Set ℂ :=
  {x | ((c.1 : ℝ) ≤ 2 ^ n * x.re ∧ 2 ^ n * x.re < c.1 + 1) ∧
    ((c.2 : ℝ) ≤ 2 ^ n * x.im ∧ 2 ^ n * x.im < c.2 + 1)}

/-- The closed dyadic square. -/
def ccell (n : ℕ) (c : ℕ × ℕ) : Set ℂ :=
  {x | ((c.1 : ℝ) ≤ 2 ^ n * x.re ∧ 2 ^ n * x.re ≤ c.1 + 1) ∧
    ((c.2 : ℝ) ≤ 2 ^ n * x.im ∧ 2 ^ n * x.im ≤ c.2 + 1)}

/-- The half-open unit square. -/
def unitSq : Set ℂ := cell 0 (0, 0)

/-- The indices of the dyadic squares of order `n` in the unit square. -/
def cells (n : ℕ) : Finset (ℕ × ℕ) := Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ n)

/-- The area of a planar set. -/
noncomputable def ar (S : Set ℂ) : ℝ := volume.real S

theorem ar_nonneg (S : Set ℂ) : 0 ≤ ar S := measureReal_nonneg

theorem cell_subset_ccell (n : ℕ) (c : ℕ × ℕ) : cell n c ⊆ ccell n c := fun _ hx =>
  ⟨⟨hx.1.1, hx.1.2.le⟩, ⟨hx.2.1, hx.2.2.le⟩⟩

theorem mem_unitSq {x : ℂ} : x ∈ unitSq ↔ (0 ≤ x.re ∧ x.re < 1) ∧ (0 ≤ x.im ∧ x.im < 1) := by
  simp [unitSq, cell]

theorem measurableSet_cell (n : ℕ) (c : ℕ × ℕ) : MeasurableSet (cell n c) := by
  have h1 : Measurable fun x : ℂ => 2 ^ n * x.re := by fun_prop
  have h2 : Measurable fun x : ℂ => 2 ^ n * x.im := by fun_prop
  exact ((measurableSet_le measurable_const h1).inter (measurableSet_lt h1 measurable_const)).inter
    ((measurableSet_le measurable_const h2).inter (measurableSet_lt h2 measurable_const))

theorem measurableSet_unitSq : MeasurableSet unitSq := measurableSet_cell _ _

theorem volume_cell (n : ℕ) (c : ℕ × ℕ) : volume (cell n c) = ENNReal.ofReal ((1 / 4) ^ n) := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : cell n c = Complex.measurableEquivRealProd ⁻¹'
      (Ico (c.1 / 2 ^ n : ℝ) ((c.1 + 1) / 2 ^ n) ×ˢ Ico (c.2 / 2 ^ n : ℝ) ((c.2 + 1) / 2 ^ n)) := by
    ext x
    simp only [cell, mem_ofPred_eq, mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod,
      mem_Ico, div_le_iff₀ hp, lt_div_iff₀ hp, mul_comm (x.re), mul_comm (x.im)]
  rw [h1, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, ← ENNReal.ofReal_mul (by
      rw [← sub_div]; simp)]
  congr 1
  rw [← sub_div, ← sub_div]
  simp only [add_sub_cancel_left]
  rw [div_mul_div_comm, one_mul, div_pow, one_pow, ← mul_pow]; norm_num

theorem ar_cell (n : ℕ) (c : ℕ × ℕ) : ar (cell n c) = (1 / 4) ^ n := by
  rw [ar, Measure.real, volume_cell, ENNReal.toReal_ofReal (by positivity)]

theorem ar_cell_pos (n : ℕ) (c : ℕ × ℕ) : 0 < ar (cell n c) := by rw [ar_cell]; positivity

theorem ar_unitSq : ar unitSq = 1 := by rw [unitSq, ar_cell]; simp

theorem volume_cell_ne_top (n : ℕ) (c : ℕ × ℕ) : volume (cell n c) ≠ ∞ := by
  rw [volume_cell]; exact ENNReal.ofReal_ne_top

theorem volume_unitSq_ne_top : volume unitSq ≠ ∞ := volume_cell_ne_top _ _

theorem ar_mono {A B : Set ℂ} (h : A ⊆ B) (hB : volume B ≠ ∞) : ar A ≤ ar B :=
  measureReal_mono h hB

/-- The index of the dyadic square containing a point. -/
noncomputable def cidx (n : ℕ) (x : ℂ) : ℕ × ℕ := (⌊2 ^ n * x.re⌋₊, ⌊2 ^ n * x.im⌋₊)

theorem mem_cell_iff {n : ℕ} {c : ℕ × ℕ} {x : ℂ} (hx : x ∈ unitSq) :
    x ∈ cell n c ↔ cidx n x = c := by
  rw [mem_unitSq] at hx
  have h1 : 0 ≤ 2 ^ n * x.re := by have := hx.1.1; positivity
  have h2 : 0 ≤ 2 ^ n * x.im := by have := hx.2.1; positivity
  simp only [cell, mem_ofPred_eq, cidx, Prod.ext_iff, Nat.floor_eq_iff h1, Nat.floor_eq_iff h2]

theorem mem_cell_cidx {x : ℂ} (hx : x ∈ unitSq) (n : ℕ) : x ∈ cell n (cidx n x) :=
  (mem_cell_iff hx).2 rfl

theorem cidx_mem_cells {x : ℂ} (hx : x ∈ unitSq) (n : ℕ) : cidx n x ∈ cells n := by
  rw [mem_unitSq] at hx
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  simp only [cells, cidx, Finset.mem_product, Finset.mem_range]
  constructor
  · rw [Nat.floor_lt (by have := hx.1.1; positivity)]; push_cast; nlinarith [hx.1.2]
  · rw [Nat.floor_lt (by have := hx.2.1; positivity)]; push_cast; nlinarith [hx.2.2]

theorem mem_cells {n : ℕ} {c : ℕ × ℕ} : c ∈ cells n ↔ c.1 < 2 ^ n ∧ c.2 < 2 ^ n := by
  simp [cells]

theorem card_cells (n : ℕ) : (cells n).card = 4 ^ n := by
  rw [cells, Finset.card_product, Finset.card_range, ← mul_pow]
  norm_num

theorem cell_subset_unitSq {n : ℕ} {c : ℕ × ℕ} (hc : c ∈ cells n) : cell n c ⊆ unitSq := by
  intro x hx
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨hc1, hc2⟩ := mem_cells.1 hc
  have a1 : (c.1 : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hc1
  have a2 : (c.2 : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hc2
  have b1 : (0 : ℝ) ≤ c.1 := by positivity
  have b2 : (0 : ℝ) ≤ c.2 := by positivity
  rw [mem_unitSq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> by_contra h <;> push Not at h <;> nlinarith

theorem cell_disjoint {n : ℕ} {c d : ℕ × ℕ} (h : c ≠ d) : Disjoint (cell n c) (cell n d) := by
  refine Set.disjoint_left.2 fun x hx hy => h ?_
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hy
  have a1 : (c.1 : ℝ) < d.1 + 1 := by linarith
  have a2 : (d.1 : ℝ) < c.1 + 1 := by linarith
  have a3 : (c.2 : ℝ) < d.2 + 1 := by linarith
  have a4 : (d.2 : ℝ) < c.2 + 1 := by linarith
  norm_cast at a1 a2 a3 a4
  ext <;> omega

theorem iUnion_cells (n : ℕ) : ⋃ c ∈ cells n, cell n c = unitSq := by
  ext x
  constructor
  · intro h
    obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 h
    exact cell_subset_unitSq hc hx
  · intro h
    exact mem_iUnion₂.2 ⟨_, cidx_mem_cells h n, mem_cell_cidx h n⟩

/-- The area of a subset of the unit square is the sum over the squares of order `n`. -/
theorem sum_ar_cell {A : Set ℂ} (hA : MeasurableSet A) (n : ℕ) :
    ∑ c ∈ cells n, ar (cell n c ∩ A) = ar (unitSq ∩ A) := by
  rw [← iUnion_cells n, iUnion₂_inter, ar, measureReal_biUnion_finset
    (fun c _ d _ h => (cell_disjoint h).mono inter_subset_left inter_subset_left)
    (fun c _ => (measurableSet_cell n c).inter hA)
    (fun c _ => ne_top_of_le_ne_top (volume_cell_ne_top n c) (measure_mono inter_subset_left))]
  rfl

theorem dist_le_of_mem_ccell {n : ℕ} {c : ℕ × ℕ} {x y : ℂ} (hx : x ∈ ccell n c)
    (hy : y ∈ ccell n c) : dist x y ≤ 2 * (1 / 2) ^ n := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hy
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hq : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
  have e1 : |(x - y).re| ≤ (1 / 2) ^ n := by
    rw [Complex.sub_re, abs_le]
    constructor <;> by_contra h <;> push Not at h <;> nlinarith
  have e2 : |(x - y).im| ≤ (1 / 2) ^ n := by
    rw [Complex.sub_im, abs_le]
    constructor <;> by_contra h <;> push Not at h <;> nlinarith
  rw [dist_eq_norm]
  linarith [Complex.norm_le_abs_re_add_abs_im (x - y)]

/-- Squares of a finer order lie in the square with the quotient index. -/
theorem cell_subset_cell {n d : ℕ} (c : ℕ × ℕ) :
    cell (n + d) c ⊆ cell n (c.1 / 2 ^ d, c.2 / 2 ^ d) := by
  intro x hx
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  have hp : (0 : ℝ) < 2 ^ d := by positivity
  have key : ∀ (k : ℕ) (u : ℝ), (k : ℝ) ≤ 2 ^ (n + d) * u → 2 ^ (n + d) * u < k + 1 →
      ((k / 2 ^ d : ℕ) : ℝ) ≤ 2 ^ n * u ∧ 2 ^ n * u < ((k / 2 ^ d : ℕ) : ℝ) + 1 := by
    intro k u h h'
    rw [pow_add] at h h'
    have a1 : ((k / 2 ^ d : ℕ) : ℝ) * 2 ^ d ≤ k := by exact_mod_cast Nat.div_mul_le_self k (2 ^ d)
    have a2 : (k : ℝ) + 1 ≤ ((k / 2 ^ d : ℕ) + 1) * 2 ^ d := by
      exact_mod_cast Nat.lt_div_mul_add (a := k) (b := 2 ^ d) (by positivity) |>.trans_eq (by ring)
    constructor <;> by_contra hc <;> push Not at hc <;> nlinarith
  exact ⟨key _ _ h1 h2, key _ _ h3 h4⟩

theorem cell_subset_or_disjoint {n n' : ℕ} (h : n ≤ n') (c d : ℕ × ℕ) :
    cell n' d ⊆ cell n c ∨ Disjoint (cell n' d) (cell n c) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  by_cases hc : c = (d.1 / 2 ^ e, d.2 / 2 ^ e)
  · left; rw [hc]; exact cell_subset_cell d
  · right; exact (cell_disjoint (Ne.symm hc)).mono_left (cell_subset_cell d)

/-- How far a set is from being a union of squares of order `n`. -/
noncomputable def defect (n : ℕ) (A : Set ℂ) : ℝ :=
  ∑ c ∈ cells n, min (ar (cell n c ∩ A)) (ar (cell n c \ A))

theorem defect_nonneg (n : ℕ) (A : Set ℂ) : 0 ≤ defect n A :=
  Finset.sum_nonneg fun _ _ => le_min (ar_nonneg _) (ar_nonneg _)

theorem tendsto_defect {A : Set ℂ} (hA : MeasurableSet A) :
    Tendsto (fun n => defect n A) atTop (𝓝 0) := by
  classical
  set B := unitSq ∩ A
  have hB : MeasurableSet B := measurableSet_unitSq.inter hA
  have hBf : volume B ≠ ∞ := ne_top_of_le_ne_top volume_unitSq_ne_top (measure_mono inter_subset_left)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨U, hBU, hU, hUf, hUB⟩ := hB.exists_isOpen_sdiff_lt hBf
    (ε := ENNReal.ofReal (ε / 2)) (by simpa using hε)
  let E : ℕ → Set ℂ := fun n => B \ ⋃ c ∈ (cells n).filter (fun c => cell n c ⊆ U), cell n c
  have hEm : ∀ n, MeasurableSet (E n) := fun n =>
    hB.diff (Finset.measurableSet_biUnion _ fun c _ => measurableSet_cell n c)
  have hEa : Antitone E := by
    refine antitone_nat_of_succ_le fun n => ?_
    refine sdiff_subset_sdiff_right ?_
    refine iUnion₂_subset fun c hc x hx => ?_
    have hc' := Finset.mem_filter.1 hc
    have hxX := cell_subset_unitSq hc'.1 hx
    refine mem_iUnion₂.2 ⟨cidx (n + 1) x, Finset.mem_filter.2 ⟨cidx_mem_cells hxX _, ?_⟩,
      mem_cell_cidx hxX _⟩
    rcases cell_subset_or_disjoint (Nat.le_succ n) c (cidx (n + 1) x) with h | h
    · exact h.trans hc'.2
    · exact absurd hx (Set.disjoint_left.1 h (mem_cell_cidx hxX _))
  have hEi : ⋂ n, E n = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_iInter] at hx
    have hxB : x ∈ B := (hx 0).1
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x (hBU hxB)
    have hlim : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 (2 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 2
    rw [mul_zero] at hlim
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hr)).exists
    refine (hx n).2 (mem_iUnion₂.2 ⟨cidx n x, Finset.mem_filter.2
      ⟨cidx_mem_cells hxB.1 _, fun y hy => hball ?_⟩, mem_cell_cidx hxB.1 _⟩)
    exact (dist_le_of_mem_ccell (cell_subset_ccell _ _ hy)
      (cell_subset_ccell _ _ (mem_cell_cidx hxB.1 n))).trans_lt hn
  have hlim := tendsto_measure_iInter_atTop (μ := volume) (fun n => (hEm n).nullMeasurableSet)
    hEa ⟨0, ne_top_of_le_ne_top hBf (measure_mono sdiff_subset)⟩
  rw [hEi, measure_empty] at hlim
  have hlim' : Tendsto (fun n => ar (E n)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim'.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (defect_nonneg n A)]
  have hUBf : volume (U \ B) ≠ ∞ := ne_top_of_lt hUB
  have h1 : defect n A ≤ ∑ c ∈ cells n, (ar (cell n c ∩ (U \ B)) + ar (cell n c ∩ E n)) := by
    refine Finset.sum_le_sum fun c hc => ?_
    by_cases hcU : cell n c ⊆ U
    · refine (min_le_right _ _).trans (le_add_of_le_of_nonneg (ar_mono ?_ ?_) (ar_nonneg _))
      · exact fun x hx => ⟨hx.1, hcU hx.1, fun h => hx.2 h.2⟩
      · exact ne_top_of_le_ne_top (volume_cell_ne_top n c) (measure_mono inter_subset_left)
    · refine (min_le_left _ _).trans (le_add_of_nonneg_of_le (ar_nonneg _) (ar_mono ?_ ?_))
      · refine fun x hx => ⟨hx.1, ⟨cell_subset_unitSq hc hx.1, hx.2⟩, fun h => ?_⟩
        obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 h
        by_cases hcd : c = d
        · exact hcU (hcd ▸ (Finset.mem_filter.1 hd).2)
        · exact Set.disjoint_left.1 (cell_disjoint hcd) hx.1 hxd
      · exact ne_top_of_le_ne_top (volume_cell_ne_top n c) (measure_mono inter_subset_left)
  rw [Finset.sum_add_distrib, sum_ar_cell (hU.measurableSet.diff hB), sum_ar_cell (hEm n)] at h1
  have h2 : ar (unitSq ∩ (U \ B)) < ε / 2 := by
    refine (ar_mono inter_subset_right hUBf).trans_lt ?_
    exact (ENNReal.lt_ofReal_iff_toReal_lt hUBf).1 hUB
  have h3 : ar (unitSq ∩ E n) ≤ ar (E n) := ar_mono inter_subset_right
    (ne_top_of_le_ne_top hBf (measure_mono sdiff_subset))
  linarith [hN n hn]

end HausdorffMeasuresPlaneLine
