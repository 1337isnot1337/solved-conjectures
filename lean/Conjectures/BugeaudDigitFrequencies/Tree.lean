import Conjectures.BugeaudDigitFrequencies.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Hausdorff dimension of a tree of digit blocks

Digits are chosen in blocks of length `k`. After each prefix there are at least `M ≥ 2` admissible
next blocks. The resulting compact set has dimension at least `log M / (k log b)`. The proof is the
mass distribution principle, with Lebesgue measure on `[0,1)` transported by base-`M` digits.
-/

namespace BugeaudDigitFrequencies

open Filter Topology Finset MeasureTheory Set
open scoped ENNReal NNReal

/-- Extend a block of digits by zeros. -/
def ext {b k : ℕ} [NeZero b] (w : Fin k → Fin b) (i : ℕ) : Fin b :=
  if h : i < k then w ⟨i, h⟩ else 0

theorem ext_injective {b k : ℕ} [NeZero b] {w w' : Fin k → Fin b}
    (h : pref (ext w) k = pref (ext w') k) : w = w' := by
  funext i
  have := pref_inj h i i.isLt
  simpa [ext, i.isLt] using this

section Tree

variable {b k M : ℕ} [NeZero b] (g : ℕ → ℕ → Fin M → Fin k → Fin b)

/-- The prefix integer after `j` blocks, for the sequence of choices `a`. -/
def node (a : ℕ → Fin M) : ℕ → ℕ
  | 0 => 0
  | j + 1 => node a j * b ^ k + pref (ext (g j (node a j) (a j))) k

/-- The digit string selected by the choices `a`. -/
def branch (a : ℕ → Fin M) (n : ℕ) : Fin b :=
  ext (g (n / k) (node g a (n / k)) (a (n / k))) (n % k)

variable {g}

theorem branch_block (hk : 0 < k) (a : ℕ → Fin M) (j r : ℕ) (hr : r < k) :
    branch g a (j * k + r) = ext (g j (node g a j) (a j)) r := by
  have h1 : (j * k + r) / k = j := by
    rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hr, add_zero]
  have h2 : (j * k + r) % k = r := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  rw [branch, h1, h2]

theorem pref_branch (hk : 0 < k) (a : ℕ → Fin M) (j : ℕ) :
    pref (branch g a) (j * k) = node g a j := by
  induction j with
  | zero => simp [pref, node]
  | succ j ih =>
    rw [add_mul, one_mul, pref_add, ih, node]
    congr 1
    exact pref_congr fun i hi => branch_block hk a j i hi

theorem node_inj (hg : ∀ j N, Function.Injective (g j N)) {a a' : ℕ → Fin M} {j : ℕ}
    (h : node g a j = node g a' j) : ∀ i < j, a i = a' i := by
  induction j with
  | zero => intro i hi; omega
  | succ j ih =>
    have p1 := pref_lt (ext (g j (node g a j) (a j))) k
    have p2 := pref_lt (ext (g j (node g a' j) (a' j))) k
    have hb : 0 < b ^ k := by omega
    have h1 : node g a j = node g a' j := by
      have := congrArg (· / b ^ k) h
      simpa [node, Nat.add_div_of_dvd_right, Nat.div_eq_of_lt p1, Nat.div_eq_of_lt p2, hb] using this
    have h2 : a j = a' j := by
      rw [node, node, h1] at h
      exact hg j (node g a' j) (ext_injective (Nat.add_left_cancel h))
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
    · exact ih h1 i h'
    · exact h2

theorem continuous_node (j : ℕ) : Continuous fun a : ℕ → Fin M => node g a j := by
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    have : Continuous fun p : ℕ × Fin M => p.1 * b ^ k + pref (ext (g j p.1 p.2)) k :=
      continuous_of_discreteTopology
    exact this.comp (ih.prodMk (continuous_apply j))

theorem continuous_branch : Continuous fun a : ℕ → Fin M => Real.ofDigits (branch g a) := by
  refine Real.continuous_ofDigits.comp (continuous_pi fun n => ?_)
  have : Continuous fun p : ℕ × Fin M => ext (g (n / k) p.1 p.2) (n % k) :=
    continuous_of_discreteTopology
  exact this.comp ((continuous_node _).prodMk (continuous_apply _))

variable (g)

/-- The limit set of the tree. -/
def limitSet : Set ℝ := range fun a : ℕ → Fin M => Real.ofDigits (branch g a)

theorem isCompact_limitSet : IsCompact (limitSet g) := isCompact_range continuous_branch

/-- Lebesgue measure on `[0,1)`, transported to the limit set, as an outer measure. -/
noncomputable def mass [NeZero M] : OuterMeasure ℝ :=
  OuterMeasure.map (fun t => Real.ofDigits (branch g (Real.digits t M)))
    (volume.restrict (Ico (0 : ℝ) 1)).toOuterMeasure

variable {g}

theorem mass_limitSet [NeZero M] : mass g (limitSet g) = 1 := by
  have : (fun t => Real.ofDigits (branch g (Real.digits t M))) ⁻¹' limitSet g = univ :=
    eq_univ_of_forall fun t => ⟨_, rfl⟩
  simp [mass, this]

theorem volume_node [NeZero M] (hM : 2 ≤ M) (hg : ∀ j N, Function.Injective (g j N)) (j N : ℕ) :
    volume {t | t ∈ Ico (0 : ℝ) 1 ∧ node g (Real.digits t M) j = N} ≤
      ENNReal.ofReal (((M : ℝ) ^ j)⁻¹) := by
  refine (Real.volume_le_diam _).trans (Metric.ediam_le_of_forall_dist_le fun s hs t ht => ?_)
  rw [← Real.ofDigits_digits (show 1 < M from hM) hs.1, ← Real.ofDigits_digits (show 1 < M from hM) ht.1,
    Real.dist_eq]
  exact Real.abs_ofDigits_sub_ofDigits_le (node_inj hg (hs.2.trans ht.2.symm))

theorem mass_le [NeZero M] (hb : 2 ≤ b) (hk : 0 < k) (hM : 2 ≤ M)
    (hg : ∀ j N, Function.Injective (g j N)) (j : ℕ) (s : Set ℝ)
    (hs : Metric.ediam s ≤ ENNReal.ofReal (((b : ℝ) ^ (j * k))⁻¹)) :
    mass g s ≤ 3 * ENNReal.ofReal (((M : ℝ) ^ j)⁻¹) := by
  classical
  set F : ℝ → ℝ := fun t => Real.ofDigits (branch g (Real.digits t M)) with hF
  set A : Set ℝ := {t | t ∈ Ico (0 : ℝ) 1 ∧ F t ∈ s} with hA
  have h1 : mass g s ≤ volume A := by
    have : mass g s = volume.restrict (Ico (0 : ℝ) 1) (F ⁻¹' s) := rfl
    rw [this, Measure.restrict_apply' measurableSet_Ico]
    exact measure_mono fun t ht => ⟨ht.2, ht.1⟩
  refine h1.trans ?_
  by_cases hne : A.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne, measure_empty]; exact zero_le
  have hex : ∃ N, ∃ t ∈ A, node g (Real.digits t M) j = N :=
    ⟨_, hne.some, hne.some_mem, rfl⟩
  obtain ⟨t0, ht0, hN0⟩ := Nat.find_spec hex
  set N0 := Nat.find hex
  have hcov : A ⊆ ⋃ i ∈ Finset.range 3,
      {t | t ∈ Ico (0 : ℝ) 1 ∧ node g (Real.digits t M) j = N0 + i} := by
    intro t ht
    have hge : N0 ≤ node g (Real.digits t M) j := Nat.find_min' hex ⟨t, ht, rfl⟩
    have hle : node g (Real.digits t M) j ≤ N0 + 2 := by
      have a1 := (ofDigits_mem_box hb (branch g (Real.digits t M)) (j * k)).1
      have a2 := (ofDigits_mem_box hb (branch g (Real.digits t0 M)) (j * k)).2
      rw [pref_branch hk] at a1 a2
      rw [hN0] at a2
      have hd : dist (F t) (F t0) ≤ ((b : ℝ) ^ (j * k))⁻¹ := by
        rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← edist_dist]
        exact (Metric.edist_le_ediam_of_mem ht.2 ht0.2).trans hs
      rw [Real.dist_eq] at hd
      have hd' := (le_abs_self _).trans hd
      have hp : (0 : ℝ) < (b : ℝ) ^ (j * k) := by positivity
      have := mul_le_mul_of_nonneg_right hd' hp.le
      rw [inv_mul_cancel₀ hp.ne', sub_mul] at this
      have h3 : (node g (Real.digits t M) j : ℝ) ≤ N0 + 2 := by linarith
      exact_mod_cast h3
    simp only [mem_iUnion, Finset.mem_range]
    exact ⟨node g (Real.digits t M) j - N0, by omega, ht.1, by omega⟩
  calc volume A ≤ _ := measure_mono hcov
    _ ≤ ∑ i ∈ Finset.range 3,
        volume {t | t ∈ Ico (0 : ℝ) 1 ∧ node g (Real.digits t M) j = N0 + i} :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.range 3, ENNReal.ofReal (((M : ℝ) ^ j)⁻¹) :=
      Finset.sum_le_sum fun i _ => volume_node hM hg j _
    _ = _ := by simp

/-- The mass distribution principle for the limit set. -/
theorem dim_limitSet (hb : 2 ≤ b) (hk : 0 < k) (hM : 2 ≤ M)
    (hg : ∀ j N, Function.Injective (g j N)) :
    ENNReal.ofReal (Real.log M / (k * Real.log b)) ≤ dimH (limitSet g) := by
  have : NeZero M := ⟨by omega⟩
  have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b from hb)
  have hMR : (1 : ℝ) < M := by exact_mod_cast (show 1 < M from hM)
  have hlb := Real.log_pos hbR
  have hlM := Real.log_pos hMR
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set s : ℝ := Real.log M / (k * Real.log b) with hs
  have hs0 : 0 < s := by positivity
  have hB : (1 : ℝ) < (b : ℝ) ^ k := one_lt_pow₀ hbR hk.ne'
  -- the exponent converts block scales into masses
  have scale : ∀ j : ℕ, ((((b : ℝ) ^ (j * k))⁻¹) ^ s) = ((M : ℝ) ^ j)⁻¹ := by
    intro j
    rw [Real.inv_rpow (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
      Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity)]
    congr 1
    push_cast
    rw [hs]; field_simp
  have bound : ∀ S : Set ℝ, Metric.ediam S ≤ 1 →
      mass g S ≤ ENNReal.ofReal (3 * M) * Metric.ediam S ^ s := by
    intro S hS
    have hfin : Metric.ediam S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hS
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (Metric.ediam S).toReal := ⟨_, rfl⟩
    have hr' : Metric.ediam S = ENNReal.ofReal r := by rw [hr, ENNReal.ofReal_toReal hfin]
    have hr0 : 0 ≤ r := hr ▸ ENNReal.toReal_nonneg
    have hr1 : r ≤ 1 := by
      rw [hr]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hS)
    rcases hr0.eq_or_lt with h0 | h0
    · have hz : mass g S ≤ 0 := by
        have ht : Tendsto (fun j : ℕ => 3 * ENNReal.ofReal (((M : ℝ) ^ j)⁻¹)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun j : ℕ => ((M : ℝ) ^ j)⁻¹) atTop (𝓝 0) :=
            (tendsto_pow_atTop_atTop_of_one_lt hMR).inv_tendsto_atTop
          have h2 := ENNReal.Tendsto.const_mul (a := 3) (ENNReal.tendsto_ofReal h1)
            (Or.inr (by norm_num))
          simpa using h2
        refine ge_of_tendsto' ht fun j => mass_le hb hk hM hg j S ?_
        rw [hr', ← h0]; simp
      exact hz.trans zero_le
    · obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near_of_lt_one h0 hr1
        (inv_pos.2 (by linarith : (0 : ℝ) < (b : ℝ) ^ k)) (inv_lt_one_of_one_lt₀ hB)
      have pw : ∀ j : ℕ, (((b : ℝ) ^ k)⁻¹) ^ j = ((b : ℝ) ^ (j * k))⁻¹ := by
        intro j; rw [inv_pow, ← pow_mul, mul_comm]
      rw [pw] at hj1 hj2
      refine (mass_le hb hk hM hg j S (by rw [hr']; exact ENNReal.ofReal_le_ofReal hj2)).trans ?_
      rw [hr', ENNReal.ofReal_rpow_of_nonneg hr0 hs0.le, ← ENNReal.ofReal_mul (by positivity),
        show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num), mul_assoc]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have h3 := Real.rpow_le_rpow (by positivity) hj1.le hs0.le
      rw [scale] at h3
      calc ((M : ℝ) ^ j)⁻¹ = M * ((M : ℝ) ^ (j + 1))⁻¹ := by rw [pow_succ]; field_simp
        _ ≤ M * r ^ s := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hC0 : ENNReal.ofReal (3 * M) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hle : (ENNReal.ofReal (3 * M))⁻¹ • mass g ≤
      OuterMeasure.mkMetric (X := ℝ) fun r => r ^ s := by
    refine OuterMeasure.le_mkMetric _ _ 1 one_pos fun S hS => ?_
    calc (ENNReal.ofReal (3 * M))⁻¹ * mass g S
        ≤ (ENNReal.ofReal (3 * M))⁻¹ * (ENNReal.ofReal (3 * M) * Metric.ediam S ^ s) := by
          gcongr; exact bound S hS
      _ = Metric.ediam S ^ s := ENNReal.inv_mul_cancel_left hC0 ENNReal.ofReal_ne_top
  have hpos : Measure.hausdorffMeasure s (limitSet g) ≠ 0 := by
    have h1 := hle (limitSet g)
    rw [← Measure.mkMetric_toOuterMeasure] at h1
    have h2 : (ENNReal.ofReal (3 * M))⁻¹ * mass g (limitSet g) ≤
        Measure.hausdorffMeasure s (limitSet g) := h1
    rw [mass_limitSet, mul_one] at h2
    exact (lt_of_lt_of_le (ENNReal.inv_pos.2 ENNReal.ofReal_ne_top) h2).ne'
  have := le_dimH_of_hausdorffMeasure_ne_zero (d := s.toNNReal) (s := limitSet g)
    (by rwa [Real.coe_toNNReal s hs0.le])
  exact this

end Tree

end BugeaudDigitFrequencies
