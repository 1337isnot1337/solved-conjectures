import Conjectures.NormalityBeyondPisot.CondLaw
import Conjectures.NormalityBeyondPisot.BranchMap
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The sampled branches

The data of the branch lemma, and the finite set of branches of the `k`-th iterate of `T_b` that
meet the depth-`m` cylinder of the sampled point.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open PisotRajchmanNormality BugeaudCantorSelfNormal
open scoped ENNReal

namespace NormalityBeyondPisot

/-- The coordinate `y = c x + h` of the sampled point in the grid interval. -/
def coord {Ω : Type*} (c h x : Ω → ℝ) (ω : Ω) : ℝ := c ω * x ω + h ω

/-- The largest mass of a closed interval of radius `r` centred in `[0, 1]`. -/
noncomputable def conc (r : ℝ) (L : Law) : ℝ≥0∞ :=
  ⨆ v ∈ Icc (0 : ℝ) 1, ofLaw L (Icc (v - r) (v + r))

/-- The depth `m_q(k) = ⌈(k + q) / log_b a⌉`. -/
noncomputable def depth (a b : ℝ) (q k : ℕ) : ℕ := ⌈((k : ℝ) + q) / Real.logb b a⌉₊

/-- The data of the branch lemma. The point `x` has an atomless law on a compact interval, the
coordinate `y = c x + h` lies in `[0, 1)` and is atomless, the initial information `𝓕₀` contains
`c, h`, the law `lam m` is a version of the conditional law of the `m`-th greedy remainder of `y`
given `𝓕₀` and `m` digits, and `κ` is a regular conditional law given `x`. -/
structure Sampling {Ω : Type*} (𝓕₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (κ : Kernel ℝ Ω) (a b : ℝ)
    (f : ℝ → ℝ) (α β : ℝ) (x c h : Ω → ℝ) (lam : ℕ → Ω → Law) : Prop where
  one_lt_a : 1 < a
  one_lt_b : 1 < b
  contDiff : ContDiff ℝ 1 f
  deriv_ne : ∀ u, deriv f u ≠ 0
  measurable_x : Measurable x
  le : 𝓕₀ ≤ mΩ
  measurable_c : Measurable[𝓕₀] c
  measurable_h : Measurable[𝓕₀] h
  mem_x : ∀ ω, x ω ∈ Icc α β
  mem_c : ∀ ω, c ω ∈ Icc b⁻¹ 1
  mem_y : ∀ ω, coord c h x ω ∈ Ico (0 : ℝ) 1
  atomless_x : NullSingletonClass (P.map x)
  atomless_y : NullSingletonClass (P.map (coord c h x))
  disint : (P.map x) ⊗ₘ κ = P.map fun ω => (x ω, ω)
  law : ∀ m, IsCondLaw P (past 𝓕₀ a (coord c h x) m)
    (fun ω => (greedy a)^[m] (coord c h x ω)) (lam m)
  /-- The qualitative control of concentration of the conditional laws. -/
  diffuse : ∀ᵐ u ∂(P.map x), ∀ ε : ℝ, 0 < ε → Tendsto (fun L : ℕ => ⨆ q : ℕ, limsup (fun N : ℕ =>
    (N : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range N, κ u {ω | ENNReal.ofReal ε ≤
      conc (a * (b⁻¹) ^ L) (lam (depth a b q (k + 1)) ω)}) atTop) atTop (𝓝 0)

/-- A countable set of test points, dense in the unit interval and containing the left end point of
every greedy cylinder. -/
def tests (a : ℝ) : Set ℝ := Ico 0 1 ∩ (range ((↑) : ℚ → ℝ) ∪ range (val a))

lemma countable_tests (a : ℝ) : (tests a).Countable :=
  ((countable_range _).union (countable_range _)).mono inter_subset_right

instance (a : ℝ) : Countable (tests a) := (countable_tests a).to_subtype

section defs

variable {Ω : Type*} (a b : ℝ) (f : ℝ → ℝ) (c h x : Ω → ℝ)

/-- The map `f` in the grid coordinate. -/
noncomputable def pull (ω : Ω) (v : ℝ) : ℝ := f ((v - h ω) / c ω)

/-- The test points in the depth-`m` cylinder of the sampled point. -/
def tcyl (m : ℕ) (ω : Ω) : Set ℝ := {v ∈ tests a | digs a m v = digs a m (coord c h x ω)}

/-- The labels of the branches of the `k`-th iterate of `T_b` in the depth-`m` cylinder. -/
noncomputable def labels (k m : ℕ) (ω : Ω) : Set ℝ := (fun v => br b k (pull f c h ω v)) '' tcyl a c h x m ω

open Classical in
/-- The left end point of the branch with label `w` in the depth-`m` cylinder. -/
noncomputable def cut (k m : ℕ) (w : ℝ) (ω : Ω) : ℝ :=
  ⨅ v : tests a, if digs a m v = digs a m (coord c h x ω) ∧ br b k (pull f c h ω v) = w then (v : ℝ) else 1

end defs

namespace Sampling

variable {Ω : Type*} {𝓕₀ mΩ : MeasurableSpace Ω} {P : Measure Ω} {κ : Kernel ℝ Ω} {a b : ℝ}
  {f : ℝ → ℝ} {α β : ℝ} {x c h : Ω → ℝ} {lam : ℕ → Ω → Law}
  (H : Sampling 𝓕₀ P κ a b f α β x c h lam)
include H

lemma measurable_y : Measurable (coord c h x) :=
  ((H.measurable_c.mono H.le le_rfl).mul H.measurable_x).add (H.measurable_h.mono H.le le_rfl)

lemma c_pos (ω : Ω) : 0 < c ω :=
  (inv_pos.2 (by linarith [H.one_lt_b])).trans_le (H.mem_c ω).1

lemma inv_c_le (ω : Ω) : (c ω)⁻¹ ≤ b := by
  have hb : 0 < b := by linarith [H.one_lt_b]
  exact inv_le_of_inv_le₀ hb (H.mem_c ω).1

lemma pull_y (ω : Ω) : pull f c h ω (coord c h x ω) = f (x ω) := by
  have := (H.c_pos ω).ne'
  rw [pull, coord, add_sub_cancel_right, mul_div_cancel_left₀ _ this]

/-- Monotonicity of `f`. -/
lemma mono_or_anti : StrictMono f ∨ StrictAnti f := by
  have hc : Continuous (deriv f) := H.contDiff.continuous_deriv le_rfl
  by_cases h0 : 0 < deriv f 0
  · left
    refine strictMono_of_deriv_pos fun u => ?_
    by_contra hu
    have hu' : deriv f u < 0 := lt_of_le_of_ne (not_lt.1 hu) (H.deriv_ne u)
    obtain ⟨v, -, hv⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ u) (mem_univ 0)
      hc.continuousOn (continuousOn_const (c := (0 : ℝ))) hu'.le h0.le
    exact H.deriv_ne v hv
  · right
    have h0' : deriv f 0 < 0 := lt_of_le_of_ne (not_lt.1 h0) (H.deriv_ne 0)
    refine strictAnti_of_deriv_neg fun u => ?_
    by_contra hu
    have hu' : 0 < deriv f u := lt_of_le_of_ne (not_lt.1 hu) (H.deriv_ne u).symm
    obtain ⟨v, -, hv⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ 0) (mem_univ u)
      hc.continuousOn (continuousOn_const (c := (0 : ℝ))) h0'.le hu'.le
    exact H.deriv_ne v hv

lemma br_pull_mono (k : ℕ) (ω : Ω) :
    Monotone (fun v => br b k (pull f c h ω v)) ∨ Antitone fun v => br b k (pull f c h ω v) := by
  have hc := H.c_pos ω
  have h1 : Monotone fun v : ℝ => (v - h ω) / c ω := fun u v huv => by
    simp only; gcongr
  rcases H.mono_or_anti with hf | hf
  · exact Or.inl ((br_monotone H.one_lt_b k).comp (hf.monotone.comp h1))
  · exact Or.inr ((br_monotone H.one_lt_b k).comp_antitone (hf.antitone.comp_monotone h1))

/-- Uniform bounds for `f` and its derivative along the grid interval. -/
lemma exists_bounds : ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧ ∀ ω, (∀ v ∈ Icc (0 : ℝ) 1, |pull f c h ω v| ≤ M) ∧
    ∀ v ∈ Icc (0 : ℝ) 1, ∀ v' ∈ Icc (0 : ℝ) 1, |pull f c h ω v - pull f c h ω v'| ≤ K * |v - v'| := by
  have hb0 : 0 < b := by linarith [H.one_lt_b]
  have hc : Continuous (deriv f) := H.contDiff.continuous_deriv le_rfl
  have hd : Differentiable ℝ f := H.contDiff.differentiable one_ne_zero
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (α - b) (β + b))
    H.contDiff.continuous.continuousOn
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (α - b) (β + b))
    hc.continuousOn
  have hmem : ∀ ω, ∀ v ∈ Icc (0 : ℝ) 1, (v - h ω) / c ω ∈ Icc (α - b) (β + b) := fun ω v hv => by
    have h1 := H.mem_y ω
    have h2 := H.mem_x ω
    have h3 := H.c_pos ω
    have h4 := H.inv_c_le ω
    have e : (v - h ω) / c ω = x ω + (v - coord c h x ω) * (c ω)⁻¹ := by
      rw [coord]; field_simp; ring
    have h5 : |(v - coord c h x ω) * (c ω)⁻¹| ≤ b := by
      rw [abs_mul, abs_of_pos (inv_pos.2 h3)]
      have : |v - coord c h x ω| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hv.1, hv.2, h1.1, h1.2]
      calc _ ≤ 1 * (c ω)⁻¹ := by gcongr
        _ ≤ b := by rwa [one_mul]
    rw [e]
    rw [abs_le] at h5
    constructor <;> linarith [h2.1, h2.2, h5.1, h5.2]
  refine ⟨|M|, |K| * b, abs_nonneg _, by positivity, fun ω => ⟨fun v hv => ?_, fun v hv v' hv' => ?_⟩⟩
  · exact (hM _ (hmem ω v hv)).trans (le_abs_self _)
  · have h1 := (convex_Icc (α - b) (β + b)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := f)
      (C := |K|) (fun u _ => hd u) (fun u hu => (hK u hu).trans (le_abs_self _))
      (hmem ω v' hv') (hmem ω v hv)
    have e : (v - h ω) / c ω - (v' - h ω) / c ω = (v - v') * (c ω)⁻¹ := by ring
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 (H.c_pos ω))] at h1
    refine h1.trans ?_
    calc |K| * (|v - v'| * (c ω)⁻¹) ≤ |K| * (|v - v'| * b) := by gcongr; exact H.inv_c_le ω
      _ = _ := by ring

omit H in
lemma mem_tests {v : ℝ} (hv : v ∈ tests a) : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.1, hv.1.2.le⟩

/-- The left end point of the cylinder of the sampled point. -/
lemma left_mem (m : ℕ) (ω : Ω) : trunc a m (coord c h x ω) ∈ tcyl a c h x m ω := by
  have h1 := H.mem_y ω
  have h2 := trunc_mem H.one_lt_a m ⟨h1.1, h1.2.le⟩
  exact ⟨⟨⟨trunc_nonneg H.one_lt_a _ _, h2.1.trans_lt h1.2⟩, Or.inr ⟨_, rfl⟩⟩,
    digs_val H.one_lt_a m ⟨h1.1, h1.2.le⟩⟩

omit H in
lemma tcyl_anti {m m' : ℕ} (hm : m ≤ m') (ω : Ω) : tcyl a c h x m' ω ⊆ tcyl a c h x m ω := by
  rintro v ⟨h1, h2⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [digs_add, digs_add] at h2
  exact ⟨h1, (List.append_inj h2 (by simp)).1⟩

omit H in
lemma labels_anti (k : ℕ) {m m' : ℕ} (hm : m ≤ m') (ω : Ω) :
    labels a b f c h x k m' ω ⊆ labels a b f c h x k m ω := image_mono (tcyl_anti hm ω)

/-- Points of the cylinder lie in the interval given by its digits. -/
lemma tcyl_mem {m : ℕ} {ω : Ω} {v : ℝ} (hv : v ∈ tcyl a c h x m ω) :
    trunc a m (coord c h x ω) ≤ v ∧ v ≤ trunc a m (coord c h x ω) + (a⁻¹) ^ m := by
  have h1 := trunc_mem H.one_lt_a m (mem_tests hv.1)
  rwa [trunc, hv.2] at h1

lemma labels_nonempty (k m : ℕ) (ω : Ω) : (labels a b f c h x k m ω).Nonempty :=
  ⟨_, _, H.left_mem m ω, rfl⟩

/-- A finite set of labels that does not depend on the sample. -/
lemma exists_labels_subset (k : ℕ) : ∃ W : Finset ℝ, ∀ m ω, labels a b f c h x k m ω ⊆ W := by
  obtain ⟨M, K, -, -, hMK⟩ := H.exists_bounds
  refine ⟨(br_finite H.one_lt_b k M).toFinset, fun m ω => ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  rw [Finite.coe_toFinset]
  exact ⟨_, abs_le.1 ((hMK ω).1 v (mem_tests hv.1)), rfl⟩

lemma labels_finite (k m : ℕ) (ω : Ω) : (labels a b f c h x k m ω).Finite := by
  obtain ⟨W, hW⟩ := H.exists_labels_subset k
  exact W.finite_toSet.subset (hW m ω)

lemma one_le_ncard (k m : ℕ) (ω : Ω) : 1 ≤ (labels a b f c h x k m ω).ncard :=
  (Set.ncard_pos (H.labels_finite k m ω)).2 (H.labels_nonempty k m ω)

/-! ### Measurability -/

lemma measurable_br_pull (k m : ℕ) (v : ℝ) :
    Measurable[past 𝓕₀ a (coord c h x) m] fun ω => br b k (pull f c h ω v) := by
  have h1 : Measurable[𝓕₀] fun ω => (v - h ω) / c ω :=
    (measurable_const.sub H.measurable_h).div H.measurable_c
  exact ((measurable_br b k).comp (H.contDiff.continuous.measurable.comp h1)).mono le_sup_left le_rfl

omit H in
lemma measurableSet_digs_eq (m : ℕ) (v : ℝ) :
    MeasurableSet[past 𝓕₀ a (coord c h x) m] {ω | digs a m v = digs a m (coord c h x ω)} :=
  (le_sup_right : _ ≤ past 𝓕₀ a (coord c h x) m) _ ⟨{w | digs a m v = w}, trivial, rfl⟩

lemma measurableSet_mem_labels (k m : ℕ) (w : ℝ) :
    MeasurableSet[past 𝓕₀ a (coord c h x) m] {ω | w ∈ labels a b f c h x k m ω} := by
  have e : {ω | w ∈ labels a b f c h x k m ω} = ⋃ v : tests a,
      {ω | digs a m v = digs a m (coord c h x ω)} ∩ {ω | br b k (pull f c h ω v) = w} := by
    ext ω
    simp only [labels, tcyl, mem_ofPred_eq, mem_image, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨v, ⟨h1, h2⟩, h3⟩; exact ⟨⟨v, h1⟩, h2, h3⟩
    · rintro ⟨⟨v, h1⟩, h2, h3⟩; exact ⟨v, ⟨h1, h2⟩, h3⟩
  rw [e]
  refine MeasurableSet.iUnion fun v => (measurableSet_digs_eq m v).inter ?_
  exact H.measurable_br_pull k m v (measurableSet_singleton w)

lemma measurable_cut (k m : ℕ) (w : ℝ) :
    Measurable[past 𝓕₀ a (coord c h x) m] (cut a b f c h x k m w) := by
  classical
  refine Measurable.iInf fun v => Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_digs_eq m v).inter (H.measurable_br_pull k m v (measurableSet_singleton w))

open Classical in
/-- The number of branches as a finite sum of indicators. -/
lemma ncard_eq_sum {k : ℕ} {W : Finset ℝ} (hW : ∀ m ω, labels a b f c h x k m ω ⊆ W) (m : ℕ) (ω : Ω) :
    ((labels a b f c h x k m ω).ncard : ℝ)
      = ∑ w ∈ W, if w ∈ labels a b f c h x k m ω then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole, Set.ncard_eq_toFinset_card _ (H.labels_finite k m ω)]
  congr 2
  ext w
  simp only [Finite.mem_toFinset, Finset.mem_filter]
  exact ⟨fun h => ⟨hW m ω h, h⟩, fun h => h.2⟩

lemma measurable_ncard (k m : ℕ) : Measurable[past 𝓕₀ a (coord c h x) m]
    fun ω => ((labels a b f c h x k m ω).ncard : ℝ) := by
  classical
  obtain ⟨W, hW⟩ := H.exists_labels_subset k
  simp only [H.ncard_eq_sum hW]
  exact Finset.measurable_sum _ fun w _ =>
    Measurable.ite (H.measurableSet_mem_labels k m w) measurable_const measurable_const

end Sampling

end NormalityBeyondPisot
