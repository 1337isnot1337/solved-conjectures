import Conjectures.PisotRajchmanNormality.Bremont
import Conjectures.PisotRajchmanNormality.FullWords
import Conjectures.PisotRajchmanNormality.Homogeneous

/-!
# Counterexamples for every base that is not Pisot

For `b > 1` not Pisot and `d < 1`, long full words beginning with the digit zero give an atomless
Rajchman self-similar probability of dimension larger than `d` without any normal point in its
support.
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal BoundedContinuousFunction

namespace PisotRajchmanNormality

section

variable {b : ℝ} (hb : 1 < b)
include hb

lemma IsFull.iterate_add_le {n : ℕ} {u : ℝ} (h : IsFull b n u) {j : ℕ} (hj : j ≤ n) :
    (greedy b)^[j] u + (b⁻¹) ^ (n - j) ≤ 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact h.right_le
  have hin : 0 < (b⁻¹) ^ (n - j) := by positivity
  by_contra hc
  rw [not_le] at hc
  have h1 := (iterate_greedy_mem' b u hj0).2
  have h2 : (1 - (greedy b)^[j] u) / (b⁻¹) ^ (n - j) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hin.le, by rw [div_lt_one hin]; linarith⟩
  have h3 := h.affine j hj _ h2
  rw [mul_div_cancel₀ _ hin.ne'] at h3
  have h4 := (iterate_greedy_mem' b
    (u + (b⁻¹) ^ n * ((1 - (greedy b)^[j] u) / (b⁻¹) ^ (n - j))) hj0).2
  linarith

/-- The top part of the unit interval has positive probability. -/
lemma parry_Ioc_pos {c : ℝ} (hc : c < 1) : 0 < parry b (Set.Ioc c 1) := by
  refine pos_iff_ne_zero.2 fun h => ?_
  have h1 := absolutelyContinuous_parry hb h
  rw [Measure.restrict_apply' measurableSet_Icc] at h1
  have h2 : Set.Ioo (max 0 c) 1 ⊆ Set.Ioc c 1 ∩ Set.Icc 0 1 := fun y hy => by
    have h3 := max_lt_iff.1 hy.1
    exact ⟨⟨h3.2, hy.2.le⟩, h3.1.le, hy.2.le⟩
  have h3 := measure_mono_null h2 h1
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h3
  linarith [max_lt one_pos hc]

/-- A point whose forward orbit stays away from one is not normal. -/
lemma not_isNormal_of_orbit {x c : ℝ} (hc : 0 < c)
    (hx : ∀ n, 1 ≤ n → (greedy b)^[n] x ≤ 1 - c) : ¬ IsNormal b x := by
  intro h
  have hP := isProbabilityMeasure_parry hb
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => max 0 (min 1 (y - (1 - c)))) (by fun_prop) 1 fun y => by
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)
  have hf : ∀ y, f y = max 0 (min 1 (y - (1 - c))) := fun _ => rfl
  have h1 : ∀ N, avg (fun n => f ((greedy b)^[n] x)) N = 0 := by
    intro N
    unfold avg
    rw [sum_eq_zero, smul_zero]
    intro n hn
    rw [hf, max_eq_left]
    exact (min_le_right _ _).trans (by linarith [hx n (mem_Icc.1 hn).1])
  have h2 : ∫ y, f y ∂parry b = 0 :=
    tendsto_nhds_unique (h f) (tendsto_const_nhds.congr fun N => (h1 N).symm)
  have h3 : f =ᵐ[parry b] 0 := by
    refine (integral_eq_zero_iff_of_nonneg (fun y => ?_) (f.integrable _)).1 h2
    rw [hf]; exact le_max_left _ _
  refine (parry_Ioc_pos hb (sub_lt_self 1 hc)).ne' (measure_mono_null (fun y hy => ?_) h3)
  change ¬ f y = 0
  rw [hf]
  have : 0 < max 0 (min 1 (y - (1 - c))) :=
    lt_max_of_lt_right (lt_min one_pos (by linarith [hy.1]))
  exact this.ne'

/-- The left end points of the full cylinders of length `n + 1` that begin with the digit zero. -/
noncomputable def zeroPt (b : ℝ) (n : ℕ) (i : Fin (full b n).card) : ℝ :=
  b⁻¹ * ((full b n).equivFin.symm i : ℝ)

lemma isFull_zeroPt (n : ℕ) (i : Fin (full b n).card) : IsFull b (n + 1) (zeroPt b n i) := by
  have hv := ((full b n).equivFin.symm i).2
  refine (mem_full_iff hb).1 ((mem_full_succ hb).2 ⟨0, _, hv, ?_, by simp [zeroPt]⟩)
  have := ((mem_full_iff hb).1 hv).right_le
  push_cast; linarith

lemma separated_zeroPt {n : ℕ} (h2 : 2 ≤ (full b n).card) :
    Separated (full b n).card ((b⁻¹) ^ (n + 1)) (1 - b⁻¹) (zeroPt b n) := by
  have hb0 : 0 < b := by linarith
  have hbi : 0 < b⁻¹ := by positivity
  have hb1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  refine ⟨h2, by positivity, by linarith, by linarith, fun i j hij => ?_, fun i => ?_⟩
  · have hne : zeroPt b n i ≠ zeroPt b n j := fun h => hij <|
      (full b n).equivFin.symm.injective (Subtype.ext (mul_left_cancel₀ hbi.ne' h))
    have hi := isFull_zeroPt hb n i
    have hj := isFull_zeroPt hb n j
    rcases lt_or_gt_of_ne hne with h | h
    · have := full_separated hb hi hj h
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · have := full_separated hb hj hi h
      exact le_trans (by linarith) (le_abs_self _)
  · have hv := (mem_full_iff hb).1 ((full b n).equivFin.symm i).2
    refine ⟨mul_nonneg hbi.le hv.nonneg, ?_⟩
    have h1 := mul_le_mul_of_nonneg_left hv.right_le hbi.le
    have h3 : (b⁻¹) ^ (n + 1) * b⁻¹ ≤ (b⁻¹) ^ (n + 1) :=
      mul_le_of_le_one_right (by positivity) hb1.le
    rw [mul_add, ← pow_succ'] at h1
    change b⁻¹ * _ ≤ _
    linarith

/-- **Orbit exclusion.** All forward iterates of the coded points stay below one by a fixed
amount. -/
lemma orbit_le {n : ℕ} (h2 : 2 ≤ (full b n).card) (k : ℕ) :
    ∀ ω, (greedy b)^[k] (pt (fun _ => (b⁻¹) ^ (n + 1)) (zeroPt b n) ω)
      ≤ 1 - (b⁻¹) ^ (n + 1) * (1 - b⁻¹) := by
  have hS := separated_zeroPt hb h2
  have hb0 : 0 < b := by linarith
  have hbi : 0 < b⁻¹ := by positivity
  have hb1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ω
    set z := pt (fun _ => (b⁻¹) ^ (n + 1)) (zeroPt b n) fun i => ω (1 + i) with hz
    have hzm := hS.pt_mem fun i => ω (1 + i)
    rw [← hz, sub_sub_cancel] at hzm
    have hz1 : z ∈ Set.Ico (0 : ℝ) 1 := ⟨hzm.1, hzm.2.trans_lt hb1⟩
    have hF := isFull_zeroPt hb n (ω 0)
    have e : pt (fun _ => (b⁻¹) ^ (n + 1)) (zeroPt b n) ω
        = zeroPt b n (ω 0) + (b⁻¹) ^ (n + 1) * z := by
      rw [hS.pt_split ω 1, pow_one]; simp [trans, scale, hz]
    rw [e]
    rcases lt_or_ge k (n + 1) with hk | hk
    · rw [hF.affine k hk.le z hz1]
      have h3 := hF.iterate_add_le hb hk.le
      have h4 : (b⁻¹) ^ (n + 1) ≤ (b⁻¹) ^ (n + 1 - k) :=
        pow_le_pow_of_le_one hbi.le hb1.le (Nat.sub_le _ _)
      have h5 : 0 < (b⁻¹) ^ (n + 1 - k) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hzm.2 h5.le,
        mul_le_mul_of_nonneg_right h4 (sub_nonneg.2 hb1.le)]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [add_comm, Function.iterate_add_apply, hF.affine _ le_rfl z hz1, hF.last, Nat.sub_self,
        pow_zero, one_mul, zero_add]
      exact ih j (by omega) _

/-- Lower bound for the dimension in terms of the length of the words. -/
lemma le_simDim (n : ℕ) :
    1 - 1 / (n + 1 : ℝ) - Real.log (n + 1) / ((n + 1) * Real.log b)
      ≤ simDim (full b n).card ((b⁻¹) ^ (n + 1)) := by
  have hb0 : 0 < b := by linarith
  have hlb := Real.log_pos hb
  have h1 := le_card_full hb n
  have h2 : 0 < b ^ n / (n + 1 : ℝ) := by positivity
  have h3 := Real.log_le_log h2 h1
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at h3
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [simDim, ← inv_pow, inv_inv, Real.log_pow, le_div_iff₀ (by push_cast; positivity)]
  have e : (1 - 1 / (n + 1 : ℝ) - Real.log (n + 1) / ((n + 1) * Real.log b))
      * (((n + 1 : ℕ) : ℝ) * Real.log b) = n * Real.log b - Real.log (n + 1) := by
    push_cast; field_simp; ring
  rw [e]; exact h3

omit hb in
lemma tendsto_dim_bound (b : ℝ) :
    Tendsto (fun n : ℕ => 1 - 1 / (n + 1 : ℝ) - Real.log (n + 1) / ((n + 1) * Real.log b))
      atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h3 := (h2.comp h1).div_const (Real.log b)
  have h4 := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
  have h5 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h4).sub h3
  simp only [zero_div, sub_zero] at h5
  refine h5.congr fun n => ?_
  simp only [Function.comp, div_div]
  push_cast; rfl

end

/-- **Counterexamples for every base that is not Pisot.** The maps are `u ↦ ρ u + t j` with a
common ratio `0 < ρ < 1`; they carry the support to pairwise disjoint sets. The law is atomless
and Rajchman, and its dimension, which is also the dimension of its support, exceeds `d`. All
orbits of points of the support omit one interval `(c, 1]` of positive probability, and no point
of the support is normal in base `b`. -/
theorem exists_counterexample {b : ℝ} (hb : 1 < b) (hnp : ¬ IsPisot b) {d : ℝ} (hd : 0 < d)
    (hd1 : d < 1) :
    ∃ (M : ℕ) (μ : Measure ℝ) (p t : Fin M → ℝ) (ρ : ℝ), 0 < ρ ∧
      IsSelfSimilar μ p (fun _ => ρ) t ∧ NullSingletonClass μ ∧ IsRajchman μ ∧
      (Pairwise fun i j => Disjoint ((fun u => ρ * u + t i) '' μ.support)
        ((fun u => ρ * u + t j) '' μ.support)) ∧
      ENNReal.ofReal d < lawDim μ ∧ dimH μ.support = lawDim μ ∧
      (∃ c < 1, 0 < parry b (Set.Ioc c 1) ∧ ∀ x ∈ μ.support, ∀ n, (greedy b)^[n] x ≤ c) ∧
      ∀ x ∈ μ.support, ¬ IsNormal b x := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_dim_bound b).eventually (lt_mem_nhds hd1))
  obtain ⟨q, hq, hqP⟩ := exists_pow_not_isPisot hb hnp (N + 1)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ q)
  have hD : d < simDim (full b n).card ((b⁻¹) ^ (n + 1)) :=
    (hN n (by omega)).trans_le (le_simDim hb n)
  have hb0 : 0 < b := by linarith
  have h2 : 2 ≤ (full b n).card := by
    by_contra hc
    have h3 : (full b n).card = 0 ∨ (full b n).card = 1 := by omega
    have h4 : simDim (full b n).card ((b⁻¹) ^ (n + 1)) = 0 := by
      rcases h3 with h3 | h3 <;> simp [simDim, h3]
    linarith
  have hb1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  have hS := separated_zeroPt hb h2
  have hSS := hS.isSelfSimilar
  obtain ⟨hdim, hdim'⟩ := hS.dim_eq
  refine ⟨_, homLaw _ _ (zeroPt b n), _, zeroPt b n, (b⁻¹) ^ (n + 1), by positivity, hSS,
    hS.nullSingletonClass, ?_, hS.disjoint_images, ?_, hdim'.trans hdim.symm, ?_, ?_⟩
  · have hB : 1 < b ^ (n + 1) := one_lt_pow₀ hb (Nat.succ_ne_zero n)
    refine isRajchman_of_not_isPisot (β := b ^ (n + 1)) (by rw [← inv_pow]; exact hSS) hB hqP
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => ?_⟩
    have h3 := hS.gap ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
    rw [h, sub_self, abs_zero] at h3
    exact absurd h3 (not_le.2 hS.ratio_pos)
  · rw [hdim]; exact (ENNReal.ofReal_lt_ofReal_iff hS.simDim_pos).2 hD
  · have hc := sub_lt_self 1 (mul_pos hS.ratio_pos (sub_pos.2 hb1))
    refine ⟨_, hc, parry_Ioc_pos hb hc, ?_⟩
    rw [hS.support_eq]
    rintro _ ⟨ω, rfl⟩ k
    exact orbit_le hb h2 k ω
  · rw [hS.support_eq]
    rintro _ ⟨ω, rfl⟩
    exact not_isNormal_of_orbit hb (mul_pos hS.ratio_pos (sub_pos.2 hb1)) fun k _ =>
      orbit_le hb h2 k ω

end PisotRajchmanNormality
