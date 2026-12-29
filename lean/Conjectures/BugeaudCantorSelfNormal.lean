import Conjectures.BugeaudCantorSelfNormal.Parameter
import Conjectures.PisotRajchmanNormality.Mixing
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.CantorSet

/-!
# Self-normality for almost every Cantor parameter

For `b > 1` let `greedy b x = b x - ⌊b x⌋`, and let `parry b` be its absolutely continuous invariant
probability on `[0, 1]`, which exists and is unique (`existsUnique_parry`).

Let `ssLaw p r u` be the law of `∑ r ^ j * u (i_j)` for independent letters with positive
probabilities `p`, for at least two distinct translations `u i` such that the maps
`t ↦ r t + u i` preserve `[0, 1]`, and assume exponential separation `ExpSep r u`. For almost every
parameter `t` in an open interval, the orbit of the starting point is equidistributed for
`parry (b t)` in two settings:

* `parameter_theorem_variable_base`: `b` is continuously differentiable with nowhere zero
  derivative and the starting point is a continuously differentiable nondecreasing function of the
  base with values in `(0, 1]`;
* `parameter_theorem_fixed_base`: `b` is constant with `log b / log r` irrational and the starting
  point is continuously differentiable with nowhere zero derivative.

`cantor_self_normal` is the case of the Cantor probability with `b = 1 + t` and the starting point
`1`: every digit word `w` has the frequency `parry b (cyl b w)` in the greedy expansion of `1`.

The identification of the limits is `rigidity` for a fixed base. These results have the hypothesis
`ShmerkinConvolution`, which states Theorem 7.2 of P. Shmerkin, Ann. of Math. 189 (2019).
-/

open MeasureTheory Filter Topology Set PisotRajchmanNormality
open scoped ENNReal

namespace BugeaudCantorSelfNormal

/-! ### The invariant probability -/

/-- **Uniqueness of the absolutely continuous invariant probability.** -/
theorem eq_parry {b : ℝ} (hb : 1 < b) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Icc (0 : ℝ) 1)ᶜ = 0) (hac : ν ≪ volume) (hinv : ν.map (greedy b) = ν) :
    ν = parry b := by
  have hP := isProbabilityMeasure_parry hb
  have hc : ν ≪ unitVol := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h => ?_
    rw [Measure.restrict_apply hs] at h
    refine measure_mono_null (t := s ∩ Icc 0 1 ∪ (Icc 0 1)ᶜ) (fun x hx => ?_)
      (measure_union_null (hac h) hν)
    by_cases h1 : x ∈ Icc (0 : ℝ) 1
    exacts [Or.inl ⟨hx, h1⟩, Or.inr h1]
  let e := MeasurableEquiv.funUnique Unit ℝ
  have h1 : ∀ ρ : Measure ℝ, [SigmaFinite ρ] → (Measure.pi fun _ : Unit => ρ) = ρ.map e.symm :=
    fun ρ _ => (measurePreserving_funUnique ρ Unit).symm e |>.map_eq.symm
  have hν' : IsProbabilityMeasure (ν.map e.symm) :=
    (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).2 inferInstance
  have h2 : ν.map e.symm = parryPi fun _ : Unit => b := by
    refine eq_parryPi (fun _ => hb) ?_ ?_
    · rw [cubeVol, h1]; exact hc.map e.symm.measurable
    · have hcomm : prodGreedy (fun _ : Unit => b) ∘ e.symm = e.symm ∘ greedy b := rfl
      rw [Measure.map_map (measurable_prodGreedy _) e.symm.measurable, hcomm,
        ← Measure.map_map e.symm.measurable (measurable_greedy b), hinv]
  rw [parryPi, h1] at h2
  exact e.symm.map_measurableEquiv_injective h2

/-- **Existence and uniqueness of `P_b`.** For `b > 1` there is exactly one absolutely continuous
probability on `[0, 1]` that is invariant under `x ↦ b x - ⌊b x⌋`, and it is `parry b`. -/
theorem existsUnique_parry {b : ℝ} (hb : 1 < b) :
    (IsProbabilityMeasure (parry b) ∧ parry b (Icc (0 : ℝ) 1)ᶜ = 0 ∧ parry b ≪ volume ∧
      (parry b).map (greedy b) = parry b) ∧
    ∀ ν : Measure ℝ, IsProbabilityMeasure ν → ν (Icc (0 : ℝ) 1)ᶜ = 0 → ν ≪ volume →
      ν.map (greedy b) = ν → ν = parry b :=
  ⟨⟨isProbabilityMeasure_parry hb, parry_compl_Icc,
    (parry_absolutelyContinuous).trans Measure.restrict_le_self.absolutelyContinuous,
    (measurePreserving_greedy hb).map_eq⟩, fun _ _ => eq_parry hb⟩

/-! ### The parameter theorem -/

section

variable {m : ℕ} {p u : Fin m → ℝ} {r : ℝ}

lemma bounds_of_mapsTo (h : ∀ i, MapsTo (fun t => r * t + u i) (Icc 0 1) (Icc 0 1)) (i : Fin m) :
    0 ≤ u i ∧ r + u i ≤ 1 := by
  have h0 := (h i (left_mem_Icc.2 zero_le_one)).1
  have h1 := (h i (right_mem_Icc.2 zero_le_one)).2
  simp only [mul_zero, zero_add, mul_one] at h0 h1
  exact ⟨h0, h1⟩

/-- **Parameter theorem, variable base.** For almost every parameter `t` in the open interval `I`,
the orbit of `f (b t)` under `x ↦ b x - ⌊b x⌋` for `b = b t` is equidistributed for the absolutely
continuous invariant probability. -/
theorem parameter_theorem_variable_base (hSh : ShmerkinConvolution) (hp : Weights p) (hr0 : 0 < r)
    (hr1 : r < 1) (hm : 2 ≤ m) (hu : Function.Injective u)
    (hmaps : ∀ i, MapsTo (fun t => r * t + u i) (Icc 0 1) (Icc 0 1)) (hsep : ExpSep r u)
    {I : Set ℝ} (hIo : IsOpen I) (hIc : I.OrdConnected) {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b I)
    (hb1 : ∀ t ∈ I, 1 < b t) (hb' : ∀ t ∈ I, deriv b t ≠ 0) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (b '' I)) (hfm : MonotoneOn f (b '' I))
    (hfI : ∀ s ∈ b '' I, f s ∈ Ioc (0 : ℝ) 1) :
    ∀ᵐ t ∂(ssLaw p r u), t ∈ I →
      Equidistributes (fun n => (greedy (b t))^[n] (f (b t))) (parry (b t)) :=
  parameter_variable_base hp hr0 hr1 hm hu (bounds_of_mapsTo hmaps) hsep hSh hIo hIc hb hb1 hb' hf
    hfm hfI

/-- **Parameter theorem, fixed base.** For almost every parameter `t` in the open interval `I`, the
orbit of `x t` under `x ↦ b x - ⌊b x⌋` is equidistributed for the absolutely continuous invariant
probability. -/
theorem parameter_theorem_fixed_base (hSh : ShmerkinConvolution) (hp : Weights p) (hr0 : 0 < r)
    (hr1 : r < 1) (hm : 2 ≤ m) (hu : Function.Injective u)
    (hmaps : ∀ i, MapsTo (fun t => r * t + u i) (Icc 0 1) (Icc 0 1)) (hsep : ExpSep r u)
    {b : ℝ} (hb : 1 < b) (hirr : Irrational (Real.log b / Real.log r)) {I : Set ℝ}
    (hIo : IsOpen I) (hIc : I.OrdConnected) {x : ℝ → ℝ} (hx : ContDiffOn ℝ 1 x I)
    (hx' : ∀ t ∈ I, deriv x t ≠ 0) (hxI : ∀ t ∈ I, x t ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ t ∂(ssLaw p r u), t ∈ I →
      Equidistributes (fun n => (greedy b)^[n] (x t)) (parry b) :=
  parameter_fixed_base hp hr0 hr1 hm hu (bounds_of_mapsTo hmaps) hsep hSh hb hirr hIo hIc hx hx' hxI

end

/-! ### Frequencies of digit words -/

section

variable {b : ℝ} (hb : 1 < b)
include hb

/-- The boundary of a digit cylinder is null for the invariant probability. -/
theorem parry_frontier_cyl (w : List ℕ) : parry b (frontier (cyl b w)) = 0 :=
  parry_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
    ((ordConnected_cyl hb w).convex.addHaar_frontier volume)

omit hb in
/-- The first `n` digits written out. -/
lemma digs_eq_ofFn (n : ℕ) (x : ℝ) :
    digs b n x = List.ofFn fun i : Fin n => ⌊b * (greedy b)^[i] x⌋₊ := by
  induction n generalizing x with
  | zero => simp [digs]
  | succ n ih => rw [digs, ih, List.ofFn_succ]; simp [Function.iterate_succ_apply]

/-- **Frequencies of digit words.** If the orbit of `x` is equidistributed for the invariant
probability, then every word `w` occurs in the sequence of digits `d_j = ⌊b * T^(j-1) x⌋`, `j ≥ 1`,
with the frequency given by the probability of its cylinder. -/
theorem tendsto_freq {x : ℝ} (h : Equidistributes (fun n => (greedy b)^[n] x) (parry b))
    (w : List ℕ) :
    Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter fun j =>
      (List.ofFn fun i : Fin w.length => ⌊b * (greedy b)^[j - 1 + i] x⌋₊) = w).card : ℝ) / N) atTop
      (𝓝 ((parry b).real (cyl b w))) := by
  have hP := isProbabilityMeasure_parry hb
  have hm := measurableSet_cyl hb w
  have h1 := h.tendsto_of_ae_continuousAt (F := (cyl b w).indicator 1)
    (measurable_one.indicator hm) (by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (parry_frontier_cyl hb w)] with y hy
      exact continuousOn_const.continuousAt_indicator hy) (C := 1) fun y => by
        by_cases hy : y ∈ cyl b w <;> simp [hy]
  rw [integral_indicator_one hm] at h1
  let a : ℕ → ℝ := fun j => if (List.ofFn fun i : Fin w.length =>
    ⌊b * (greedy b)^[j - 1 + i] x⌋₊) = w then 1 else 0
  have ha : ∀ j, ‖a j‖ ≤ 1 := fun j => by simp only [a]; split_ifs <;> simp
  have h2 : ∀ N, avg (fun n => (cyl b w).indicator (1 : ℝ → ℝ) ((greedy b)^[n] x)) N
      = avg (fun n => a (n + 1)) N := fun N => avg_congr fun n hn => by
    have h3 : (List.ofFn fun i : Fin w.length => ⌊b * (greedy b)^[n + 1 - 1 + i] x⌋₊)
        = digs b w.length ((greedy b)^[n] x) := by
      rw [digs_eq_ofFn]
      congr 1; funext i
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel, add_comm]
    simp only [a, h3, indicator_apply, cyl, mem_ofPred_eq, iterate_greedy_mem' b x hn, true_and,
      Pi.one_apply]
  refine ((tendsto_avg_shift ha 1).1 (h1.congr h2)).congr fun N => ?_
  simp only [avg, a, Finset.sum_boole, smul_eq_mul]
  rw [div_eq_inv_mul]

end

/-! ### The Cantor probability -/

/-- The usual probability on the middle-third Cantor set, the law of `∑ 3 ^ (-j) * u (i_j)`,
`j ≥ 0`, for independent letters taking the translations `0` and `2 / 3` with probability `1 / 2`. -/
noncomputable def cantorLaw : Measure ℝ := ssLaw (fun _ : Fin 2 => 1 / 2) (1 / 3) ![0, 2 / 3]

lemma weights_half : Weights fun _ : Fin 2 => (1 / 2 : ℝ) :=
  ⟨fun _ => by norm_num, by simp⟩

lemma cantor_maps (i : Fin 2) :
    0 ≤ (![0, 2 / 3] : Fin 2 → ℝ) i ∧ 1 / 3 + (![0, 2 / 3] : Fin 2 → ℝ) i ≤ 1 := by
  fin_cases i <;> norm_num

lemma cantor_injective : Function.Injective (![0, 2 / 3] : Fin 2 → ℝ) := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num

lemma cantor_expSep : ExpSep (1 / 3) (![0, 2 / 3] : Fin 2 → ℝ) := by
  refine expSep_of_disjoint (by norm_num) (by norm_num) cantor_maps fun i j hij => ?_
  rw [Set.disjoint_left]
  rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
  fin_cases i <;> fin_cases j <;> norm_num at * <;> linarith

/-- The Cantor probability is a probability carried by the Cantor set. -/
theorem cantorLaw_cantorSet : IsProbabilityMeasure cantorLaw ∧ cantorLaw cantorSetᶜ = 0 := by
  have hP := weights_half.isProbabilityMeasure_code
  refine ⟨isProbabilityMeasure_ssLaw weights_half _ _, ?_⟩
  rw [cantorLaw, ssLaw_apply _ _ _ isClosed_cantorSet.measurableSet.compl]
  convert measure_empty (μ := codeLaw fun _ : Fin 2 => (1 / 2 : ℝ))
  refine eq_empty_of_forall_notMem fun ω hω => hω ?_
  have h : code (1 / 3) ![0, 2 / 3] ω
      = Real.ofDigits fun i => if ω i = 0 then (0 : Fin 3) else 2 := by
    refine tsum_congr fun i => ?_
    rw [Real.ofDigitsTerm]
    rcases Fin.exists_fin_two.1 ⟨ω i, rfl⟩ with h | h
    · simp [h]
    · simp [h, pow_succ]; ring
  rw [h]
  exact ofDigits_zero_two_sequence_mem_cantorSet fun n => by split_ifs <;> decide

/-- **Bugeaud, Problem 10.60.** For almost every `t` for the Cantor probability, the base
`b = 1 + t` is self-normal: the orbit of `1` under `x ↦ b x - ⌊b x⌋` is equidistributed for the absolutely
continuous invariant probability, and every digit word `w` occurs in the greedy expansion of `1`
with the frequency given by the probability of its cylinder. -/
theorem cantor_self_normal (hSh : ShmerkinConvolution) : ∀ᵐ t ∂cantorLaw, 1 < 1 + t ∧
    Equidistributes (fun n => (greedy (1 + t))^[n] 1) (parry (1 + t)) ∧
    ∀ w : List ℕ, Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter fun j =>
      (List.ofFn fun i : Fin w.length => ⌊(1 + t) * (greedy (1 + t))^[j - 1 + i] 1⌋₊) = w).card : ℝ)
        / N) atTop (𝓝 ((parry (1 + t)).real (cyl (1 + t) w))) := by
  have hr0 : (0 : ℝ) < 1 / 3 := by norm_num
  have hr1 : (1 / 3 : ℝ) < 1 := by norm_num
  have h1 := parameter_variable_base weights_half hr0 hr1 le_rfl cantor_injective cantor_maps
    cantor_expSep hSh (I := Ioo 0 1) isOpen_Ioo ordConnected_Ioo (b := fun t => 1 + t)
    (by fun_prop) (fun t ht => by linarith [ht.1]) (fun t _ => by simp) (f := fun _ => 1)
    contDiffOn_const monotoneOn_const (fun _ _ => by simp)
  have h2 : ∀ᵐ t ∂cantorLaw, t ∈ Ioo (0 : ℝ) 1 := by
    refine ae_ssLaw weights_half hr0 hr1 _ ?_
    filter_upwards [ae_code_notMem weights_half hr0 hr1 le_rfl cantor_injective
      (E := {0, 1}) (by simp)] with ω hω
    have h3 := code_mem hr0 hr1 _ cantor_maps ω
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hω
    exact ⟨lt_of_le_of_ne h3.1 (Ne.symm hω.1), lt_of_le_of_ne h3.2 hω.2⟩
  filter_upwards [h1, h2] with t ht htI
  have hb : 1 < 1 + t := by linarith [htI.1]
  exact ⟨hb, ht htI, tendsto_freq hb (ht htI)⟩

/-! ### The definition in Bugeaud's book -/

/-- The digit `a_(j+1) = ⌊b * T^j x⌋` of the greedy expansion of `x` in base `b`. -/
noncomputable def digit (b x : ℝ) (j : ℕ) : ℕ := ⌊b * (greedy b)^[j] x⌋₊

/-- Self-normality as in Definitions 9.18 and 9.19 of Bugeaud's book: for every word `w` of length
`m`, the number of `j` with `0 ≤ j ≤ N - m` and `a_(j+1) … a_(j+m) = w` for the digits `a` of `1`,
divided by `N`, tends to the probability of the points of `[0, 1]` whose expansion starts with
`w`. -/
def SelfNormal (b : ℝ) : Prop :=
  ∀ w : List ℕ, Tendsto (fun N : ℕ => (((Finset.range (N + 1 - w.length)).filter fun j =>
    (List.ofFn fun i : Fin w.length => digit b 1 (j + i)) = w).card : ℝ) / N) atTop
      (𝓝 ((parry b).real {x | x ∈ Icc (0 : ℝ) 1 ∧
        (List.ofFn fun i : Fin w.length => digit b x i) = w}))

/-- Equidistribution of the orbit of `1` gives self-normality. -/
theorem selfNormal_of_equidistributes {b : ℝ} (hb : 1 < b)
    (h : Equidistributes (fun n => (greedy b)^[n] 1) (parry b)) : SelfNormal b := by
  intro w
  have hset : (parry b).real {x | x ∈ Icc (0 : ℝ) 1 ∧
      (List.ofFn fun i : Fin w.length => digit b x i) = w} = (parry b).real (cyl b w) := by
    refine measureReal_congr ?_
    have h1 : parry b {1} = 0 := parry_absolutelyContinuous.trans
      Measure.restrict_le_self.absolutelyContinuous (measure_singleton 1)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with x hx
    refine propext (and_congr ⟨fun h2 => ⟨h2.1, lt_of_le_of_ne h2.2 hx⟩,
      fun h2 => ⟨h2.1, h2.2.le⟩⟩ ?_)
    rw [digs_eq_ofFn]; rfl
  rw [hset]
  have h1 := (tendsto_freq hb h w).comp (tendsto_atTop_mono
    (fun N => (by omega : N - w.length ≤ N + 1 - w.length)) (tendsto_sub_atTop_nat w.length))
  have h2 : Tendsto (fun N : ℕ => ((N + 1 - w.length : ℕ) : ℝ) / N) atTop (𝓝 1) := by
    have h3 : Tendsto (fun N : ℕ => 1 + (1 - (w.length : ℝ)) / N) atTop (𝓝 1) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 - (w.length : ℝ))).const_add 1
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop (w.length + 1)] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by
      have : N ≠ 0 := by omega
      exact_mod_cast this
    rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring
  have h4 := h1.mul h2
  rw [mul_one] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop (w.length + 1)] with N hN
  have hK : ((N + 1 - w.length : ℕ) : ℝ) ≠ 0 := by
    have : N + 1 - w.length ≠ 0 := by omega
    exact_mod_cast this
  simp only [Function.comp]
  rw [div_mul_div_cancel₀ hK]
  refine congrArg (fun k : ℕ => (k : ℝ) / N) ?_
  refine Finset.card_bij' (fun j _ => j - 1) (fun j _ => j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hj
    have h7 := Finset.mem_Icc.1 h5
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h6⟩
  · intro j hj
    obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hj
    have h7 := Finset.mem_range.1 h5
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 (by omega), h6⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    omega
  · intro j _
    exact Nat.add_sub_cancel j 1

/-- **Bugeaud, Problem 10.60**, in the wording of the book: `1 + t` is self-normal for almost every
`t` for the Cantor probability. -/
theorem ae_selfNormal (hSh : ShmerkinConvolution) : ∀ᵐ t ∂cantorLaw, SelfNormal (1 + t) := by
  filter_upwards [cantor_self_normal hSh] with t ht
  exact selfNormal_of_equidistributes ht.1 ht.2.1

end BugeaudCantorSelfNormal
