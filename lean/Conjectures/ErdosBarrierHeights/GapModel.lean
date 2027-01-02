module

public import Conjectures.ErdosBarrierHeights.PoissonLocal
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The probability that one independent Poisson height wins by a margin

For independent Poisson variables `y_i`, `i ∈ I`, the event `box I k h c` says that the penalized
height `y_h - h` equals `k` and exceeds every other penalized height by more than `c`. At
`k = ⌊b + a x⌋` and `h = ⌈a v⌉` its probability times `a ^ 2` has lower limit at least
`exp (-(x + v)) exp (-exp (-x))`, the joint density of the limiting height and location.
-/

@[expose] public section

namespace ErdosBarrierHeights

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

/-- Quadratic lower bound for `1 - t` on `[0, 1/2]`. -/
theorem exp_neg_le_one_sub {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    Real.exp (-t - t ^ 2) ≤ 1 - t := by
  have h2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ t + t ^ 2 by positivity)
  have h3 : Real.exp (-t - t ^ 2) * Real.exp (t + t ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-t - t ^ 2)
  have h5 : 1 ≤ (1 - t) * (1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2) := by
    have h8 : 2 * t ≤ (1 - t) * (1 + t) ^ 2 := by nlinarith [mul_nonneg h0 (sq_nonneg t)]
    have h9 := mul_le_mul_of_nonneg_left h8 (sq_nonneg t)
    nlinarith
  have h6 : (1 - t) * (1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2) ≤ (1 - t) * Real.exp (t + t ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h7 : 1 ≤ (1 - t) * Real.exp (t + t ^ 2) := h5.trans h6
  nlinarith

theorem poisson_real_singleton (r : ℝ≥0) (n : ℕ) :
    (poissonMeasure r).real {n} = pmass r n := poissonMeasure_real_singleton r n

theorem pmass_add_le {lam : ℝ} (h0 : 0 ≤ lam) {K : ℕ} (hK : 0 < K) (n : ℕ) :
    pmass lam (K + n) ≤ pmass lam K * (lam / K) ^ n := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  induction n with
  | zero => simp
  | succ n ih =>
    have e : pmass lam (K + (n + 1)) = pmass lam (K + n) * (lam / ((K + n : ℕ) + 1)) := by
      unfold pmass
      rw [← add_assoc, Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
    rw [e, pow_succ, ← mul_assoc]
    have h1 : lam / ((K + n : ℕ) + 1) ≤ lam / K := by
      apply div_le_div_of_nonneg_left h0 hK'
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact mul_le_mul ih h1 (by positivity) (mul_nonneg (pmass_nonneg h0 K) (by positivity))

/-- The geometric tail bound beyond a threshold above the mean. -/
theorem poisson_tail_le (r : ℝ≥0) {K : ℕ} (hK : (r : ℝ) < K) (i : ℕ) :
    (poissonMeasure r).real (Ici (K + i)) ≤ pmass r K / (1 - r / K) * (r / K) ^ i := by
  have hK0 : (0 : ℝ) < K := r.coe_nonneg.trans_lt hK
  have hρ0 : 0 ≤ (r : ℝ) / K := by positivity
  have hρ1 : (r : ℝ) / K < 1 := (div_lt_one hK0).2 hK
  have hK1 : 0 < K := by exact_mod_cast hK0
  have hp := pmass_nonneg r.coe_nonneg K
  have hs : HasSum (fun n : ℕ => pmass r K * (r / K) ^ (i + n))
      (pmass r K / (1 - r / K) * (r / K) ^ i) := by
    have h := (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left (pmass r K * (r / K) ^ i)
    convert h using 1
    · ext n; rw [pow_add]; ring
    · rw [div_eq_mul_inv]; ring
  have hU : Ici (K + i) = ⋃ n : ℕ, ({K + i + n} : Set ℕ) := by
    ext m
    simp only [mem_Ici, mem_iUnion, mem_singleton_iff]
    exact ⟨fun h => ⟨m - (K + i), by omega⟩, fun ⟨n, hn⟩ => by omega⟩
  have h1 : poissonMeasure r (Ici (K + i)) ≤
      ENNReal.ofReal (pmass r K / (1 - r / K) * (r / K) ^ i) := by
    rw [hU, ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable]
    refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => ?_)
    rw [← ofReal_measureReal (measure_ne_top _ _), poisson_real_singleton]
    apply ENNReal.ofReal_le_ofReal
    rw [add_assoc]
    exact pmass_add_le r.coe_nonneg hK1 _
  refine ENNReal.toReal_le_of_le_ofReal ?_ h1
  have : 0 < 1 - (r : ℝ) / K := by linarith
  positivity

/-- `y_h - h = k`, and every other penalized height is smaller by more than `c`. -/
def box (I : Finset ℕ) (c k h : ℕ) : Set (↥I → ℕ) :=
  {y | (∃ hh : h ∈ I, y ⟨h, hh⟩ = k + h) ∧ ∀ i : ↥I, i.1 ≠ h → y i + c < k + i.1}

theorem box_disjoint (I : Finset ℕ) (c : ℕ) {k h k' h' : ℕ} (hne : (k, h) ≠ (k', h')) :
    Disjoint (box I c k h) (box I c k' h') := by
  rw [Set.disjoint_left]
  rintro y ⟨⟨hh, he⟩, ho⟩ ⟨⟨hh', he'⟩, ho'⟩
  by_cases e : h = h'
  · subst e
    exact hne (by rw [he] at he'; rw [Nat.add_right_cancel he'])
  · have h1 := ho ⟨h', hh'⟩ (fun h => e h.symm)
    have h2 := ho' ⟨h, hh⟩ e
    simp only at h1 h2
    omega

theorem box_mass_ge (I : Finset ℕ) (hI : ∀ i ∈ I, 1 ≤ i) (r : ℝ≥0) {c k h K : ℕ} (hh : h ∈ I)
    (hK : K + c = k) (hKr : (r : ℝ) < K) (hQ : pmass r K / (1 - r / K) ≤ 1 / 2) :
    pmass r (k + h) * Real.exp (-((1 + pmass r K / (1 - r / K)) *
      (pmass r K / (1 - r / K) * (r / K / (1 - r / K))))) ≤
    (Measure.pi (fun _ : ↥I => poissonMeasure r)).real (box I c k h) := by
  classical
  have hK0 : (0 : ℝ) < K := r.coe_nonneg.trans_lt hKr
  set ρ : ℝ := r / K with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := (div_lt_one hK0).2 hKr
  set Q := pmass r K / (1 - ρ) with hQd
  have hQ0 : 0 ≤ Q := div_nonneg (pmass_nonneg r.coe_nonneg K) (by linarith)
  set s : ↥I → Set ℕ := fun i => if i.1 = h then {k + h} else Iio (K + i.1) with hs
  have hbox : box I c k h = Set.pi univ s := by
    ext y
    simp only [box, mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies]
    constructor
    · rintro ⟨⟨_, he⟩, ho⟩ i
      simp only [hs]
      split_ifs with e
      · have : i = ⟨h, hh⟩ := Subtype.ext e
        rw [this]; exact he
      · have := ho i e; simp only [mem_Iio]; omega
    · intro H
      refine ⟨⟨hh, ?_⟩, fun i e => ?_⟩
      · have := H ⟨h, hh⟩; simpa [hs] using this
      · have := H i; simp only [hs, ite_eq_right e, mem_Iio] at this; omega
  have hval : ∀ i : ↥I, i.1 ≠ h → Real.exp (-((1 + Q) * (Q * ρ ^ i.1))) ≤
      (poissonMeasure r).real (s i) := by
    intro i e
    simp only [hs, ite_eq_right e]
    have h1 := poisson_tail_le r hKr i.1
    have h2 : (poissonMeasure r).real (Iio (K + i.1)) = 1 - (poissonMeasure r).real (Ici (K + i.1)) := by
      rw [← compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ]
    rw [h2]
    set q := Q * ρ ^ i.1 with hq
    have hq0 : 0 ≤ q := by positivity
    have hqQ : q ≤ Q := mul_le_of_le_one_right hQ0 (pow_le_one₀ hρ0 hρ1.le)
    have h3 := exp_neg_le_one_sub hq0 (hqQ.trans hQ)
    calc _ ≤ Real.exp (-q - q ^ 2) := by
          apply Real.exp_le_exp.2; nlinarith
      _ ≤ 1 - q := h3
      _ ≤ _ := by linarith
  rw [hbox, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  change _ ≤ ∏ i, (poissonMeasure r).real (s i)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨h, hh⟩ : ↥I))]
  have e1 : (poissonMeasure r).real (s ⟨h, hh⟩) = pmass r (k + h) := by
    simp only [hs, ite_true]; exact poisson_real_singleton r _
  rw [e1]
  refine mul_le_mul_of_nonneg_left ?_ (pmass_nonneg r.coe_nonneg _)
  have hgeo : ∑ i ∈ (Finset.univ : Finset ↥I).erase ⟨h, hh⟩, ρ ^ i.1 ≤ ρ / (1 - ρ) := by
    calc _ ≤ ∑ i : ↥I, ρ ^ i.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity
      _ = ∑ i ∈ I, ρ ^ i := Finset.sum_coe_sort I (fun i => ρ ^ i)
      _ ≤ ∑' n : ℕ, ρ ^ (n + 1) := by
          have hsum : Summable fun n : ℕ => ρ ^ (n + 1) :=
            (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hρ0 hρ1)
          have := hsum.sum_le_tsum (I.image (· - 1)) (fun n _ => by positivity)
          refine le_trans (le_of_eq ?_) this
          rw [Finset.sum_image]
          · exact Finset.sum_congr rfl fun i hi => by rw [Nat.sub_add_cancel (hI i hi)]
          · intro i hi j hj hij
            have := hI i hi; have := hI j hj
            simp only at hij; omega
      _ = ρ / (1 - ρ) := by
          simp_rw [pow_succ]
          rw [tsum_mul_right, tsum_geometric_of_lt_one hρ0 hρ1]
          field_simp
  calc _ ≤ ∏ i ∈ (Finset.univ : Finset ↥I).erase ⟨h, hh⟩, Real.exp (-((1 + Q) * (Q * ρ ^ i.1))) := by
        rw [← Real.exp_sum]
        apply Real.exp_le_exp.2
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have : (1 + Q) * (Q * ∑ i ∈ (Finset.univ : Finset ↥I).erase ⟨h, hh⟩, ρ ^ i.1) ≤
            (1 + Q) * (Q * (ρ / (1 - ρ))) := by gcongr
        linarith
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i hi =>
        hval i (fun e => (Finset.mem_erase.1 hi).1 (Subtype.ext e))

section

variable {ι : Type*} {l : Filter ι} {L : ι → ℝ} {r : ι → ℝ≥0}

/-- The ratio of consecutive masses at the threshold is `1 - (1 + o(1)) / a`. -/
theorem ratio_gap_tendsto (hL : Tendsto L l atTop)
    (hC : ∃ C : ℝ, ∀ᶠ i in l, |(r i : ℝ) - L i| ≤ C * Real.log (L i)) {K : ι → ℕ} {x : ℝ}
    (hK : Tendsto (fun i => ((K i : ℝ) - barrierCenter (L i)) / barrierScale (L i)) l (𝓝 x)) :
    Tendsto (fun i => (1 - (r i : ℝ) / K i) * barrierScale (L i)) l (𝓝 1) ∧
      (∀ᶠ i in l, (r i : ℝ) < K i) := by
  have hut := barrierRoot_tendsto hL
  have hui : Tendsto (fun i => (barrierRoot (L i))⁻¹) l (𝓝 0) := hut.inv_tendsto_atTop
  have hst : Tendsto (fun i => (√(L i))⁻¹) l (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hL).inv_tendsto_atTop
  have hrat := mean_ratio_tendsto hL hC
  have he := mean_error_mul_tendsto hL hC 0
  -- `(K - r) / √L / u → 1` and `K / L → 1`
  have h1 : Tendsto (fun i => 1 + ((K i : ℝ) - barrierCenter (L i)) / barrierScale (L i) *
      (barrierRoot (L i))⁻¹ * (barrierRoot (L i))⁻¹ -
      barrierRoot (L i) ^ 0 * ((r i : ℝ) - L i) / √(L i) * (barrierRoot (L i))⁻¹) l
      (𝓝 (1 + x * 0 * 0 - 0 * 0)) :=
    (((hK.mul hui).mul hui).const_add 1).sub (he.mul hui)
  have h2 : Tendsto (fun i => 1 + barrierRoot (L i) ^ 1 / √(L i) +
      ((K i : ℝ) - barrierCenter (L i)) / barrierScale (L i) *
      (barrierRoot (L i))⁻¹ * (√(L i))⁻¹) l (𝓝 (1 + 0 + x * 0 * 0)) :=
    ((root_pow_div_sqrt_tendsto hL 1).const_add 1).add ((hK.mul hui).mul hst)
  simp only [mul_zero, add_zero, sub_zero] at h1 h2
  have h3 := h1.div h2 one_ne_zero
  rw [div_one] at h3
  have hev : ∀ᶠ i in l, 0 < L i ∧ 0 < (K i : ℝ) ∧
      (K i : ℝ) - r i = √(L i) * barrierRoot (L i) * (1 + ((K i : ℝ) - barrierCenter (L i)) /
        barrierScale (L i) * (barrierRoot (L i))⁻¹ * (barrierRoot (L i))⁻¹ -
        barrierRoot (L i) ^ 0 * ((r i : ℝ) - L i) / √(L i) * (barrierRoot (L i))⁻¹) ∧
      (K i : ℝ) = L i * (1 + barrierRoot (L i) ^ 1 / √(L i) +
      ((K i : ℝ) - barrierCenter (L i)) / barrierScale (L i) *
      (barrierRoot (L i))⁻¹ * (√(L i))⁻¹) := by
    filter_upwards [hL.eventually_gt_atTop 0,
      h2.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)] with i h0 h4
    have hu := (barrierRoot_spec h0).1
    have hs0 : 0 < √(L i) := Real.sqrt_pos.2 h0
    have hLe : L i = √(L i) ^ 2 := (Real.sq_sqrt h0.le).symm
    have e : (K i : ℝ) = L i * (1 + barrierRoot (L i) ^ 1 / √(L i) +
      ((K i : ℝ) - barrierCenter (L i)) / barrierScale (L i) *
      (barrierRoot (L i))⁻¹ * (√(L i))⁻¹) := by
      unfold barrierScale barrierCenter
      generalize barrierRoot (L i) = u at *
      generalize √(L i) = s at *
      rw [hLe]
      field_simp
      ring
    refine ⟨h0, ?_, ?_, e⟩
    · rw [e]; exact mul_pos h0 h4
    · unfold barrierScale barrierCenter
      generalize barrierRoot (L i) = u at *
      generalize √(L i) = s at *
      rw [pow_zero]
      field_simp
      ring
  constructor
  · refine h3.congr' ?_
    filter_upwards [hev] with i ⟨h0, hK0, e1, e2⟩
    have hu := (barrierRoot_spec h0).1
    have hs0 : 0 < √(L i) := Real.sqrt_pos.2 h0
    have hLe : L i = √(L i) ^ 2 := (Real.sq_sqrt h0.le).symm
    have e3 : (1 - (r i : ℝ) / K i) = ((K i : ℝ) - r i) / K i := by field_simp
    have hB : 0 < 1 + barrierRoot (L i) ^ 1 / √(L i) +
      ((K i : ℝ) - barrierCenter (L i)) / barrierScale (L i) *
      (barrierRoot (L i))⁻¹ * (√(L i))⁻¹ := by
      by_contra! h
      nlinarith
    rw [e3]
    simp only [Pi.div_apply]
    generalize 1 + barrierRoot (L i) ^ 1 / √(L i) + ((K i : ℝ) - barrierCenter (L i)) /
      barrierScale (L i) * (barrierRoot (L i))⁻¹ * (√(L i))⁻¹ = B at *
    generalize 1 + ((K i : ℝ) - barrierCenter (L i)) /
        barrierScale (L i) * (barrierRoot (L i))⁻¹ * (barrierRoot (L i))⁻¹ -
        barrierRoot (L i) ^ 0 * ((r i : ℝ) - L i) / √(L i) * (barrierRoot (L i))⁻¹ = A at *
    rw [e1, e2]
    unfold barrierScale
    generalize barrierRoot (L i) = u at *
    generalize √(L i) = s at *
    rw [hLe]
    field_simp
  · filter_upwards [hev, h1.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)]
      with i ⟨h0, hK0, e1, e2⟩ h4
    have hu := (barrierRoot_spec h0).1
    have hs0 : 0 < √(L i) := Real.sqrt_pos.2 h0
    have := mul_pos (mul_pos hs0 hu) h4
    linarith

/-- The lower local limit for the winning event at scaled position `(x, v)`. -/
theorem box_local (hL : Tendsto L l atTop)
    (hC : ∃ C : ℝ, ∀ᶠ i in l, |(r i : ℝ) - L i| ≤ C * Real.log (L i))
    {I : ι → Finset ℕ} (hI : ∀ i, ∀ j ∈ I i, 1 ≤ j)
    {c k h : ι → ℕ} (hc : Tendsto (fun i => (c i : ℝ) / barrierScale (L i)) l (𝓝 0)) {x v : ℝ}
    (hk : Tendsto (fun i => ((k i : ℝ) - barrierCenter (L i)) / barrierScale (L i)) l (𝓝 x))
    (hh : Tendsto (fun i => (h i : ℝ) / barrierScale (L i)) l (𝓝 v))
    (hmem : ∀ᶠ i in l, h i ∈ I i) :
    ∃ g : ι → ℝ, Tendsto g l (𝓝 (Real.exp (-(x + v)) * Real.exp (-Real.exp (-x)))) ∧
      ∀ᶠ i in l, g i ≤ barrierScale (L i) ^ 2 *
        (Measure.pi (fun _ : ↥(I i) => poissonMeasure (r i))).real (box (I i) (c i) (k i) (h i)) := by
  have hat := barrierScale_tendsto hL
  -- `c ≤ k` eventually
  have hck : ∀ᶠ i in l, c i ≤ k i := by
    have h1 : Tendsto (fun i => ((k i : ℝ) - barrierCenter (L i)) / barrierScale (L i) -
        (c i : ℝ) / barrierScale (L i)) l (𝓝 (x - 0)) := hk.sub hc
    have h2 : Tendsto (fun i => √(L i) * barrierRoot (L i)) l atTop :=
      (Real.tendsto_sqrt_atTop.comp hL).atTop_mul_atTop₀ (barrierRoot_tendsto hL)
    filter_upwards [h1.eventually_const_lt (show x - 0 - 1 < x - 0 by linarith),
      (barrierRoot_tendsto hL).eventually_ge_atTop (|x| + 1), barrierRoot_tendsto hL
        |>.eventually_ge_atTop 1, hL.eventually_gt_atTop 0] with i h3 h4 h5 h0
    have ha := barrierScale_pos h0
    have hs0 : 0 < √(L i) := Real.sqrt_pos.2 h0
    rw [← sub_div, lt_div_iff₀ ha] at h3
    have h6 : barrierScale (L i) * (|x| + 1) ≤ √(L i) * barrierRoot (L i) := by
      have h7 : barrierScale (L i) ≤ √(L i) := div_le_self hs0.le h5
      gcongr
    have h8 : -(|x| + 1) ≤ x - 0 - 1 := by linarith [neg_abs_le x]
    have h9 : -(barrierScale (L i) * (|x| + 1)) ≤ (x - 0 - 1) * barrierScale (L i) := by nlinarith
    have : (c i : ℝ) ≤ k i := by unfold barrierCenter at h3; linarith
    exact_mod_cast this
  set K : ι → ℕ := fun i => k i - c i with hKd
  have hKt : Tendsto (fun i => ((K i : ℝ) - barrierCenter (L i)) / barrierScale (L i)) l (𝓝 x) := by
    have h1 := hk.sub hc
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hck] with i hi
    simp only [hKd]; rw [Nat.cast_sub hi]; ring
  obtain ⟨hgap, hlt⟩ := ratio_gap_tendsto hL hC hKt
  have hloc := local_limit hL hC hKt
  have hkh : Tendsto (fun i => (((k i + h i : ℕ) : ℝ) - barrierCenter (L i)) / barrierScale (L i)) l
      (𝓝 (x + v)) := (hk.add hh).congr fun i => by push_cast; ring
  have hloc2 := local_limit hL hC hkh
  have hai : Tendsto (fun i => (barrierScale (L i))⁻¹) l (𝓝 0) := hat.inv_tendsto_atTop
  set a : ι → ℝ := fun i => barrierScale (L i) with ha
  have hapos : ∀ᶠ i in l, 0 < a i := hat.eventually_gt_atTop 0
  -- `Q → 0` and the exponent
  have hQ : Tendsto (fun i => pmass (r i) (K i) / (1 - (r i : ℝ) / K i)) l (𝓝 0) := by
    have h1 := (hloc.mul hai).div hgap one_ne_zero
    rw [mul_zero, zero_div] at h1
    refine h1.congr' ?_
    filter_upwards [hapos] with i hi
    change barrierScale (L i) ^ 2 * _ * (barrierScale (L i))⁻¹ / (_ * barrierScale (L i)) = _
    have : 0 < barrierScale (L i) := hi
    rw [mul_comm (1 - _)]
    field_simp
  have hρ : Tendsto (fun i => (r i : ℝ) / K i) l (𝓝 1) := by
    have h1 := (hgap.mul hai).const_sub 1
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hapos] with i hi
    have : 0 < barrierScale (L i) := hi
    field_simp
    ring
  have hS : Tendsto (fun i => pmass (r i) (K i) / (1 - (r i : ℝ) / K i) *
      ((r i : ℝ) / K i / (1 - (r i : ℝ) / K i))) l (𝓝 (Real.exp (-x))) := by
    have h1 := (hloc.mul hρ).div (hgap.pow 2) (by norm_num)
    rw [mul_one, one_pow, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [hapos] with i hi
    have : 0 < barrierScale (L i) := hi
    change barrierScale (L i) ^ 2 * _ * _ / ((_ * barrierScale (L i)) ^ 2) = _
    rw [mul_pow, mul_comm ((1 - (r i : ℝ) / K i) ^ 2)]
    rw [mul_assoc, mul_div_mul_left _ _ (by positivity), div_mul_div_comm, sq]
  refine ⟨fun i => a i ^ 2 * (pmass (r i) (k i + h i) * Real.exp (-((1 + pmass (r i) (K i) /
    (1 - r i / K i)) * (pmass (r i) (K i) / (1 - r i / K i) * (r i / K i / (1 - r i / K i)))))),
    ?_, ?_⟩
  · have h1 := hloc2.mul ((Real.continuous_exp.tendsto _).comp (((hQ.const_add 1).mul hS).neg))
    rw [add_zero, one_mul] at h1
    exact h1.congr fun i => by simp only [Function.comp, ha]; ring
  · filter_upwards [hck, hlt, hmem, hQ.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)]
      with i h1 h2 h3 h4
    exact mul_le_mul_of_nonneg_left
      (box_mass_ge (I i) (hI i) (r i) h3 (Nat.sub_add_cancel h1) h2 h4) (sq_nonneg _)

end

end ErdosBarrierHeights
