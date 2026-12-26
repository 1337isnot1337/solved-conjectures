import Definitions.Def_Prove2MeMittagLefflerOrder

open MeasureTheory Set Filter Topology

noncomputable section

namespace Conjectures.FerreiraSimonStochastic


/-!
# A discrete approximation to the positive stable Laplace transform

For each of n independent draws use the uniform grid (1/n, ..., n).
Counting grid points below a threshold gives a truncated floor function.
Integrating that count against the exponential density recovers the gamma
factor, without any assumption about the existence of a Poisson process.
-/

open MeasureTheory Set Filter Topology

def jump (a u : ℝ) (n i : ℕ) : ℝ :=
  (u * n / ((i : ℝ) + 1)) ^ a⁻¹

private def count (n : ℕ) (x : ℝ) : ℝ :=
  ((min (n ^ 2) ⌊x * n⌋₊ : ℕ) : ℝ) / n

private theorem count_bounds (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    count n x ∈ Icc 0 x := by
  constructor
  · unfold count
    positivity
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [count] using hx
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ))).2
  exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))

private theorem count_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => count n x) atTop (𝓝 x) := by
  refine ((tendsto_nat_floor_mul_div_atTop hx).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with n hn
  have h : ⌊x * (n : ℝ)⌋₊ ≤ n ^ 2 := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_pow, sq]
    exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right hn (by positivity))
  simp [count, min_eq_right h]

private theorem gamma_limit {a c : ℝ} (ha : a < 1) (hc : 0 ≤ c) :
    Tendsto (fun n => ∫ t in Ioi (0 : ℝ), Real.exp (-t) * count n (c * t ^ (-a)))
      atTop (𝓝 (c * Real.Gamma (1 - a))) := by
  let g : ℝ → ℝ := fun t => Real.exp (-t) * (c * t ^ (-a))
  have he : g = fun t => c * (Real.exp (-t) * t ^ (1 - a - 1)) := by
    ext t
    rw [show 1 - a - 1 = -a by ring]
    unfold g
    ring
  have hi : IntegrableOn g (Ioi 0) := by
    rw [he]
    exact (Real.GammaIntegral_convergent (sub_pos.mpr ha)).const_mul c
  have hG : c * Real.Gamma (1 - a) = ∫ t in Ioi (0 : ℝ), g t := by
    rw [he, integral_const_mul, Real.Gamma_eq_integral (sub_pos.mpr ha)]
  rw [hG]
  refine tendsto_integral_of_dominated_convergence g ?_ hi ?_ ?_
  · intro n
    have hm : Measurable (fun k : ℕ => ((min (n ^ 2) k : ℕ) : ℝ) / n) :=
      measurable_of_countable _
    have hf : Measurable (Nat.floor : ℝ → ℕ) := (show Monotone (Nat.floor : ℝ → ℕ)
      from fun _ _ h => Nat.floor_mono h).measurable
    exact ((show Measurable (fun t : ℝ => Real.exp (-t)) by fun_prop).mul
      (hm.comp (hf.comp (show Measurable (fun t : ℝ => c * t ^ (-a) * n) by fun_prop)))).aestronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have h := count_bounds n (by positivity : 0 ≤ c * t ^ (-a))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h.1)]
    exact mul_le_mul_of_nonneg_left h.2 (Real.exp_pos _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    exact (count_limit (by positivity : 0 ≤ c * t ^ (-a))).const_mul _

private theorem jump_iff {a u t : ℝ} (ha : 0 < a) (hu : 0 < u)
    (ht : 0 < t) (n i j : ℕ) :
    t ≤ j * jump a u n i ↔ i < ⌊u * (j : ℝ) ^ a * t ^ (-a) * n⌋₊ := by
  change _ ↔ i + 1 ≤ _
  rw [Nat.le_floor_iff (by positivity), Nat.cast_add, Nat.cast_one,
      ← Real.rpow_le_rpow_iff ht.le (by unfold jump; positivity) ha,
      Real.mul_rpow (by positivity) (by unfold jump; positivity), jump,
      Real.rpow_inv_rpow (by positivity) ha.ne', Real.rpow_neg ht.le]
  have hi : 0 < (i : ℝ) + 1 := by positivity
  have ht0 : 0 < t ^ a := by positivity
  rw [← mul_div_assoc, le_div_iff₀ hi, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ ht0]
  ring_nf

private theorem count_eq {a u t : ℝ} (ha : 0 < a) (hu : 0 < u)
    (ht : 0 < t) (n j : ℕ) :
    Real.exp (-t) * count n (u * (j : ℝ) ^ a * t ^ (-a)) =
    (∑ i ∈ Finset.range (n ^ 2), (Ioc 0 (j * jump a u n i)).indicator
        (fun s => Real.exp (-s)) t) / n := by
  let k := ⌊u * (j : ℝ) ^ a * t ^ (-a) * n⌋₊
  have h : (Finset.range (n ^ 2)).filter (fun i => i < k) =
      Finset.range (min (n ^ 2) k) := by ext; simp
  change Real.exp (-t) * (((min (n ^ 2) k : ℕ) : ℝ) / n) = _
  rw [← mul_div_assoc]
  congr 1
  calc
    _ = ∑ i ∈ Finset.range (n ^ 2), Real.exp (-t) * (if i < k then 1 else 0) := by
      rw [← Finset.mul_sum, Finset.sum_boole, h, Finset.card_range]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp [Set.indicator, ht, jump_iff ha hu ht, k]

private theorem integral_atom {z : ℝ} (hz : 0 ≤ z) :
    (∫ t in Ioi (0 : ℝ), (Ioc 0 z).indicator (fun s => Real.exp (-s)) t) =
      1 - Real.exp (-z) := by
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le hz, ← intervalIntegral.integral_Ioi_sub_Ioi
        (integrableOn_exp_neg_Ioi 0) hz, integral_exp_neg_Ioi_zero, integral_exp_neg_Ioi]

def atom (a u : ℝ) (n i : ℕ) : ℝ := Real.exp (-(jump a u n i))

def gridMoment (a u : ℝ) (n j : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (n ^ 2), (atom a u n i) ^ j) / (n : ℝ)^2

private theorem moment_eq {a u : ℝ} (ha : 0 < a) (hu : 0 < u)
    {n : ℕ} (hn : n ≠ 0) (j : ℕ) :
    n * (gridMoment a u n j - 1) =
      -(∫ t in Ioi (0 : ℝ), Real.exp (-t) * count n (u * (j : ℝ) ^ a * t ^ (-a))) := by
  have he : (∫ t in Ioi (0 : ℝ), Real.exp (-t) * count n (u * (j : ℝ) ^ a * t ^ (-a))) =
      ∫ t in Ioi (0 : ℝ), (∑ i ∈ Finset.range (n ^ 2),
        (Ioc 0 (j * jump a u n i)).indicator (fun s => Real.exp (-s)) t) / n := by
    apply setIntegral_congr_fun measurableSet_Ioi
    exact fun _ ht => count_eq ha hu ht n j
  rw [he, integral_div, integral_finsetSum]
  · have h (i : ℕ) : (∫ t in Ioi (0 : ℝ),
          (Ioc 0 (j * jump a u n i)).indicator (fun s => Real.exp (-s)) t) =
          1 - (atom a u n i) ^ j := by
      rw [integral_atom (by unfold jump; positivity), atom, ← Real.exp_nat_mul, mul_neg]
    simp_rw [h]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_pow, mul_one, gridMoment]
    field_simp
    ring
  · intro i _
    exact (integrableOn_exp_neg_Ioi 0).integrable.indicator measurableSet_Ioc

/-- Convergence of every power moment of the product of n independent draws. -/
theorem grid_limit {a u : ℝ} (ha : 0 < a) (ha' : a < 1) (hu : 0 < u) (j : ℕ) :
    Tendsto (fun n => gridMoment a u n j ^ n) atTop
      (𝓝 (Real.exp (-(u * (j : ℝ) ^ a * Real.Gamma (1 - a))))) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) * (gridMoment a u n j - 1)) atTop
      (𝓝 (-(u * (j : ℝ) ^ a * Real.Gamma (1 - a)))) := by
    refine (gamma_limit ha' (by positivity : 0 ≤ u * (j : ℝ) ^ a)).neg.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact (moment_eq ha hu hn j).symm
  simpa only [add_sub_cancel] using Real.tendsto_one_add_pow_exp_of_tendsto
    (g := fun n => gridMoment a u n j - 1) h


/-! The grid approximations have a common finite probability space. At every
sample, the second product is either below the cutoff or bounded by the first. -/

open MeasureTheory Set Filter Topology

open Polynomial

private def samples (n : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun _ => Finset.range (n ^ 2))

private def path (a u : ℝ) {n : ℕ} (s : Fin n → ℕ) : ℝ :=
  ∏ i, atom a u n (s i)

def average (a u : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∑ s ∈ samples n, f (path a u s)) / ((n : ℝ)^2)^n

private theorem atom_mem (a : ℝ) {u : ℝ} (hu : 0 < u) (n i : ℕ) :
    atom a u n i ∈ Icc (0 : ℝ) 1 := by
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold jump; positivity))⟩

private theorem path_mem (a : ℝ) {u : ℝ} (hu : 0 < u) {n : ℕ} (s : Fin n → ℕ) :
    path a u s ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun i _ => (atom_mem a hu n (s i)).1),
    Finset.prod_le_one (fun i _ => (atom_mem a hu n (s i)).1)
      (fun i _ => (atom_mem a hu n (s i)).2)⟩

private theorem path_order {a b u : ℝ} (ha : 0 < a) (hab : a ≤ b) (hu : 0 < u)
    {n : ℕ} (hn : n ≠ 0) (s : Fin n → ℕ) :
    path b u s ≤ Real.exp (-1) ∨ path b u s ≤ path a u s := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  by_cases h : ∀ i, u * n / ((s i : ℝ) + 1) ≤ 1
  · right
    apply Finset.prod_le_prod (fun i _ => (atom_mem b hu n (s i)).1)
    intro i _
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (h i)
      (by simpa only [one_div] using (one_div_le_one_div_of_le ha hab))
  · push Not at h
    obtain ⟨i, hi⟩ := h
    left
    have hp : path b u s ≤ atom b u n (s i) := by
      simpa [path] using Finset.prod_le_prod_of_subset_of_le_one (f := fun k => atom b u n (s k))
        (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))
        (fun k _ => (atom_mem b hu n (s k)).1) (fun k _ _ => (atom_mem b hu n (s k)).2)
    exact hp.trans (Real.exp_le_exp.mpr (neg_le_neg (Real.one_le_rpow hi.le (by positivity))))

private theorem avg_pow (a u : ℝ) (n j : ℕ) :
    average a u n (fun x => x ^ j) = gridMoment a u n j ^ n := by
  unfold average gridMoment samples path
  rw [div_pow]
  congr 1
  simp_rw [← Finset.prod_pow]
  rw [← Finset.prod_univ_sum (κ := fun _ : Fin n => ℕ) (fun _ => Finset.range (n ^ 2))
    (fun _ i => atom a u n i ^ j)]
  simp

theorem avg_add (a u : ℝ) (n : ℕ) (f g : ℝ → ℝ) :
    average a u n (fun x => f x + g x) = average a u n f + average a u n g := by
  simp only [average, Finset.sum_add_distrib, add_div]

theorem avg_scale_pow (a u c : ℝ) (n j : ℕ) :
    average a u n (fun x => c * x ^ j) = c * gridMoment a u n j ^ n := by
  rw [← avg_pow]
  simp only [average, ← Finset.mul_sum, mul_div_assoc]

private theorem avg_const (a u c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    average a u n (fun _ => c) = c := by
  simpa [gridMoment, hn] using avg_scale_pow a u c n 0

/-- The inequality survives uniform approximation on the unit interval. -/
theorem compare_grid {a b u : ℝ} (ha : 0 < a) (hab : a ≤ b) (hu : 0 < u)
    {f : ℝ → ℝ} (hmono : Monotone f) (hzero : ∀ x ≤ Real.exp (-1), f x = 0)
    {p : ℝ[X]} {ε : ℝ} (hp : ∀ x ∈ Icc (0 : ℝ) 1, |p.eval x - f x| < ε)
    {n : ℕ} (hn : n ≠ 0) :
    average b u n p.eval ≤ average a u n p.eval + 2 * ε := by
  calc
    _ ≤ average a u n (fun x => p.eval x + 2 * ε) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum
      intro s _
      have hf : f (path b u s) ≤ f (path a u s) := by
        rcases path_order ha hab hu hn s with h | h
        · rw [hzero _ h, ← hzero 0 (Real.exp_pos _).le]
          exact hmono (path_mem a hu s).1
        · exact hmono h
      linarith [(abs_lt.mp (hp _ (path_mem a hu s))).1, (abs_lt.mp (hp _ (path_mem b hu s))).2]
    _ = _ := by rw [avg_add, avg_const _ _ _ hn]


/-! Continuous test functions for the scaled stable laws, via polynomial
approximation on the compact range of their exponential transforms. -/

open MeasureTheory Set Filter Topology

open Polynomial

/-- A positive stable law, specified by its defining Laplace transform. -/
def PositiveStable (a : ℝ) (μ : Measure ℝ) : Prop :=
  (∀ᵐ z ∂μ, 0 < z) ∧
  ∀ t : ℝ, 0 ≤ t → (∫ z, Real.exp (-(t * z)) ∂μ) = Real.exp (-(t ^ a))

def scale (a u : ℝ) : ℝ := (u * Real.Gamma (1 - a)) ^ a⁻¹

def project (a u z : ℝ) : ℝ := Real.exp (-(scale a u * z))

theorem project_cont (a u : ℝ) : Continuous (project a u) := by
  unfold project
  fun_prop

theorem scale_pos {a u : ℝ} (ha' : a < 1) (hu : 0 < u) : 0 < scale a u :=
  Real.rpow_pos_of_pos (mul_pos hu (Real.Gamma_pos_of_pos (sub_pos.mpr ha'))) _

variable {a b u : ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
private theorem project_mem (ha' : a < 1) (hu : 0 < u) (hμ : PositiveStable a μ) :
    ∀ᵐ z ∂μ, project a u z ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [hμ.1] with z hz
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_pos (scale_pos ha' hu) hz).le)⟩

private theorem test_integrable (ha' : a < 1) (hu : 0 < u) (hμ : PositiveStable a μ)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable (fun z => f (project a u z)) μ := by
  obtain ⟨c, hc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hf.norm.continuousOn
  apply (integrable_const c).mono' (hf.comp (project_cont a u)).aestronglyMeasurable
  filter_upwards [project_mem ha' hu hμ] with z hz
  exact hc (Set.mem_image_of_mem _ hz)

omit [IsProbabilityMeasure μ] in
private theorem project_moment (ha : 0 < a) (ha' : a < 1) (hu : 0 < u)
    (hμ : PositiveStable a μ) (j : ℕ) :
    (∫ z, (project a u z) ^ j ∂μ) =
      Real.exp (-(u * (j : ℝ) ^ a * Real.Gamma (1 - a))) := by
  have h := scale_pos ha' hu
  have hf : (fun z => (project a u z) ^ j) =
      fun z => Real.exp (-((j * scale a u) * z)) := by
    ext z
    rw [project, ← Real.exp_nat_mul, mul_neg, mul_assoc]
  rw [hf, hμ.2 _ (by positivity), Real.mul_rpow (by positivity) h.le, scale,
      Real.rpow_inv_rpow (mul_pos hu (Real.Gamma_pos_of_pos (sub_pos.mpr ha'))).le ha.ne']
  ring_nf

private theorem poly_limit (ha : 0 < a) (ha' : a < 1) (hu : 0 < u)
    (hμ : PositiveStable a μ) (p : ℝ[X]) :
    Tendsto (fun n => average a u n p.eval) atTop
      (𝓝 (∫ z, p.eval (project a u z) ∂μ)) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp_rw [Polynomial.eval_add, avg_add]
    rw [integral_add (test_integrable ha' hu hμ p.continuous)
        (test_integrable ha' hu hμ q.continuous)]
    exact ihp.add ihq
  | monomial j c =>
    simp_rw [Polynomial.eval_monomial, avg_scale_pow]
    rw [integral_const_mul, project_moment ha ha' hu hμ]
    exact (grid_limit ha ha' hu j).const_mul c

private theorem integral_error (ha' : a < 1) (hu : 0 < u) (hμ : PositiveStable a μ)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {ε : ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ g x + ε) :
    (∫ z, f (project a u z) ∂μ) ≤ (∫ z, g (project a u z) ∂μ) + ε := by
  have hg' := test_integrable ha' hu hμ hg
  calc
    _ ≤ ∫ z, g (project a u z) + ε ∂μ := by
      apply integral_mono_ae (test_integrable ha' hu hμ hf) (hg'.add (integrable_const ε))
      filter_upwards [project_mem ha' hu hμ] with z hz
      exact h _ hz
    _ = _ := by rw [integral_add hg' (integrable_const ε)]; simp

/-- Monotone continuous tests vanishing on the excluded half-line. -/
theorem test_comparison (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hu : 0 < u)
    (hμ : PositiveStable a μ) (hν : PositiveStable b ν)
    {f : ℝ → ℝ} (hf : Continuous f) (hmono : Monotone f)
    (hzero : ∀ x ≤ Real.exp (-1), f x = 0) :
    (∫ z, f (project b u z) ∂ν) ≤ ∫ z, f (project a u z) ∂μ := by
  by_contra! h
  let ε := ((∫ z, f (project b u z) ∂ν) - ∫ z, f (project a u z) ∂μ) / 5
  have he : 0 < ε := div_pos (sub_pos.mpr h) (by norm_num)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn ε he
  have hx := integral_error hb hu hν hf p.continuous
    (ε := ε) (fun x hx => by linarith [(abs_lt.mp (hp x hx)).1])
  have hy := integral_error (lt_of_le_of_lt hab hb) hu hμ p.continuous hf
    (ε := ε) (fun x hx => by linarith [(abs_lt.mp (hp x hx)).2])
  have hv := le_of_tendsto_of_tendsto
    (poly_limit (lt_of_lt_of_le ha hab) hb hu hν p)
    ((poly_limit ha (lt_of_le_of_lt hab hb) hu hμ p).add_const (2 * ε))
    ((eventually_ne_atTop 0).mono fun _ hn => compare_grid ha hab hu hmono hzero hp hn)
  dsimp [ε] at hx hy hv
  linarith


/-!
# Ferreira–Simon stochastic order

Remark 7(b), arXiv:2512.04940v1. The law of each positive stable variable
is specified by its Laplace transform. The proof compares the actual tail
probabilities on arbitrary pairs of such laws. Continuous increasing ramps
vanish at the threshold, so no regularity of the distribution function or
assumption about atoms is needed.
-/

open MeasureTheory Set Filter Topology

private def ramp (n : ℕ) (x : ℝ) : ℝ := max 0 (min 1 (n * (x - Real.exp (-1))))

private theorem ramp_mono (n : ℕ) : Monotone (ramp n) := by
  intro x y h
  unfold ramp
  gcongr

private theorem ramp_zero (n : ℕ) (x : ℝ) (h : x ≤ Real.exp (-1)) :
    ramp n x = 0 :=
  max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr h)))

private theorem ramp_cont (n : ℕ) : Continuous (ramp n) := by
  unfold ramp
  fun_prop

private theorem ramp_limit (x : ℝ) : Tendsto (fun n => ramp n x) atTop
    (𝓝 (if Real.exp (-1) < x then (1 : ℝ) else 0)) := by
  split_ifs with h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1 / (x - Real.exp (-1))))] with n hn
    have hh : 1 ≤ (n : ℝ) * (x - Real.exp (-1)) := (div_le_iff₀ (sub_pos.mpr h)).mp hn
    simp [ramp, min_eq_left hh]
  · simpa only [ramp_zero _ _ (not_lt.mp h)] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))

private theorem tail_iff {a u z : ℝ} (ha : 0 < a) (ha' : a < 1) (hu : 0 < u) (hz : 0 < z) :
    Real.exp (-1) < project a u z ↔ u < z ^ (-a) / Real.Gamma (1 - a) := by
  have hg := Real.Gamma_pos_of_pos (sub_pos.mpr ha')
  have hs := scale_pos ha' hu
  rw [project, Real.exp_lt_exp, neg_lt_neg_iff,
      ← Real.rpow_lt_rpow_iff (mul_pos hs hz).le zero_le_one ha,
      Real.one_rpow, Real.mul_rpow hs.le hz.le, scale,
      Real.rpow_inv_rpow (mul_pos hu hg).le ha.ne', lt_div_iff₀ hg,
      Real.rpow_neg hz.le, ← one_div, lt_div_iff₀ (by positivity)]

variable {a b u : ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem tail_limit (ha : 0 < a) (ha' : a < 1) (hu : 0 < u) (hμ : PositiveStable a μ) :
    Tendsto (fun n => ∫ z, ramp n (project a u z) ∂μ) atTop
      (𝓝 (μ.real {z | u < z ^ (-a) / Real.Gamma (1 - a)})) := by
  have hm : MeasurableSet {z : ℝ | u < z ^ (-a) / Real.Gamma (1 - a)} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [← integral_indicator_one hm]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const 1) ?_ ?_
  · exact fun n => ((ramp_cont n).comp (project_cont a u)).aestronglyMeasurable
  · intro n
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  · filter_upwards [hμ.1] with z hz
    simpa only [Set.indicator, mem_ofPred_eq, Pi.one_apply, tail_iff ha ha' hu hz] using
      ramp_limit (project a u z)

/-- Usual stochastic decrease of the normalized inverse stable variables,
for all positive parameters in the source interval and all real thresholds. -/
theorem stochastic_order (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hμ : PositiveStable a μ) (hν : PositiveStable b ν) (u : ℝ) :
    ν {z | u < z ^ (-b) / Real.Gamma (1 - b)} ≤
      μ {z | u < z ^ (-a) / Real.Gamma (1 - a)} := by
  rcases lt_or_ge 0 u with hu | hu
  · have h := le_of_tendsto_of_tendsto
      (tail_limit (lt_of_lt_of_le ha hab) hb hu hν)
      (tail_limit ha (lt_of_le_of_lt hab hb) hu hμ)
      (Eventually.of_forall fun n => test_comparison ha hab hb hu hμ hν
        (ramp_cont n) (ramp_mono n) (ramp_zero n))
    simpa using ENNReal.ofReal_le_ofReal h
  · calc
      _ ≤ ν univ := measure_mono (subset_univ _)
      _ = μ univ := by simp
      _ = _ := by
        apply measure_congr
        filter_upwards [hμ.1] with z hz
        have hp := hu.trans_lt (div_pos (Real.rpow_pos_of_pos hz (-a))
          (Real.Gamma_pos_of_pos (sub_pos.mpr (lt_of_le_of_lt hab hb))))
        exact propext ⟨fun _ => hp, fun _ => trivial⟩

/-- Equivalently, every tail probability is antitone on the open unit interval. -/
theorem inverse_stable_antitone (law : ℝ → Measure ℝ)
    (h : ∀ a ∈ Ioo (0 : ℝ) 1, IsProbabilityMeasure (law a) ∧ PositiveStable a (law a))
    (u : ℝ) :
    AntitoneOn (fun a => law a {z | u < z ^ (-a) / Real.Gamma (1 - a)}) (Ioo (0 : ℝ) 1) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · let := (h a ha).1
    let := (h b hb).1
    exact stochastic_order ha.1 hlt.le hb.2 (h a ha).2 (h b hb).2 u


end Conjectures.FerreiraSimonStochastic

namespace Prove2MeMittagLefflerOrder

open MeasureTheory

lemma stableLaw_positiveStable {a : ℝ} {μ : Measure ℝ} (h : StableLaw a μ) :
    Conjectures.FerreiraSimonStochastic.PositiveStable a μ := by
  constructor
  · rw [MeasureTheory.ae_iff]
    have hset : {z : ℝ | ¬ 0 < z} = Set.Iic 0 := by
      ext z
      simp
    rw [hset]
    exact h.1
  · intro t ht
    simpa [neg_mul] using h.2 t ht

end Prove2MeMittagLefflerOrder

theorem solution (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (μ ν : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (hμ : Prove2MeMittagLefflerOrder.StableLaw a μ)
    (hν : Prove2MeMittagLefflerOrder.StableLaw b ν) (z : ℝ) :
    Prove2MeMittagLefflerOrder.scaledTail b ν z ≤
      Prove2MeMittagLefflerOrder.scaledTail a μ z := by
  have hμ' := Prove2MeMittagLefflerOrder.stableLaw_positiveStable hμ
  have hν' := Prove2MeMittagLefflerOrder.stableLaw_positiveStable hν
  have h := Conjectures.FerreiraSimonStochastic.stochastic_order
    (a := a) (b := b) ha hab hb hμ' hν' z
  simpa [Prove2MeMittagLefflerOrder.scaledTail] using h
