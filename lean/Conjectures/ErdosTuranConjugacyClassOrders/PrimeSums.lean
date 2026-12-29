import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sums of monotone functions over the primes
-/

open Real Filter Topology MeasureTheory intervalIntegral

namespace ErdosTuranConjugacyClassOrders

/-- The prime number theorem with remainder: `π(u) = ∫_2^u ds / log s + O(u / (log u)^3)`. -/
def PrimeCountingRemainder : Prop :=
  ∃ C : ℝ, ∀ u : ℝ, 2 ≤ u →
    |(Nat.primeCounting ⌊u⌋₊ : ℝ) - ∫ s in (2 : ℝ)..u, 1 / log s| ≤ C * u / log u ^ 3

/-- The error in the prime number theorem. -/
noncomputable def pntErr (u : ℝ) : ℝ :=
  (Nat.primeCounting ⌊u⌋₊ : ℝ) - ∫ s in (2 : ℝ)..u, 1 / log s

/-- The primes in `(a, b]`. -/
noncomputable def primesIoc (a b : ℝ) : Finset ℕ := (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime

lemma mem_primesIoc {a b : ℝ} (ha : 0 ≤ a) {p : ℕ} :
    p ∈ primesIoc a b ↔ a < p ∧ (p : ℝ) ≤ b ∧ p.Prime := by
  rw [primesIoc, Finset.mem_filter, Finset.mem_Ioc, Nat.floor_lt ha, and_assoc]
  refine and_congr_right fun h => ?_
  have h0 : p ≠ 0 := by rintro rfl; norm_num at h; linarith
  rw [Nat.le_floor_iff' h0]

lemma cont_inv_log {a b : ℝ} (ha : 2 ≤ a) : ContinuousOn (fun s : ℝ => 1 / log s) (Set.Icc a b) :=
  fun s hs => by
    have h1 : s ≠ 0 := by linarith [hs.1]
    have h2 : log s ≠ 0 := (log_pos (by linarith [hs.1])).ne'
    exact (continuousAt_const.div (continuousAt_log h1) h2).continuousWithinAt

lemma int_inv_log {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun s : ℝ => 1 / log s) volume a b :=
  (cont_inv_log (a := min a b) (le_min ha hb)).intervalIntegrable

lemma hasDeriv_li {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun u => ∫ s in (2 : ℝ)..u, 1 / log s) (1 / log u) u := by
  have h1 : u ≠ 0 := by linarith
  have h2 : log u ≠ 0 := (log_pos (by linarith)).ne'
  refine integral_hasDerivAt_right (int_inv_log le_rfl hu.le) ?_
    (continuousAt_const.div (continuousAt_log h1) h2)
  refine ContinuousOn.stronglyMeasurableAtFilter (s := Set.Ioi 2) isOpen_Ioi (fun s hs => ?_) u hu
  have h1 : s ≠ 0 := by linarith [Set.mem_Ioi.1 hs]
  have h2 : log s ≠ 0 := (log_pos (by linarith [Set.mem_Ioi.1 hs])).ne'
  exact (continuousAt_const.div (continuousAt_log h1) h2).continuousWithinAt

/-- Abel summation against the logarithmic integral for a monotone or antitone weight. -/
theorem prime_sum_compare {a b M : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hf : ∀ u ∈ Set.Icc a b, HasDerivAt f (f' u) u) (hf' : ContinuousOn f' (Set.Icc a b))
    (h0a : 0 ≤ f a) (h0b : 0 ≤ f b)
    (hs : (∀ u ∈ Set.Icc a b, 0 ≤ f' u) ∨ (∀ u ∈ Set.Icc a b, f' u ≤ 0))
    (hM : ∀ u ∈ Set.Icc a b, |pntErr u| ≤ M) :
    |∑ p ∈ primesIoc a b, f p - ∫ u in a..b, f u / log u| ≤ 2 * M * (f a + f b) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a ⟨le_rfl, hab⟩)
  have hcf : ContinuousOn f (Set.Icc a b) := fun u hu => (hf u hu).continuousAt.continuousWithinAt
  have hder : ∀ u ∈ Set.Icc a b, deriv f u = f' u := fun u hu => (hf u hu).deriv
  have hintf' : IntervalIntegrable f' volume a b := by
    apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hab]
  have hintd : IntegrableOn (deriv f) (Set.Icc a b) :=
    (hf'.integrableOn_Icc).congr_fun (fun u hu => (hder u hu).symm) measurableSet_Icc
  have hcount : ∀ m : ℕ, ∑ k ∈ Finset.Icc 0 m, (if k.Prime then (1 : ℝ) else 0) =
      Nat.primeCounting m := fun m => by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, Finset.sum_boole]
    congr 3
    ext k; simp
  have habel := sum_mul_eq_sub_sub_integral_mul (fun k : ℕ => if k.Prime then (1 : ℝ) else 0)
    (by linarith : (0 : ℝ) ≤ a) hab (fun u hu => (hf u hu).differentiableAt) hintd
  simp_rw [hcount] at habel
  have e1 : ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k * (if k.Prime then (1 : ℝ) else 0) =
      ∑ p ∈ primesIoc a b, f p := by
    rw [primesIoc, Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  rw [e1, ← integral_of_le hab] at habel
  set li : ℝ → ℝ := fun u => ∫ s in (2 : ℝ)..u, 1 / log s with hli
  have hlic : ContinuousOn li (Set.Icc a b) := by
    have h := continuousOn_primitive_interval' (int_inv_log (a := 2) (b := b) le_rfl (ha.trans hab))
      (a := 2) Set.left_mem_uIcc
    rw [Set.uIcc_of_le (ha.trans hab)] at h
    exact h.mono (Set.Icc_subset_Icc_left ha)
  have hparts : ∫ u in a..b, f u / log u = f b * li b - f a * li a - ∫ u in a..b, f' u * li u := by
    have h := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := a) (b := b) (u := f) (v := li)
      (u' := f') (v' := fun u => 1 / log u) (by rwa [Set.uIcc_of_le hab])
      (by rwa [Set.uIcc_of_le hab]) (fun u hu => hf u (by
        rw [min_eq_left hab, max_eq_right hab] at hu; exact Set.Ioo_subset_Icc_self hu))
      (fun u hu => hasDeriv_li (by rw [min_eq_left hab] at hu; linarith [hu.1]))
      hintf' (int_inv_log ha (ha.trans hab))
    rw [← h]
    exact integral_congr fun u _ => by simp [div_eq_mul_inv]
  have hπ : Monotone fun u : ℝ => (Nat.primeCounting ⌊u⌋₊ : ℝ) := fun u v h =>
    Nat.cast_le.2 (Nat.monotone_primeCounting (Nat.floor_le_floor h))
  have hi1 : IntervalIntegrable (fun u => f' u * (Nat.primeCounting ⌊u⌋₊ : ℝ)) volume a b :=
    (hπ.intervalIntegrable).continuousOn_mul (by rwa [Set.uIcc_of_le hab])
  have hi2 : IntervalIntegrable (fun u => f' u * li u) volume a b := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hab]; exact hf'.mul hlic
  have e2 : ∫ u in a..b, deriv f u * (Nat.primeCounting ⌊u⌋₊ : ℝ) =
      ∫ u in a..b, f' u * (Nat.primeCounting ⌊u⌋₊ : ℝ) := integral_congr fun u hu => by
    rw [Set.uIcc_of_le hab] at hu; simp only [hder u hu]
  have key : ∑ p ∈ primesIoc a b, f p - ∫ u in a..b, f u / log u =
      f b * pntErr b - f a * pntErr a - ∫ u in a..b, f' u * pntErr u := by
    rw [habel, hparts, e2]
    have : ∫ u in a..b, f' u * pntErr u =
        (∫ u in a..b, f' u * (Nat.primeCounting ⌊u⌋₊ : ℝ)) - ∫ u in a..b, f' u * li u := by
      rw [← integral_sub hi1 hi2]
      exact integral_congr fun u _ => by simp only [pntErr, hli]; ring
    rw [this]; simp only [pntErr, hli]; ring
  have hftc : ∫ u in a..b, f' u = f b - f a :=
    integral_eq_sub_of_hasDerivAt (fun u hu => hf u (by rwa [Set.uIcc_of_le hab] at hu)) hintf'
  have hI : |∫ u in a..b, f' u * pntErr u| ≤ M * (f a + f b) := by
    have h1 : ‖∫ u in a..b, f' u * pntErr u‖ ≤ ∫ u in a..b, |f' u| * M := by
      refine norm_integral_le_of_norm_le hab ?_ (hintf'.abs.mul_const M)
      refine Filter.Eventually.of_forall fun u hu => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM u (Set.Ioc_subset_Icc_self hu)) (abs_nonneg _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const] at h1
    have h2 : ∫ u in a..b, |f' u| ≤ f a + f b := by
      rcases hs with h | h
      · rw [integral_congr (g := f') fun u hu => by
          rw [Set.uIcc_of_le hab] at hu; exact abs_of_nonneg (h u hu), hftc]
        linarith
      · rw [integral_congr (g := fun u => - f' u) fun u hu => by
          rw [Set.uIcc_of_le hab] at hu; exact abs_of_nonpos (h u hu),
          intervalIntegral.integral_neg, hftc]
        linarith
    nlinarith
  rw [key]
  have h3 : |f b * pntErr b| ≤ f b * M := by
    rw [abs_mul, abs_of_nonneg h0b]; exact mul_le_mul_of_nonneg_left (hM b ⟨hab, le_rfl⟩) h0b
  have h4 : |f a * pntErr a| ≤ f a * M := by
    rw [abs_mul, abs_of_nonneg h0a]; exact mul_le_mul_of_nonneg_left (hM a ⟨le_rfl, hab⟩) h0a
  rw [abs_le] at *
  constructor <;> nlinarith [hI.1, hI.2, h3.1, h3.2, h4.1, h4.2]

/-- Comparison with an approximate antiderivative. -/
lemma integral_near {a b ρ : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hρ : 0 ≤ ρ) {f H r : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf0 : ∀ u ∈ Set.Icc a b, 0 ≤ f u)
    (hH : ∀ u ∈ Set.Icc a b, HasDerivAt H (f u / log u * (1 + r u)) u)
    (hr : ContinuousOn r (Set.Icc a b)) (hr0 : ∀ u ∈ Set.Icc a b, 0 ≤ r u ∧ r u ≤ ρ) :
    |(∫ u in a..b, f u / log u) - (H b - H a)| ≤ ρ * (H b - H a) := by
  have hc : ContinuousOn (fun u => f u / log u) (Set.Icc a b) := by
    refine (hf.mul (cont_inv_log ha)).congr fun u _ => ?_
    simp [div_eq_mul_inv]
  have hg0 : ∀ u ∈ Set.Icc a b, 0 ≤ f u / log u := fun u hu =>
    div_nonneg (hf0 u hu) (log_pos (by linarith [hu.1])).le
  have hc2 : ContinuousOn (fun u => f u / log u * (1 + r u)) (Set.Icc a b) :=
    hc.mul (continuousOn_const.add hr)
  have hc3 : ContinuousOn (fun u => f u / log u * r u) (Set.Icc a b) := hc.mul hr
  have hi : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc a b) → IntervalIntegrable g volume a b :=
    fun g hg => by apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hab]
  have h1 : ∫ u in a..b, f u / log u * (1 + r u) = H b - H a :=
    integral_eq_sub_of_hasDerivAt (fun u hu => hH u (by rwa [Set.uIcc_of_le hab] at hu)) (hi _ hc2)
  have h2 : ∫ u in a..b, f u / log u * (1 + r u) =
      (∫ u in a..b, f u / log u) + ∫ u in a..b, f u / log u * r u := by
    rw [← intervalIntegral.integral_add (hi _ hc) (hi _ hc3)]
    exact integral_congr fun u _ => by ring
  have h3 : 0 ≤ ∫ u in a..b, f u / log u * r u :=
    integral_nonneg hab fun u hu => mul_nonneg (hg0 u hu) (hr0 u hu).1
  have h4 : ∫ u in a..b, f u / log u * r u ≤ ∫ u in a..b, ρ * (f u / log u) :=
    integral_mono_on hab (hi _ hc3) ((hi _ hc).const_mul ρ) fun u hu => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hr0 u hu).2 (hg0 u hu)
  rw [intervalIntegral.integral_const_mul] at h4
  have h5 : 0 ≤ ∫ u in a..b, f u / log u := integral_nonneg hab hg0
  rw [abs_le]
  constructor <;> nlinarith

/-- The remainder is uniformly small below `b`. -/
lemma pntErr_uniform (h : PrimeCountingRemainder) :
    ∃ K : ℝ, 0 < K ∧ ∀ b : ℝ, 2 ≤ b → ∀ u ∈ Set.Icc 2 b, |pntErr u| ≤ K * b / log b ^ 3 := by
  obtain ⟨C, hC⟩ := h
  set D := max C 0 with hD
  have hD0 : 0 ≤ D := le_max_right _ _
  refine ⟨200 * D + 1, by positivity, fun b hb u hu => ?_⟩
  have hu0 : 0 < u := by linarith [hu.1]
  have hb0 : 0 < b := by linarith
  have hlu : 0 < log u := log_pos (by linarith [hu.1])
  have hlb : 0 < log b := log_pos (by linarith)
  have h1 : |pntErr u| ≤ D * u / log u ^ 3 := (hC u hu.1).trans (by gcongr; exact le_max_left _ _)
  refine h1.trans ?_
  rcases le_total (log b) (2 * log u) with h | h
  · calc D * u / log u ^ 3 ≤ D * b / (log b / 2) ^ 3 := by gcongr; exacts [hu.2, by linarith]
      _ = 8 * D * b / log b ^ 3 := by field_simp; norm_num
      _ ≤ _ := by gcongr; linarith
  · have h2 : u ^ 2 ≤ b := by
      rw [← Real.log_le_log_iff (by positivity) hb0, log_pow]; exact_mod_cast h
    have h3 : log b ^ 3 ≤ 48 * √b := by
      have h4 := pow_div_factorial_le_exp (log b / 2) (by positivity) 3
      have h5 : exp (log b / 2) = √b := by
        rw [← log_sqrt hb0.le, exp_log (sqrt_pos.2 hb0)]
      rw [h5, div_pow] at h4
      norm_num [Nat.factorial] at h4
      linarith
    have h6 : u ≤ √b := le_sqrt_of_sq_le h2
    have h7 : (1 / 4 : ℝ) ≤ log u ^ 3 := by
      have h8 : 0.69 ≤ log u := by
        have := log_le_log (by norm_num) hu.1
        linarith [Real.log_two_gt_d9]
      calc (1 / 4 : ℝ) ≤ 0.69 ^ 3 := by norm_num
        _ ≤ _ := by gcongr
    have h9 : D * u / log u ^ 3 ≤ 4 * D * √b := by
      calc D * u / log u ^ 3 ≤ D * √b / (1 / 4) := by gcongr
        _ = _ := by ring
    refine h9.trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc 4 * D * √b * log b ^ 3 ≤ 4 * D * √b * (48 * √b) := by gcongr
      _ = 192 * D * b := by rw [show 4 * D * √b * (48 * √b) = 192 * D * (√b * √b) by ring,
            mul_self_sqrt hb0.le]
      _ ≤ _ := by gcongr; linarith

end ErdosTuranConjugacyClassOrders
