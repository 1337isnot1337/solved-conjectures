import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic

/-!
# Erdős's question on symmetric root counts: the positive answer

If a nonzero polynomial of degree at most `n` has more than `2 d t / π` roots, counted
with multiplicity, in the closed interval between `cos (θ - t/n)` and `cos (θ + t/n)`
for every `t₁ < t < R`, then
`‖P (cos θ)‖ ≤ exp ((2/π) (d t₁ - (d - 1) R)) · max_{[-1,1]} ‖P‖`.
-/

namespace ErdosSymmetricRootCounts

open Polynomial Real MeasureTheory Metric
open scoped Classical

/-- The supremum of `‖P x‖` over `x ∈ [-1,1]`. -/
noncomputable def intervalNorm (P : ℂ[X]) : ℝ :=
  sSup ((fun x : ℝ => ‖P.eval (x : ℂ)‖) '' Set.Icc (-1) 1)

/-- Real roots, with multiplicity, in the closed interval between the two cosines. -/
noncomputable def windowCount (P : ℂ[X]) (n : ℕ) (θ t : ℝ) : ℕ :=
  (P.roots.filter fun z : ℂ =>
    z.im = 0 ∧ z.re ∈ Set.uIcc (Real.cos (θ - t / (n : ℝ)))
      (Real.cos (θ + t / (n : ℝ)))).card

/-- The same count after the angular window is intersected with `[0, π]`. -/
noncomputable def clippedCount (P : ℂ[X]) (n : ℕ) (θ t : ℝ) : ℕ :=
  (P.roots.filter fun z : ℂ =>
    z.im = 0 ∧ z.re ∈ Real.cos '' Set.Icc (max 0 (θ - t / (n : ℝ)))
      (min π (θ + t / (n : ℝ)))).card

/-- Roots that are `cos (θ + s/n)` for some `|s| ≤ t`. -/
noncomputable def liftCount (P : ℂ[X]) (n : ℕ) (θ t : ℝ) : ℕ :=
  (P.roots.filter fun z : ℂ => ∃ s : ℝ, |s| ≤ t ∧ z = (Real.cos (θ + s / n) : ℂ)).card

/-- The combined root count at every real scale. -/
def HasCombinedCount (P : ℂ[X]) (n : ℕ) (θ d t₁ R : ℝ) : Prop :=
  ∀ t : ℝ, t₁ < t → t < R → 2 * d * t / π < (windowCount P n θ t : ℝ)

/-! ### The interval norm -/

lemma bddAbove_values (P : ℂ[X]) :
    BddAbove ((fun x : ℝ => ‖P.eval (x : ℂ)‖) '' Set.Icc (-1) 1) := by
  apply (isCompact_Icc.image _).bddAbove
  exact (P.continuous.comp Complex.continuous_ofReal).norm

lemma le_intervalNorm (P : ℂ[X]) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖P.eval (x : ℂ)‖ ≤ intervalNorm P :=
  le_csSup (bddAbove_values P) ⟨x, hx, rfl⟩

lemma intervalNorm_nonneg (P : ℂ[X]) : 0 ≤ intervalNorm P :=
  (norm_nonneg _).trans (le_intervalNorm P (x := 0) (by norm_num))

lemma intervalNorm_le (P : ℂ[X]) {B : ℝ} (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ≤ B) :
    intervalNorm P ≤ B := by
  apply csSup_le
  · exact ⟨_, 0, by norm_num, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact h x hx

lemma intervalNorm_pos {P : ℂ[X]} (hP : P ≠ 0) : 0 < intervalNorm P := by
  refine lt_of_le_of_ne (intervalNorm_nonneg P) fun h => hP ?_
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.Infinite.mono (s := (fun x : ℝ => (x : ℂ)) '' Set.Icc (-1) 1) ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have := le_intervalNorm P hx
    rw [← h] at this
    exact norm_le_zero_iff.1 this
  · exact (Set.Icc_infinite (by norm_num)).image Complex.ofReal_injective.injOn

/-! ### The growth bound -/

/-- The maximum principle for `wⁿ P ((w + w⁻¹)/2)`. -/
theorem norm_eval_cos_le (P : ℂ[X]) {n : ℕ} (hP : P.natDegree ≤ n) (z : ℂ) :
    ‖P.eval (Complex.cos z)‖ ≤ Real.exp (n * |z.im|) * intervalNorm P := by
  set Q : ℂ[X] := ∑ k ∈ Finset.range (n + 1),
    C (P.coeff k) * (C (1 / 2) * (X ^ 2 + 1)) ^ k * X ^ (n - k) with hQ
  have hQe : ∀ w : ℂ, w ≠ 0 → Q.eval w = w ^ n * P.eval ((w + w⁻¹) / 2) := by
    intro w hw
    rw [hQ, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h1 : 1 / 2 * (w ^ 2 + 1) = w * ((w + w⁻¹) / 2) := by field_simp
    have h2 : w ^ n = w ^ k * w ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hk']
    simp only [eval_mul, eval_pow, eval_C, eval_add, eval_X, eval_one]
    rw [h1, mul_pow, h2]
    ring
  have hQb : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖Q.eval w‖ ≤ intervalNorm P := by
    intro w hw
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1)
      (f := fun w => Q.eval w) isBounded_ball Q.differentiable.diffContOnCl ?_ ?_
    · intro u hu
      rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hu
      have hu0 : u ≠ 0 := by
        rintro rfl
        simp at hu
      have hre : (u + u⁻¹) / 2 = (u.re : ℂ) := by
        rw [Complex.inv_eq_conj hu, Complex.add_conj]
        push_cast
        ring
      rw [hQe u hu0, norm_mul, norm_pow, hu, one_pow, one_mul, hre]
      exact le_intervalNorm P (abs_le.1 (hu ▸ Complex.abs_re_le_norm u))
    · rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
      exact hw
  obtain ⟨u, hcos, hu⟩ : ∃ u : ℂ, Complex.cos u = Complex.cos z ∧ u.im = |z.im| := by
    rcases le_total 0 z.im with h | h
    · exact ⟨z, rfl, (abs_of_nonneg h).symm⟩
    · exact ⟨-z, Complex.cos_neg z, by rw [Complex.neg_im, abs_of_nonpos h]⟩
  set w := Complex.exp (u * Complex.I) with hw
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hwn : ‖w‖ = Real.exp (-|z.im|) := by
    rw [hw, Complex.norm_exp]
    simp [hu]
  have hmean : (w + w⁻¹) / 2 = Complex.cos z := by
    rw [← hcos, Complex.cos, hw, ← Complex.exp_neg, neg_mul]
  have h := hQb w (by rw [hwn]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg _)))
  rw [hQe w hw0, hmean, norm_mul, norm_pow, hwn, ← Real.exp_nat_mul] at h
  calc ‖P.eval (Complex.cos z)‖
      = Real.exp (n * |z.im|) * (Real.exp (n * -|z.im|) * ‖P.eval (Complex.cos z)‖) := by
        rw [← mul_assoc, ← Real.exp_add, mul_neg, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

/-- The angular function `F z = P (cos (θ + z/n))` grows at most like `exp |Im z|`. -/
theorem norm_angular_le (P : ℂ[X]) {n : ℕ} (hn : 1 ≤ n) (hP : P.natDegree ≤ n) (θ : ℝ) (z : ℂ) :
    ‖P.eval (Complex.cos (θ + z / n))‖ ≤ Real.exp |z.im| * intervalNorm P := by
  have h := norm_eval_cos_le P hP (θ + z / n)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have him : ((θ : ℂ) + z / n).im = z.im / n := by
    simp [Complex.add_im, Complex.div_natCast_im]
  rwa [him, abs_div, Nat.abs_cast, mul_div_cancel₀ _ hn0.ne'] at h

/-! ### Real lifts of the counted roots -/

lemma liftCount_mono_of_window (P : ℂ[X]) (n : ℕ) (θ t : ℝ) (ht : 0 ≤ t) :
    windowCount P n θ t ≤ liftCount P n θ t := by
  refine Multiset.card_le_card (Multiset.monotone_filter_right _ fun z hz => ?_)
  obtain ⟨him, hre⟩ := hz
  have hc : ContinuousOn (fun s : ℝ => Real.cos (θ + s / n)) (Set.uIcc (-t) t) := by fun_prop
  have h := intermediate_value_uIcc hc
  simp only [neg_div, ← sub_eq_add_neg] at h
  obtain ⟨s, hs, hs'⟩ := h hre
  rw [Set.uIcc_of_le (by linarith)] at hs
  exact ⟨s, abs_le.2 hs, Complex.ext (by rw [Complex.ofReal_re]; exact hs'.symm) (by rw [Complex.ofReal_im, him])⟩

lemma clippedCount_le_liftCount (P : ℂ[X]) {n : ℕ} (hn : 1 ≤ n) (θ t : ℝ) :
    clippedCount P n θ t ≤ liftCount P n θ t := by
  refine Multiset.card_le_card (Multiset.monotone_filter_right _ fun z hz => ?_)
  obtain ⟨him, u, hu, hu'⟩ := hz
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  refine ⟨(u - θ) * n, ?_, ?_⟩
  · have h1 : θ - t / n ≤ u := (le_max_right _ _).trans hu.1
    have h2 : u ≤ θ + t / n := hu.2.trans (min_le_right _ _)
    have h3 : |u - θ| ≤ t / n := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, Nat.abs_cast]
    exact (le_div_iff₀ (by positivity)).1 h3
  · have : θ + (u - θ) * n / n = u := by field_simp; ring
    rw [this]
    exact Complex.ext (by rw [Complex.ofReal_re]; exact hu'.symm) (by rw [Complex.ofReal_im, him])

lemma exists_min_lift (n : ℕ) (θ : ℝ) (a : ℂ) :
    ∃ s : ℝ, (∃ s' : ℝ, a = (Real.cos (θ + s' / n) : ℂ)) →
      a = (Real.cos (θ + s / n) : ℂ) ∧
        ∀ s'' : ℝ, a = (Real.cos (θ + s'' / n) : ℂ) → |s| ≤ |s''| := by
  by_cases h : ∃ s' : ℝ, a = (Real.cos (θ + s' / n) : ℂ)
  swap
  · exact ⟨0, fun h' => absurd h' h⟩
  obtain ⟨s', hs'⟩ := h
  set K : Set ℝ := {s | a = (Real.cos (θ + s / n) : ℂ)} ∩ closedBall 0 |s'| with hK
  have hKc : IsCompact K := by
    refine (isCompact_closedBall _ _).inter_left (isClosed_eq continuous_const ?_)
    fun_prop
  have hne : K.Nonempty := ⟨s', hs', by simp⟩
  obtain ⟨s, hs, hmin⟩ := hKc.exists_isMinOn hne continuous_abs.continuousOn
  refine ⟨s, fun _ => ⟨hs.1, fun s'' h'' => ?_⟩⟩
  rcases le_total |s''| |s'| with hle | hle
  · exact hmin ⟨h'', by simpa using hle⟩
  · exact (show |s| ≤ |s'| by simpa using hs.2).trans hle

/-- The roots with a real lift. -/
noncomputable def lifted (P : ℂ[X]) (n : ℕ) (θ : ℝ) : Multiset ℂ :=
  P.roots.filter fun z => ∃ s : ℝ, z = (Real.cos (θ + s / n) : ℂ)

/-- A lift of least modulus. -/
noncomputable def minLift (n : ℕ) (θ : ℝ) (a : ℂ) : ℝ :=
  (exists_min_lift n θ a).choose

lemma minLift_spec {P : ℂ[X]} {n : ℕ} {θ : ℝ} {a : ℂ} (h : a ∈ lifted P n θ) :
    a = (Real.cos (θ + minLift n θ a / n) : ℂ) :=
  ((exists_min_lift n θ a).choose_spec (Multiset.mem_filter.1 h).2).1

lemma liftCount_eq (P : ℂ[X]) (n : ℕ) (θ t : ℝ) :
    liftCount P n θ t = ((lifted P n θ).filter fun a => |minLift n θ a| ≤ t).card := by
  rw [liftCount, lifted, Multiset.filter_filter]
  refine congrArg _ (Multiset.filter_congr fun a _ => ?_)
  constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨(((exists_min_lift n θ a).choose_spec ⟨s, h⟩).2 s h).trans hs, s, h⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, h1, ((exists_min_lift n θ a).choose_spec h2).1⟩

/-! ### Integrating a count against a weight -/

/-- The integral of a counting function against a weight. -/
lemma integral_count {ι : Type*} (m : Multiset ι) (τ : ι → ℝ) (w : ℝ → ℝ) {a b : ℝ}
    (hab : a ≤ b) (hw : IntervalIntegrable w volume a b) :
    IntervalIntegrable (fun t => ((m.filter fun x => τ x ≤ t).card : ℝ) * w t) volume a b ∧
    ∫ t in a..b, ((m.filter fun x => τ x ≤ t).card : ℝ) * w t =
      (m.map fun x => if τ x ≤ b then ∫ t in max (τ x) a..b, w t else 0).sum := by
  induction m using Multiset.induction with
  | empty => simp
  | cons x m ih =>
    have hind : IntervalIntegrable (fun t => if τ x ≤ t then w t else 0) volume a b := by
      rw [intervalIntegrable_iff] at hw ⊢
      exact (hw.indicator (measurableSet_Ici (a := τ x))).congr
        (Filter.Eventually.of_forall fun t => by simp [Set.indicator_apply])
    have heq : (fun t => (((x ::ₘ m).filter fun y => τ y ≤ t).card : ℝ) * w t) =
        fun t => (if τ x ≤ t then w t else 0) +
          ((m.filter fun y => τ y ≤ t).card : ℝ) * w t := by
      funext t
      rw [Multiset.filter_cons]
      split_ifs <;> simp [add_mul, add_comm]
    have hx : ∫ t in a..b, (if τ x ≤ t then w t else 0) =
        if τ x ≤ b then ∫ t in max (τ x) a..b, w t else 0 := by
      rw [intervalIntegral.integral_of_le hab]
      have h1 : (fun t => if τ x ≤ t then w t else 0) = (Set.Ici (τ x)).indicator w := by
        funext t
        simp [Set.indicator_apply]
      rw [h1, setIntegral_indicator measurableSet_Ici]
      split_ifs with h
      · rw [intervalIntegral.integral_of_le (max_le h hab)]
        rcases le_or_gt (τ x) a with h' | h'
        · rw [max_eq_right h']
          refine congrArg (fun S => ∫ t in S, w t) ?_
          ext t
          simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici]
          exact ⟨fun ht => ht.1, fun ht => ⟨ht, h'.trans ht.1.le⟩⟩
        · rw [max_eq_left h'.le, ← integral_Icc_eq_integral_Ioc]
          refine congrArg (fun S => ∫ t in S, w t) ?_
          ext t
          simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
          exact ⟨fun ht => ⟨ht.2, ht.1.2⟩, fun ht => ⟨⟨h'.trans_le ht.1, ht.2⟩, ht.1⟩⟩
      · have : Set.Ioc a b ∩ Set.Ici (τ x) = ∅ := by
          ext t
          simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_empty_iff_false,
            iff_false, not_and]
          intro ht
          linarith [ht.2]
        rw [this]
        simp
    rw [heq]
    refine ⟨hind.add ih.1, ?_⟩
    rw [intervalIntegral.integral_add hind ih.1, hx, ih.2, Multiset.map_cons, Multiset.sum_cons]

lemma countable_cos_fiber (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) (a : ℂ) :
    {z : ℂ | Complex.cos (θ + z / n) = a}.Countable := by
  rcases Set.eq_empty_or_nonempty {z : ℂ | Complex.cos (θ + z / n) = a} with h | ⟨z₀, h₀⟩
  · rw [h]
    exact Set.countable_empty
  have hn0 : (n : ℂ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  refine Set.Countable.mono (s₂ := Set.range (fun k : ℤ => (2 * k * π + (θ + z₀ / n) - θ) * n) ∪
      Set.range (fun k : ℤ => (2 * k * π - (θ + z₀ / n) - θ) * n)) (fun z hz => ?_)
    ((Set.countable_range _).union (Set.countable_range _))
  have h : Complex.cos (θ + z₀ / n) = Complex.cos (θ + z / n) := h₀.trans hz.symm
  obtain ⟨k, hk | hk⟩ := Complex.cos_eq_cos_iff.1 h
  · refine Or.inl ⟨k, ?_⟩
    change (2 * k * π + (θ + z₀ / n) - θ) * n = z
    rw [← hk]
    field_simp
    ring
  · refine Or.inr ⟨k, ?_⟩
    change (2 * k * π - (θ + z₀ / n) - θ) * n = z
    rw [← hk]
    field_simp
    ring

/-- Jensen's inequality keeping one prescribed zero. -/
lemma jensen_one_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g) (h0 : g 0 ≠ 0) {r : ℝ} (hr : 0 < r)
    (s : ℂ) (hs : g s = 0) (hsr : ‖s‖ ≤ r) :
    Real.log ‖g 0‖ + Real.log (r / ‖s‖) ≤ circleAverage (fun z => Real.log ‖g z‖) 0 r := by
  have han : AnalyticOnNhd ℂ g (closedBall 0 |r|) := fun z _ => hg.analyticAt z
  rw [AnalyticOnNhd.circleAverage_log_norm hr.ne' han h0, add_comm]
  gcongr
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact h0 hs
  have hmem : s ∈ closedBall (0 : ℂ) |r| := by
    rwa [mem_closedBall_zero_iff, abs_of_pos hr]
  have hnonneg : ∀ u, 0 ≤ (MeromorphicOn.divisor g (closedBall 0 |r|) u : ℝ) *
      Real.log (r * ‖(0 : ℂ) - u‖⁻¹) := by
    intro u
    by_cases hu : u ∈ closedBall (0 : ℂ) |r|
    swap
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
      simp
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    refine mul_nonneg ?_ (Real.log_nonneg ?_)
    · exact_mod_cast (MeromorphicOn.AnalyticOnNhd.divisor_nonneg han) u
    · rw [zero_sub, norm_neg, ← div_eq_mul_inv, one_le_div (norm_pos_iff.2 hu0)]
      rwa [mem_closedBall_zero_iff, abs_of_pos hr] at hu
  have hfin : Function.HasFiniteSupport (fun u => (MeromorphicOn.divisor g (closedBall 0 |r|) u : ℝ) *
      Real.log (r * ‖(0 : ℂ) - u‖⁻¹)) := by
    refine ((MeromorphicOn.divisor g (closedBall 0 |r|)).finiteSupport
      (isCompact_closedBall _ _)).subset fun u hu => ?_
    rw [Function.mem_support] at hu ⊢
    exact fun h => hu (by rw [h]; simp)
  refine le_trans ?_ (single_le_finsum s hfin hnonneg)
  have h1 : (1 : ℤ) ≤ MeromorphicOn.divisor g (closedBall 0 |r|) s := by
    have htop : analyticOrderAt g s ≠ ⊤ := by
      intro htop
      have : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.analyticAt z
      have h2 := this.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ s) (analyticOrderAt_eq_top.1 htop)
      exact h0 (h2 (Set.mem_univ 0))
    have hne : analyticOrderAt g s ≠ 0 := fun h => ((hg.analyticAt s).analyticOrderAt_eq_zero.1 h) hs
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply han hmem]
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 htop
    rw [← hk] at hne ⊢
    have : k ≠ 0 := fun h => hne (by simp [h])
    simp only [ENat.map_natCast, WithTop.untop₀_coe]
    omega
  have hle : r / ‖s‖ = r * ‖(0 : ℂ) - s‖⁻¹ := by rw [zero_sub, norm_neg, div_eq_mul_inv]
  rw [hle]
  refine le_mul_of_one_le_left (Real.log_nonneg ?_) (by exact_mod_cast h1)
  rw [← hle, one_le_div (norm_pos_iff.2 hs0)]
  exact hsr

lemma circleAverage_abs_im (r : ℝ) (hr : 0 ≤ r) :
    circleAverage (fun z : ℂ => |z.im|) 0 r = 2 * r / π := by
  have h : ∀ u : ℝ, |(circleMap 0 r u).im| = r * |Real.sin u| := by
    intro u
    rw [circleMap_zero, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, abs_mul,
      abs_of_nonneg hr]
  have hsin : ∫ u in (0 : ℝ)..2 * π, |Real.sin u| = 4 := by
    have h1 : ∫ u in (0 : ℝ)..π, |Real.sin u| = 2 := by
      rw [intervalIntegral.integral_congr (g := Real.sin) fun u hu => ?_, integral_sin]
      · norm_num
      rw [Set.uIcc_of_le pi_pos.le] at hu
      exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hu)
    have h2 : ∫ u in π..2 * π, |Real.sin u| = 2 := by
      have := intervalIntegral.integral_comp_add_right (a := 0) (b := π)
        (fun u => |Real.sin u|) π
      rw [zero_add, ← two_mul] at this
      rw [← this, ← h1]
      exact intervalIntegral.integral_congr fun u _ => by
        rw [Real.sin_add_pi, abs_neg]
    have hc : Continuous fun u => |Real.sin u| := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), h1, h2]
    norm_num
  rw [circleAverage_def]
  simp only [h, intervalIntegral.integral_const_mul, hsin, smul_eq_mul]
  field_simp
  ring

/-! ### The main estimate -/

/-- The estimate with its exact exponent, under the count of lifted roots. -/
theorem norm_eval_le_of_liftCount {P : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hP0 : P ≠ 0)
    (hP : P.natDegree ≤ n) {θ d t₁ R : ℝ} (ht₁ : 0 < t₁) (hR : t₁ < R)
    (hcount : ∀ t, t₁ < t → t < R → 2 * d * t / π < (liftCount P n θ t : ℝ)) :
    ‖P.eval (Real.cos θ : ℂ)‖ ≤ Real.exp (2 / π * (d * t₁ - (d - 1) * R)) * intervalNorm P := by
  have hM := intervalNorm_pos hP0
  set F : ℂ → ℂ := fun z => P.eval (Complex.cos (θ + z / n)) with hF
  have hF0 : F 0 = P.eval (Real.cos θ : ℂ) := by simp [hF]
  rw [← hF0]
  rcases eq_or_ne (F 0) 0 with h0 | h0
  · rw [h0, norm_zero]
    positivity
  set g : ℂ → ℂ → ℂ := fun a z => Complex.cos (θ + z / n) - a with hg
  have hgd : ∀ a, Differentiable ℂ (g a) := fun a => by
    simp only [hg]
    fun_prop
  have hprod : ∀ z, F z = P.leadingCoeff * (P.roots.map fun a => g a z).prod := by
    intro z
    have h := (IsAlgClosed.splits P).eq_prod_roots
    simp only [hF]
    conv_lhs => rw [h]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    simp [hg]
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  have hg0 : ∀ a ∈ P.roots, g a 0 ≠ 0 := by
    intro a ha h
    apply h0
    rw [hprod, Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨a, ha, h⟩), mul_zero]
  have hbad : (⋃ a ∈ P.roots.toFinset, (fun z : ℂ => ‖z‖) '' {z | g a z = 0}).Countable := by
    refine Set.Countable.biUnion P.roots.toFinset.countable_toSet fun a _ => Set.Countable.image ?_ _
    simp only [hg, sub_eq_zero]
    exact countable_cos_fiber n hn θ a
  have hgood : ∀ r, t₁ < r → r < R →
      (∀ a ∈ P.roots, ∀ z : ℂ, ‖z‖ = r → g a z ≠ 0) →
      ‖F 0‖ ≤ Real.exp (2 / π * (d * t₁ - (d - 1) * r)) * intervalNorm P := by
    intro r hr1 hr2 hr
    have hr0 : 0 < r := ht₁.trans hr1
    have hlog : ∀ z : ℂ, (∀ a ∈ P.roots, g a z ≠ 0) → Real.log ‖F z‖ =
        Real.log ‖P.leadingCoeff‖ + (P.roots.map fun a => Real.log ‖g a z‖).sum := by
      intro z hz
      have hpn : (P.roots.map fun a => g a z).prod ≠ 0 := by
        refine Multiset.prod_ne_zero fun h => ?_
        obtain ⟨a, ha, hz'⟩ := Multiset.mem_map.1 h
        exact hz a ha hz'
      rw [hprod, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hlc) (norm_ne_zero_iff.2 hpn)]
      congr 1
      have : ‖(P.roots.map fun a => g a z).prod‖ = (P.roots.map fun a => ‖g a z‖).prod := by
        have := map_multiset_prod (normHom : ℂ →*₀ ℝ) (P.roots.map fun a => g a z)
        simp [Multiset.map_map] at this ⊢
      rw [this, Real.log_multiset_prod, Multiset.map_map]
      · rfl
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
      exact norm_ne_zero_iff.2 (hz a ha)
    have hci : ∀ a, CircleIntegrable (fun z => Real.log ‖g a z‖) 0 r := by
      intro a
      exact MeromorphicOn.circleIntegrable_log_norm
        (fun z _ => ((hgd a).analyticAt z).meromorphicAt)
    have hsum : ∀ m : Multiset ℂ,
        CircleIntegrable (fun z => (m.map fun a => Real.log ‖g a z‖).sum) 0 r ∧
        circleAverage (fun z => (m.map fun a => Real.log ‖g a z‖).sum) 0 r =
          (m.map fun a => circleAverage (fun z => Real.log ‖g a z‖) 0 r).sum := by
      intro m
      induction m using Multiset.induction with
      | empty => simp [circleAverage_const, CircleIntegrable]
      | cons a m ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        refine ⟨(hci a).add ih.1, ?_⟩
        rw [← ih.2]
        exact circleAverage_add (hci a) ih.1
    have hupper : circleAverage (fun z => Real.log ‖F z‖) 0 r ≤
        Real.log (intervalNorm P) + 2 * r / π := by
      have hci' : CircleIntegrable (fun z => Real.log ‖F z‖) 0 r := by
        refine MeromorphicOn.circleIntegrable_log_norm fun z _ => ?_
        refine (Differentiable.analyticAt ?_ z).meromorphicAt
        exact P.differentiable.comp (by fun_prop)
      have hci2 : CircleIntegrable (fun z : ℂ => Real.log (intervalNorm P) + |z.im|) 0 r :=
        ContinuousOn.circleIntegrable' (by fun_prop)
      refine (circleAverage_mono hci' hci2 fun z hz => ?_).trans_eq ?_
      · rw [abs_of_pos hr0, mem_sphere_zero_iff_norm] at hz
        have hFz : F z ≠ 0 := by
          rw [hprod]
          refine mul_ne_zero hlc (Multiset.prod_ne_zero fun h => ?_)
          obtain ⟨a, ha, hz'⟩ := Multiset.mem_map.1 h
          exact hr a ha z hz hz'
        have := Real.log_le_log (norm_pos_iff.2 hFz) (norm_angular_le P hn hP θ z)
        rwa [Real.log_mul (Real.exp_ne_zero _) hM.ne', Real.log_exp, add_comm] at this
      · have h1 : CircleIntegrable (fun _ : ℂ => Real.log (intervalNorm P)) 0 r :=
          circleIntegrable_const _ _ _
        have h2 : CircleIntegrable (fun z : ℂ => |z.im|) 0 r :=
          ContinuousOn.circleIntegrable' (by fun_prop)
        rw [show (fun z : ℂ => Real.log (intervalNorm P) + |z.im|) =
          (fun _ => Real.log (intervalNorm P)) + fun z => |z.im| from rfl,
          circleAverage_add h1 h2, circleAverage_const, circleAverage_abs_im r hr0.le]
    have heq : circleAverage (fun z => Real.log ‖F z‖) 0 r =
        Real.log ‖P.leadingCoeff‖ +
          (P.roots.map fun a => circleAverage (fun z => Real.log ‖g a z‖) 0 r).sum := by
      rw [circleAverage_congr_sphere (f₂ := fun z => Real.log ‖P.leadingCoeff‖ +
        (P.roots.map fun a => Real.log ‖g a z‖).sum)]
      · rw [show (fun z => Real.log ‖P.leadingCoeff‖ +
            (P.roots.map fun a => Real.log ‖g a z‖).sum) =
          (fun _ => Real.log ‖P.leadingCoeff‖) +
            fun z => (P.roots.map fun a => Real.log ‖g a z‖).sum from rfl,
          circleAverage_add (circleIntegrable_const _ _ _) (hsum _).1, circleAverage_const,
          (hsum _).2]
      · intro z hz
        rw [abs_of_pos hr0, mem_sphere_zero_iff_norm] at hz
        exact hlog z fun a ha => hr a ha z hz
    set τ : ℂ → ℝ := fun a => |minLift n θ a| with hτ
    have hlower : Real.log ‖F 0‖ +
        (P.roots.map fun a => if a ∈ lifted P n θ ∧ τ a ≤ r then Real.log (r / τ a) else 0).sum ≤
        circleAverage (fun z => Real.log ‖F z‖) 0 r := by
      rw [heq, hlog 0 hg0, add_assoc, ← Multiset.sum_map_add]
      gcongr
      refine Multiset.sum_map_le_sum_map _ _ fun a ha => ?_
      split_ifs with h
      · have hs := minLift_spec h.1
        have hz : g a (minLift n θ a : ℂ) = 0 := by
          simp only [hg, sub_eq_zero]
          conv_rhs => rw [hs]
          push_cast
          rfl
        have hn' : ‖(minLift n θ a : ℂ)‖ = τ a := by rw [Complex.norm_real, Real.norm_eq_abs]
        have := jensen_one_zero (hgd a) (hg0 a ha) hr0 _ hz (hn'.le.trans h.2)
        rwa [hn'] at this
      · rw [add_zero, AnalyticOnNhd.circleAverage_log_norm hr0.ne'
          (fun z _ => (hgd a).analyticAt z) (hg0 a ha)]
        refine le_add_of_nonneg_left (finsum_nonneg fun u => ?_)
        have han : AnalyticOnNhd ℂ (g a) (closedBall 0 |r|) := fun z _ => (hgd a).analyticAt z
        by_cases hu : u ∈ closedBall (0 : ℂ) |r|
        swap
        · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
          simp
        rcases eq_or_ne u 0 with rfl | hu0
        · simp
        refine mul_nonneg ?_ (Real.log_nonneg ?_)
        · exact_mod_cast (MeromorphicOn.AnalyticOnNhd.divisor_nonneg han) u
        · rw [zero_sub, norm_neg, ← div_eq_mul_inv, one_le_div (norm_pos_iff.2 hu0)]
          rwa [mem_closedBall_zero_iff, abs_of_pos hr0] at hu
    have hcounting : 2 * d / π * (r - t₁) ≤
        (P.roots.map fun a => if a ∈ lifted P n θ ∧ τ a ≤ r then Real.log (r / τ a) else 0).sum := by
      have hw : IntervalIntegrable (fun t : ℝ => t⁻¹) volume t₁ r := by
        refine intervalIntegral.intervalIntegrable_inv (fun t ht => ?_) continuousOn_id
        rw [Set.uIcc_of_le hr1.le] at ht
        exact (ht₁.trans_le ht.1).ne'
      obtain ⟨hi, he⟩ := integral_count (lifted P n θ) τ _ hr1.le hw
      have hlow : ∫ _ in t₁..r, 2 * d / π ≤
          ∫ t in t₁..r, (((lifted P n θ).filter fun a => τ a ≤ t).card : ℝ) * t⁻¹ := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hr1.le intervalIntegrable_const hi
          fun t ht => ?_
        have ht0 : 0 < t := ht₁.trans ht.1
        have := hcount t ht.1 (ht.2.trans hr2)
        rw [liftCount_eq] at this
        rw [← div_eq_mul_inv, le_div_iff₀ ht0]
        convert this.le using 1
        ring
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm, he] at hlow
      refine hlow.trans ?_
      have hsplit : (P.roots.map fun a =>
          if a ∈ lifted P n θ ∧ τ a ≤ r then Real.log (r / τ a) else 0).sum =
          ((lifted P n θ).map fun a => if τ a ≤ r then Real.log (r / τ a) else 0).sum := by
        have hfil : ∀ (m : Multiset ℂ) (p : ℂ → Prop) [DecidablePred p] (f : ℂ → ℝ),
            (m.map fun a => if p a then f a else 0).sum = ((m.filter p).map f).sum := by
          intro m p _ f
          induction m using Multiset.induction with
          | empty => simp
          | cons a m ih => by_cases h : p a <;> simp [h, ih]
        rw [lifted, ← hfil]
        refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
        by_cases h : ∃ s : ℝ, a = (Real.cos (θ + s / n) : ℂ)
        · simp only [Multiset.mem_filter, ha, h, and_self, true_and, ite_true]
        · simp only [Multiset.mem_filter, ha, h, and_false, false_and, ite_false]
      rw [hsplit]
      refine Multiset.sum_map_le_sum_map _ _ fun a ha => ?_
      split_ifs with h
      swap
      · exact le_rfl
      have hτ0 : 0 < τ a := by
        refine abs_pos.2 fun hz => ?_
        have hs := minLift_spec ha
        rw [hz] at hs
        apply hg0 a (Multiset.mem_filter.1 ha).1
        simp only [hg, sub_eq_zero]
        conv_rhs => rw [hs]
        push_cast
        ring_nf
      have hmax : 0 < max (τ a) t₁ := lt_max_of_lt_left hτ0
      rw [integral_inv_of_pos hmax (ht₁.trans hr1)]
      exact Real.log_le_log (div_pos (ht₁.trans hr1) hmax)
        (div_le_div_of_nonneg_left (ht₁.trans hr1).le hτ0 (le_max_left _ _))
    have key : Real.log ‖F 0‖ ≤
        2 / π * (d * t₁ - (d - 1) * r) + Real.log (intervalNorm P) := by
      have e : 2 / π * (d * t₁ - (d - 1) * r) = 2 * r / π - 2 * d / π * (r - t₁) := by ring
      rw [e]
      linarith
    have := Real.exp_le_exp.2 key
    rwa [Real.exp_add, Real.exp_log (norm_pos_iff.2 h0), Real.exp_log hM] at this
  have hfreq : ∃ᶠ r in nhdsWithin R (Set.Iio R),
      ‖F 0‖ ≤ Real.exp (2 / π * (d * t₁ - (d - 1) * r)) * intervalNorm P := by
    rw [(nhdsLT_basis R).frequently_iff]
    intro l hl
    have hlt : max l t₁ < R := max_lt hl hR
    obtain ⟨r, hr, hr'⟩ := hbad.dense_compl ℝ |>.exists_between hlt
    have h1 : max l t₁ < r := hr'.1
    refine ⟨r, ⟨(le_max_left _ _).trans_lt h1, hr'.2⟩,
      hgood r ((le_max_right _ _).trans_lt h1) hr'.2 fun a ha z hz h => hr ?_⟩
    exact Set.mem_biUnion (Multiset.mem_toFinset.2 ha) ⟨z, h, hz⟩
  have hc : Filter.Tendsto (fun r => Real.exp (2 / π * (d * t₁ - (d - 1) * r)) * intervalNorm P)
      (nhdsWithin R (Set.Iio R))
      (nhds (Real.exp (2 / π * (d * t₁ - (d - 1) * R)) * intervalNorm P)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto ?_ R)
    fun_prop
  exact ge_of_tendsto_of_frequently hc hfreq

/-- The literal cosine windows: the estimate with its exact exponent. -/
theorem norm_eval_le_of_combinedCount {P : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hP0 : P ≠ 0)
    (hP : P.natDegree ≤ n) {θ d t₁ R : ℝ} (ht₁ : 0 < t₁) (hR : t₁ < R)
    (hcount : HasCombinedCount P n θ d t₁ R) :
    ‖P.eval (Real.cos θ : ℂ)‖ ≤ Real.exp (2 / π * (d * t₁ - (d - 1) * R)) * intervalNorm P :=
  norm_eval_le_of_liftCount hn hP0 hP ht₁ hR fun t h1 h2 =>
    (hcount t h1 h2).trans_le
      (by exact_mod_cast liftCount_mono_of_window P n θ t (ht₁.trans h1).le)

lemma exp_lt_of_cutoff {d t₁ R η : ℝ} (hd : 1 < d) (hη : 0 < η)
    (hR : (d * t₁ + π / 2 * Real.log (1 / η)) / (d - 1) < R) :
    Real.exp (2 / π * (d * t₁ - (d - 1) * R)) < η := by
  rw [div_lt_iff₀ (by linarith), one_div, Real.log_inv] at hR
  conv_rhs => rw [← Real.exp_log hη]
  rw [Real.exp_lt_exp]
  have h : d * t₁ - (d - 1) * R < π / 2 * Real.log η := by
    have e : π / 2 * -Real.log η = -(π / 2 * Real.log η) := by ring
    rw [e] at hR
    linarith
  calc 2 / π * (d * t₁ - (d - 1) * R) < 2 / π * (π / 2 * Real.log η) :=
        mul_lt_mul_of_pos_left h (by positivity)
    _ = Real.log η := by field_simp

lemma cutoff_gt {d t₁ R η : ℝ} (hd : 1 < d) (ht₁ : 0 < t₁) (hη : 0 < η) (hη1 : η < 1)
    (hR : (d * t₁ + π / 2 * Real.log (1 / η)) / (d - 1) < R) : t₁ < R := by
  refine lt_of_le_of_lt ?_ hR
  rw [le_div_iff₀ (by linarith)]
  have h : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  nlinarith [mul_nonneg (half_pos pi_pos).le h]

/-- **The combined count suffices.** For `R > (d t₁ + (π/2) log (1/η)) / (d - 1)` the value
at `cos θ` is less than `η` times the norm. -/
theorem norm_eval_lt_of_combinedCount {P : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hP0 : P ≠ 0)
    (hP : P.natDegree ≤ n) {θ d t₁ R η : ℝ} (hd : 1 < d) (ht₁ : 0 < t₁) (hη : 0 < η)
    (hη1 : η < 1) (hR : (d * t₁ + π / 2 * Real.log (1 / η)) / (d - 1) < R)
    (hcount : HasCombinedCount P n θ d t₁ R) :
    ‖P.eval (Real.cos θ : ℂ)‖ < η * intervalNorm P :=
  (norm_eval_le_of_combinedCount hn hP0 hP ht₁ (cutoff_gt hd ht₁ hη hη1 hR) hcount).trans_lt
    (mul_lt_mul_of_pos_right (exp_lt_of_cutoff hd hη hR) (intervalNorm_pos hP0))

/-- The same conclusion when each angular window is intersected with `[0, π]`. -/
theorem norm_eval_lt_of_clippedCount {P : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hP0 : P ≠ 0)
    (hP : P.natDegree ≤ n) {θ d t₁ R η : ℝ} (hd : 1 < d) (ht₁ : 0 < t₁) (hη : 0 < η)
    (hη1 : η < 1) (hR : (d * t₁ + π / 2 * Real.log (1 / η)) / (d - 1) < R)
    (hcount : ∀ t, t₁ < t → t < R → 2 * d * t / π < (clippedCount P n θ t : ℝ)) :
    ‖P.eval (Real.cos θ : ℂ)‖ < η * intervalNorm P := by
  refine (norm_eval_le_of_liftCount hn hP0 hP ht₁ (cutoff_gt hd ht₁ hη hη1 hR)
    fun t h1 h2 => (hcount t h1 h2).trans_le ?_).trans_lt
    (mul_lt_mul_of_pos_right (exp_lt_of_cutoff hd hη hR) (intervalNorm_pos hP0))
  exact_mod_cast clippedCount_le_liftCount P hn θ t

/-- Both angular endpoints lie in `[0, π]` for a fixed interior centre and large degree. -/
theorem both_endpoints_fit {n : ℕ} (hn : 1 ≤ n) {θ R t : ℝ} (hθ : θ ∈ Set.Ioo 0 π)
    (hR : R / min θ (π - θ) ≤ n) (ht0 : 0 ≤ t) (ht : t < R) :
    θ - t / n ∈ Set.Icc 0 π ∧ θ + t / n ∈ Set.Icc 0 π := by
  have hm : 0 < min θ (π - θ) := lt_min hθ.1 (by linarith [hθ.2])
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : t / n ≤ min θ (π - θ) := by
    rw [div_le_iff₀ hn0]
    rw [div_le_iff₀ hm] at hR
    linarith
  have h2 : 0 ≤ t / n := by positivity
  have h3 := min_le_left θ (π - θ)
  have h4 := min_le_right θ (π - θ)
  exact ⟨⟨by linarith, by linarith [hθ.2]⟩, ⟨by linarith [hθ.1], by linarith⟩⟩

/-! ### Small first scale -/

/-- With `t₁ = 0` the count on arbitrarily small windows forces a root at the centre. -/
theorem eval_eq_zero_of_count_from_zero {P : ℂ[X]} {n : ℕ} {θ d R : ℝ} (hd : 0 ≤ d)
    (hR : 0 < R) (hcount : HasCombinedCount P n θ d 0 R) :
    P.eval (Real.cos θ : ℂ) = 0 := by
  by_contra h
  have h0 : ∀ a ∈ lifted P n θ, 0 < |minLift n θ a| := by
    intro a ha
    refine abs_pos.2 fun hz => h ?_
    have hs := minLift_spec ha
    rw [hz] at hs
    simp only [zero_div, add_zero] at hs
    rw [← hs]
    exact (mem_roots'.1 (Multiset.mem_filter.1 ha).1).2
  obtain ⟨t, ht0, htR, hsmall⟩ : ∃ t, 0 < t ∧ t < R ∧ ∀ a ∈ lifted P n θ, t < |minLift n θ a| := by
    have h1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ a ∈ (lifted P n θ).toFinset, t < |minLift n θ a| := by
      rw [Filter.eventually_all_finset]
      intro a ha
      exact nhdsWithin_le_nhds (gt_mem_nhds (h0 a (Multiset.mem_toFinset.1 ha)))
    have h2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < R :=
      nhdsWithin_le_nhds (gt_mem_nhds hR)
    obtain ⟨t, ⟨ha, hb⟩, hc⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨t, hc, hb, fun a h => ha a (Multiset.mem_toFinset.2 h)⟩
  have := (hcount t ht0 htR).trans_le
    (by exact_mod_cast liftCount_mono_of_window P n θ t ht0.le :
      (windowCount P n θ t : ℝ) ≤ liftCount P n θ t)
  rw [liftCount_eq, Multiset.filter_eq_nil.2 fun a ha => not_le.2 (hsmall a ha)] at this
  have h3 : (0 : ℝ) ≤ 2 * d * t / π := by positivity
  simp at this
  linarith

/-- For every `t₁ < R` and every `d ≥ 0` the value is at most `e t₁` times the norm. -/
theorem norm_eval_le_exp_mul {P : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hP : P.natDegree ≤ n)
    {θ d t₁ R : ℝ} (hd : 0 ≤ d) (ht₁ : 0 < t₁) (hR : t₁ < R)
    (hcount : HasCombinedCount P n θ d t₁ R) :
    ‖P.eval (Real.cos θ : ℂ)‖ ≤ Real.exp 1 * t₁ * intervalNorm P := by
  have hroot : ∃ a ∈ lifted P n θ, |minLift n θ a| ≤ t₁ := by
    by_contra h
    push Not at h
    have h1 : ∀ᶠ t in nhdsWithin t₁ (Set.Ioi t₁),
        ∀ a ∈ (lifted P n θ).toFinset, t < |minLift n θ a| := by
      rw [Filter.eventually_all_finset]
      intro a ha
      exact nhdsWithin_le_nhds (gt_mem_nhds (h a (Multiset.mem_toFinset.1 ha)))
    have h2 : ∀ᶠ t in nhdsWithin t₁ (Set.Ioi t₁), t < R := nhdsWithin_le_nhds (gt_mem_nhds hR)
    obtain ⟨t, ⟨ha, hb⟩, hc⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    have ht0 : 0 < t := ht₁.trans hc
    have := (hcount t hc hb).trans_le
      (by exact_mod_cast liftCount_mono_of_window P n θ t ht0.le :
        (windowCount P n θ t : ℝ) ≤ liftCount P n θ t)
    rw [liftCount_eq, Multiset.filter_eq_nil.2
      fun a h => not_le.2 (ha a (Multiset.mem_toFinset.2 h))] at this
    have h3 : (0 : ℝ) ≤ 2 * d * t / π := by positivity
    simp at this
    linarith
  obtain ⟨a, ha, hat⟩ := hroot
  set F : ℂ → ℂ := fun z => P.eval (Complex.cos (θ + z / n)) with hF
  have hFd : Differentiable ℂ F := P.differentiable.comp (by fun_prop)
  set s : ℂ := (minLift n θ a : ℂ) with hs
  have hFs : F s = 0 := by
    have h1 := minLift_spec ha
    have h2 : Complex.cos (θ + s / n) = a := by
      conv_rhs => rw [h1]
      push_cast
      rfl
    simp only [hF, h2]
    exact (mem_roots'.1 (Multiset.mem_filter.1 ha).1).2
  have hder : ∀ x : ℝ, ‖deriv F x‖ ≤ Real.exp 1 * intervalNorm P := by
    intro x
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := (x : ℂ)) (R := 1)
      (C := Real.exp 1 * intervalNorm P) (f := F) one_pos hFd.diffContOnCl fun z hz => by
      refine (norm_angular_le P hn hP θ z).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (intervalNorm_nonneg P))
      rw [mem_sphere_iff_norm] at hz
      have := Complex.abs_im_le_norm (z - x)
      rw [hz, Complex.sub_im, Complex.ofReal_im, sub_zero] at this
      exact this
    simpa using h
  have hmv : ‖F (0 : ℝ) - F (minLift n θ a : ℝ)‖ ≤
      Real.exp 1 * intervalNorm P * ‖(0 : ℝ) - minLift n θ a‖ := by
    refine convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x : ℝ => F x) (f' := fun x : ℝ => deriv F x) (fun x _ => ?_) (fun x _ => hder x)
      (Set.mem_univ _) (Set.mem_univ _)
    exact ((hFd x).hasDerivAt.comp_ofReal).hasDerivWithinAt
  have hF0 : F 0 = P.eval (Real.cos θ : ℂ) := by simp [hF]
  rw [Complex.ofReal_zero, ← hs, hFs, sub_zero, hF0, zero_sub, norm_neg, Real.norm_eq_abs] at hmv
  refine hmv.trans ?_
  have h := mul_le_mul_of_nonneg_left hat
    (mul_nonneg (Real.exp_pos 1).le (intervalNorm_nonneg P))
  linarith

/-- For `t₁ < 1/(2e)` the half bound holds at every density. -/
theorem norm_eval_lt_half_of_small {P : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hP0 : P ≠ 0)
    (hP : P.natDegree ≤ n) {θ d t₁ R : ℝ} (hd : 0 ≤ d) (ht₁ : 0 < t₁)
    (hsmall : t₁ < 1 / (2 * Real.exp 1)) (hR : t₁ < R)
    (hcount : HasCombinedCount P n θ d t₁ R) :
    ‖P.eval (Real.cos θ : ℂ)‖ < intervalNorm P / 2 := by
  refine (norm_eval_le_exp_mul hn hP hd ht₁ hR hcount).trans_lt ?_
  have h : Real.exp 1 * t₁ < 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hsmall
    linarith
  have := mul_lt_mul_of_pos_right h (intervalNorm_pos hP0)
  linarith

/-! ### The prove2me goal for the combined count -/

/-- The statement of the combined-root-count mission goal. -/
theorem combined_root_count (t₁ c₁ : ℝ) (ht : 0 < t₁) (hc : 0 < c₁) :
    ∃ t₂ : ℝ, t₁ < t₂ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n →
      ∀ P : ℂ[X], P.natDegree = n →
      ∀ θ : ℝ, θ ∈ Set.Ioo 0 π →
        HasCombinedCount P n θ (1 + c₁) t₁ t₂ →
        ‖P.eval (Real.cos θ : ℂ)‖ < intervalNorm P / 2 := by
  have hd : 1 < 1 + c₁ := by linarith
  set R := ((1 + c₁) * t₁ + π / 2 * Real.log (1 / (1 / 2))) / ((1 + c₁) - 1) + 1 with hR
  have hcut : ((1 + c₁) * t₁ + π / 2 * Real.log (1 / (1 / 2))) / ((1 + c₁) - 1) < R := by
    rw [hR]
    linarith
  refine ⟨R, cutoff_gt hd ht (by norm_num) (by norm_num) hcut, 0, fun n hn P hPn θ _ hcount => ?_⟩
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hPn
    omega
  have := norm_eval_lt_of_combinedCount (η := 1 / 2) (by omega : 1 ≤ n) hP0 hPn.le hd ht
    (by norm_num) (by norm_num) hcut hcount
  linarith

/-! ### Skipping scales -/

lemma intervalNorm_chebyshev (n : ℕ) : intervalNorm (Chebyshev.T ℂ n) = 1 := by
  have h : ∀ x : ℝ, (Chebyshev.T ℂ n).eval (x : ℂ) = ((Chebyshev.T ℝ n).eval x : ℝ) := by
    intro x
    exact (Chebyshev.complex_ofReal_eval_T x n).symm
  apply le_antisymm
  · refine intervalNorm_le _ fun x hx => ?_
    rw [h, Complex.norm_real, Real.norm_eq_abs]
    exact Polynomial.Chebyshev.abs_eval_T_real_le_one _ (abs_le.2 hx)
  · have := le_intervalNorm (Chebyshev.T ℂ n) (x := 1) (by norm_num)
    rw [h] at this
    simpa [Chebyshev.T_eval_one] using this

lemma chebyshev_eval_cos (n : ℕ) (θ : ℝ) :
    (Chebyshev.T ℂ n).eval (Real.cos θ : ℂ) = (Real.cos (n * θ) : ℂ) := by
  rw [Complex.ofReal_cos, Chebyshev.T_complex_cos]
  push_cast
  rfl

/-- **Omitting scales fails.** For `P = Tₙ`, `θ = π - 3π/(10n)`, `t₁ = π/4`, `d = 6/5`:
the scales whose positive endpoint is in range form a set containing an interval, all have
both endpoints in range, all satisfy the count, and yet the value exceeds half the norm. -/
theorem omission_counterexample {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : π / 4 < R) :
    let θ : ℝ := π - 3 * π / (10 * n)
    let P : ℂ[X] := Chebyshev.T ℂ n
    θ ∈ Set.Ioo 0 π ∧ π / 4 < min R (3 * π / 10) ∧
    (∀ t, π / 4 < t → (θ + t / n ≤ π ↔ t ≤ 3 * π / 10)) ∧
    (∀ t, π / 4 < t → t ≤ 3 * π / 10 →
      θ - t / n ∈ Set.Icc 0 π ∧ 2 * (6 / 5) * t / π < (windowCount P n θ t : ℝ)) ∧
    intervalNorm P / 2 < ‖P.eval (Real.cos θ : ℂ)‖ := by
  intro θ P
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi := pi_pos
  have hθ1 : 3 * π / (10 * n) ≤ 3 * π / 10 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have hθ2 : 0 < 3 * π / (10 * n) := by positivity
  have hθ : θ ∈ Set.Ioo 0 π := ⟨by simp only [θ]; linarith, by simp only [θ]; linarith⟩
  refine ⟨hθ, lt_min hR (by linarith), fun t ht => ?_, fun t ht1 ht2 => ?_, ?_⟩
  · have e : θ + t / n = π + (t - 3 * π / 10) / n := by
      simp only [θ]
      field_simp
      ring
    rw [e, add_le_iff_nonpos_right, div_le_iff₀ hn0, zero_mul, sub_nonpos]
  · have ht0 : 0 < t := by linarith
    have htn : t / n ≤ t := div_le_self ht0.le hn1
    have htn0 : 0 ≤ t / n := by positivity
    have e1 : θ + t / n = π - (3 * π / 10 - t) / n := by
      simp only [θ]
      field_simp
      ring
    have e2 : π - π / (2 * n) = θ - (π / 5) / n := by
      simp only [θ]
      field_simp
      ring
    have h1 : 0 ≤ (3 * π / 10 - t) / n := div_nonneg (by linarith) hn0.le
    have h2 : (π / 5) / n ≤ t / n := by gcongr; linarith
    have h3 : 0 ≤ (π / 5) / n := by positivity
    have h4 : θ - t / n ∈ Set.Icc 0 π :=
      ⟨by simp only [θ]; linarith, by linarith [hθ.2]⟩
    have h5 : θ + t / n ∈ Set.Icc 0 π := ⟨by linarith [hθ.1], by rw [e1]; linarith⟩
    refine ⟨h4, ?_⟩
    have hroot : (Real.cos (π - π / (2 * n)) : ℂ) ∈ P.roots := by
      have hP0 : P ≠ 0 := by
        intro h
        have h' := intervalNorm_chebyshev n
        change intervalNorm P = 1 at h'
        rw [h] at h'
        have := intervalNorm_le (0 : ℂ[X]) (B := 0) (by simp)
        linarith
      rw [mem_roots hP0, IsRoot.def, chebyshev_eval_cos]
      have : (n : ℝ) * (π - π / (2 * n)) = n * π - π / 2 := by field_simp
      rw [this, Real.cos_sub_pi_div_two, Real.sin_nat_mul_pi, Complex.ofReal_zero]
    have hmem : (Real.cos (π - π / (2 * n)) : ℂ) ∈ P.roots.filter fun z : ℂ =>
        z.im = 0 ∧ z.re ∈ Set.uIcc (Real.cos (θ - t / (n : ℝ)))
          (Real.cos (θ + t / (n : ℝ))) := by
      refine Multiset.mem_filter.2 ⟨hroot, Complex.ofReal_im _, ?_⟩
      rw [Complex.ofReal_re, Set.mem_uIcc]
      right
      rw [e2]
      have h6 : θ - (π / 5) / n ∈ Set.Icc 0 π :=
        ⟨by linarith [h4.1], by linarith [hθ.2]⟩
      have h7 : θ + 0 ≤ π := by linarith [hθ.2]
      constructor
      · have hle : θ - (π / 5) / n ≤ θ + t / n := by linarith
        exact Real.strictAntiOn_cos.antitoneOn h6 h5 hle
      · exact Real.strictAntiOn_cos.antitoneOn h4 h6 (by linarith)
    have hcard : 1 ≤ windowCount P n θ t := Multiset.card_pos_iff_exists_mem.2 ⟨_, hmem⟩
    have hlt : 2 * (6 / 5) * t / π < 1 := by
      rw [div_lt_one hpi]
      linarith
    exact hlt.trans_le (by exact_mod_cast hcard)
  · change intervalNorm (Chebyshev.T ℂ n) / 2 < _
    rw [intervalNorm_chebyshev, chebyshev_eval_cos, Complex.norm_real, Real.norm_eq_abs]
    have : (n : ℝ) * θ = n * π - 3 * π / 10 := by
      simp only [θ]
      field_simp
    rw [this, Real.cos_nat_mul_pi_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h1 : Real.cos (π / 3) < Real.cos (3 * π / 10) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) (by linarith) (by linarith)
    rw [Real.cos_pi_div_three] at h1
    exact h1.trans_le (le_abs_self _)

end ErdosSymmetricRootCounts
