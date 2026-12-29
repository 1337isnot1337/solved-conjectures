import Conjectures.HadamardGapDeficiency.Moments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Lacunary sums

This file contains the geometric sums (2) and Lemma 1 of the written proof. The frequencies `l`
are positive real numbers with `q * l k ≤ l (k + 1)`. Finite sums and the function
`ex ω t = e^{iωt}` come from `Conjectures.HadamardGapDeficiency.Moments`.
-/

open MeasureTheory Real Complex Filter Topology Finset

namespace HadamardGapLowerGrowth

export HadamardGapDeficiency (ex norm_ex continuous_ex ex_mul ex_zero Decay Lac S cub c2)

open HadamardGapDeficiency

/-! ### Geometric sums -/

/-- Positive frequencies of ratio at least `q > 1`. -/
structure Freq (q : ℝ) (l : ℕ → ℝ) : Prop where
  one_lt : 1 < q
  zero : 0 < l 0
  gap : ∀ k, q * l k ≤ l (k + 1)

/-- The constant `q / (q - 1)` of the geometric sums. -/
noncomputable def gc (q : ℝ) : ℝ := q / (q - 1)

lemma one_lt_gc {q : ℝ} (hq : 1 < q) : 1 < gc q := by
  rw [gc, one_lt_div (by linarith)]; linarith

namespace Freq
variable {q : ℝ} {l : ℕ → ℝ}

lemma pos (H : Freq q l) (k : ℕ) : 0 < l k := by
  induction k with
  | zero => exact H.zero
  | succ k ih => exact (mul_pos (by linarith [H.one_lt]) ih).trans_le (H.gap k)

lemma lt_succ (H : Freq q l) (k : ℕ) : l k < l (k + 1) := by
  have := H.gap k; nlinarith [H.one_lt, H.pos k]

lemma strictMono (H : Freq q l) : StrictMono l := strictMono_nat_of_lt_succ H.lt_succ

lemma lt_gap (H : Freq q l) {i j : ℕ} (h : i < j) : q * l i ≤ l j :=
  (H.gap i).trans (H.strictMono.monotone h)

lemma shift (H : Freq q l) (k : ℕ) : Freq q fun i => l (k + i) :=
  ⟨H.one_lt, H.pos _, fun i => H.gap (k + i)⟩

lemma smul (H : Freq q l) {t : ℝ} (ht : 0 < t) : Freq q fun i => l i * t :=
  ⟨H.one_lt, mul_pos H.zero ht, fun i => by
    have := H.gap i; nlinarith⟩

lemma sub (H : Freq q l) {m : ℝ} (h0 : 0 ≤ m) (hm : q * m ≤ l 0) : Freq q fun i => l i - m :=
  ⟨H.one_lt, by have := H.one_lt; have := H.zero; nlinarith, fun i => by
    have := H.gap i; have := H.one_lt; nlinarith⟩

lemma lac (H : Freq q l) : Lac q fun i => l i / l 0 :=
  ⟨H.one_lt, by simp [H.zero.ne'], fun i => by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (H.gap i) H.zero.le⟩

/-- Two different frequencies, one of which is at least `δ`, have a distance of at least
`(1 - 1 / q) δ`. -/
lemma le_abs_sub (H : Freq q l) {j k : ℕ} (hj : j ≠ k) {δ : ℝ} (hk : δ ≤ l k) :
    δ / gc q ≤ |l j - l k| := by
  have hq := H.one_lt
  have hq0 : 0 < q := by linarith
  have e : ∀ x, x / gc q = x - x / q := fun x => by
    have : q - 1 ≠ 0 := by linarith
    rw [gc]; field_simp
  have hg : 0 < gc q := by linarith [one_lt_gc hq]
  have key : ∀ i k, i < k → δ ≤ l k → δ / gc q ≤ l k - l i := fun i k h hk => by
    have h1 : l i ≤ l k / q := by rw [le_div_iff₀ hq0]; linarith [H.lt_gap h]
    have h2 : δ / gc q ≤ l k / gc q := by gcongr
    rw [e (l k)] at h2; linarith
  rcases Nat.lt_or_gt_of_ne hj with h | h
  · rw [abs_sub_comm]; exact (key j k h hk).trans (le_abs_self _)
  · exact (key k j h (hk.trans (H.strictMono.monotone h.le))).trans (le_abs_self _)

/-- The third sum in (2). -/
lemma sum_le (H : Freq q l) (k : ℕ) : ∑ i ∈ range (k + 1), l i ≤ gc q * l k := by
  have hq : 0 < q - 1 := by linarith [H.one_lt]
  rw [gc, div_mul_eq_mul_div, le_div_iff₀ hq]
  induction k with
  | zero => simp; nlinarith [H.zero]
  | succ k ih =>
    rw [sum_range_succ, add_mul]
    have := H.gap k
    nlinarith [H.pos k]

lemma sum_mul_exp_le (H : Freq q l) (k : ℕ) :
    ∑ i ∈ range (k + 1), l i * rexp (-l i) ≤ gc q * (1 - rexp (-l k)) := by
  have hq : 0 < q - 1 := by linarith [H.one_lt]
  rw [gc, div_mul_eq_mul_div, le_div_iff₀ hq]
  have key : ∀ u v : ℝ, (v - u) * rexp (-v) ≤ rexp (-u) - rexp (-v) := by
    intro u v
    have h1 := Real.add_one_le_exp (v - u)
    have h2 : rexp (-u) = rexp (v - u) * rexp (-v) := by rw [← Real.exp_add]; congr 1; ring
    rw [h2]; nlinarith [Real.exp_pos (-v)]
  induction k with
  | zero =>
    have := key 0 (l 0)
    simp only [neg_zero, Real.exp_zero, sub_zero] at this
    simp only [zero_add, sum_range_one]
    have h3 : 0 ≤ l 0 * rexp (-l 0) := mul_nonneg H.zero.le (Real.exp_pos _).le
    nlinarith
  | succ k ih =>
    rw [sum_range_succ, add_mul]
    have h1 := key (l k) (l (k + 1))
    have h2 := H.gap k
    have h3 : l (k + 1) * (q - 1) ≤ q * (l (k + 1) - l k) := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-l (k + 1))).le
    have := mul_le_mul_of_nonneg_left h1 (by linarith [H.one_lt] : 0 ≤ q)
    nlinarith

lemma summable_mul_exp' (H : Freq q l) : Summable fun i => l i * rexp (-l i) := by
  refine summable_of_sum_range_le (c := gc q)
    (fun i => mul_nonneg (H.pos i).le (Real.exp_pos _).le) fun k => ?_
  have h0 := one_lt_gc H.one_lt
  refine le_trans ?_ ((H.sum_mul_exp_le k).trans ?_)
  · rw [sum_range_succ]
    linarith [mul_nonneg (H.pos k).le (Real.exp_pos (-l k)).le]
  · nlinarith [Real.exp_pos (-l k)]

lemma tsum_mul_exp_le' (H : Freq q l) : ∑' i, l i * rexp (-l i) ≤ gc q := by
  refine H.summable_mul_exp'.tsum_le_of_sum_range_le fun k => ?_
  have h0 := one_lt_gc H.one_lt
  refine le_trans ?_ ((H.sum_mul_exp_le k).trans ?_)
  · rw [sum_range_succ]
    linarith [mul_nonneg (H.pos k).le (Real.exp_pos (-l k)).le]
  · nlinarith [Real.exp_pos (-l k)]

lemma summable_mul_exp (H : Freq q l) {t : ℝ} (ht : 0 < t) :
    Summable fun i => l i * rexp (-(l i * t)) := by
  refine ((H.smul ht).summable_mul_exp'.mul_right t⁻¹).congr fun i => ?_
  field_simp

/-- The second sum in (2). -/
lemma tsum_mul_exp_le (H : Freq q l) {t : ℝ} (ht : 0 < t) :
    ∑' i, l i * rexp (-(l i * t)) ≤ gc q / t := by
  rw [le_div_iff₀ ht, ← tsum_mul_right]
  refine le_of_eq_of_le (tsum_congr fun i => ?_) (H.smul ht).tsum_mul_exp_le'
  ring

lemma summable_exp (H : Freq q l) {t : ℝ} (ht : 0 < t) :
    Summable fun i => rexp (-(l i * t)) := by
  refine Summable.of_nonneg_of_le (fun i => (Real.exp_pos _).le) (fun i => ?_)
    ((H.summable_mul_exp ht).mul_left (l 0)⁻¹)
  rw [← mul_assoc]
  refine le_mul_of_one_le_left (Real.exp_pos _).le ?_
  rw [le_inv_mul_iff₀ H.zero, mul_one]
  exact H.strictMono.monotone (Nat.zero_le i)

/-- The first sum in (2), with the constant `q / (q - 1)`. -/
lemma tsum_exp_le (H : Freq q l) {t : ℝ} (ht : 0 < t) (h1 : 1 ≤ l 0 * t) :
    ∑' i, rexp (-(l i * t)) ≤ gc q := by
  refine le_trans ((H.summable_exp ht).tsum_le_tsum (fun i => ?_) (H.smul ht).summable_mul_exp')
    (H.smul ht).tsum_mul_exp_le'
  refine le_mul_of_one_le_left (Real.exp_pos _).le (h1.trans ?_)
  gcongr; exact H.strictMono.monotone (Nat.zero_le i)

end Freq

/-! ### Moments of finite sums -/

section
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {κ q s : ℝ} {l : ℕ → ℝ} {h : ℕ → ℂ}

/-- The mean of the square of a finite sum. -/
lemma norm_integral_S_sq_le (hν : Decay ν κ) (hκ : 0 ≤ κ) (H : Lac q l) (hs : 0 ≤ s)
    (hh : ∀ i, ‖h i‖ ≤ s) (n : ℕ) : ‖∫ t, S h l n t ^ 2 ∂ν‖ ≤ 2 * κ * s ^ 2 * cub q⁻¹ := by
  have hq := H.one_lt
  have hb : ∀ ω, 0 < ω → ∀ j, l j ≤ ω → ‖∫ t, ex ω t ∂ν‖ ≤ κ * (q⁻¹) ^ j := by
    intro ω hω j hj
    refine (hν ω hω.ne').trans ?_
    rw [abs_of_pos hω, div_eq_mul_inv]
    gcongr
    exact (inv_anti₀ (H.pos j) hj).trans (H.inv_le j)
  have main : ‖∫ t, S h l n t ^ 2 ∂ν‖
      ≤ ∑ i ∈ range n, 2 * κ * s ^ 2 * (((i : ℝ) + 1) ^ 3 * (q⁻¹) ^ i) := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      have e : ∀ t, S h l (n + 1) t ^ 2 = S h l n t ^ 2
          + (∑ i ∈ range n, 2 * h n * h i * ex (l i + l n) t + h n ^ 2 * ex (l n + l n) t) := by
        intro t
        have : ∑ i ∈ range n, 2 * h n * h i * ex (l i + l n) t
            = 2 * h n * S h l n t * ex (l n) t := by
          rw [S, mul_sum, sum_mul]
          exact sum_congr rfl fun i _ => by rw [← ex_mul]; ring
        rw [this, S_succ, ← ex_mul]; ring
      have i1 : Integrable (fun t => S h l n t ^ 2) ν :=
        integrable_of_bdd (by fun_prop) (C := (n * s) ^ 2) fun t => by
          rw [norm_pow]; gcongr; exact norm_S_le hh l n t
      have i2 : ∀ i ∈ range n, Integrable (fun t => 2 * h n * h i * ex (l i + l n) t) ν :=
        fun i _ => (integrable_ex _).const_mul _
      have i3 : Integrable (fun t => h n ^ 2 * ex (l n + l n) t) ν :=
        (integrable_ex _).const_mul _
      simp only [e]
      have i4 := integrable_finsetSum (μ := ν) (range n) i2
      have i5 : Integrable (fun t => ∑ i ∈ range n, 2 * h n * h i * ex (l i + l n) t
          + h n ^ 2 * ex (l n + l n) t) ν := i4.add i3
      rw [integral_add i1 i5,
        integral_add (integrable_finsetSum _ i2) i3, integral_finsetSum _ i2, sum_range_succ]
      refine (norm_add_le _ _).trans (add_le_add ih ((norm_add_le _ _).trans ?_))
      have b1 : ‖∑ i ∈ range n, ∫ t, 2 * h n * h i * ex (l i + l n) t ∂ν‖
          ≤ ∑ i ∈ range n, 2 * s * s * (κ * (q⁻¹) ^ n) := by
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [integral_const_mul, norm_mul, norm_mul, norm_mul, Complex.norm_two]
        gcongr
        · exact hh n
        · exact hh i
        · exact hb _ (add_pos (H.pos i) (H.pos n)) n (by linarith [H.pos i])
      have b2 : ‖∫ t, h n ^ 2 * ex (l n + l n) t ∂ν‖ ≤ s ^ 2 * (κ * (q⁻¹) ^ n) := by
        rw [integral_const_mul, norm_mul, norm_pow]
        gcongr
        · exact hh n
        · exact hb _ (add_pos (H.pos n) (H.pos n)) n (by linarith [H.pos n])
      refine (add_le_add b1 b2).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul]
      have h3 : (n : ℝ) * 2 + 1 ≤ 2 * ((n : ℝ) + 1) ^ 3 := by
        have := n.cast_nonneg (α := ℝ)
        nlinarith [mul_nonneg this this, mul_nonneg (mul_nonneg this this) this]
      have h4 : 0 ≤ κ * s ^ 2 * (q⁻¹) ^ n := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h3 h4]
  refine main.trans ?_
  rw [← mul_sum]
  gcongr
  exact sum_le_cub (by positivity) (inv_lt_one_of_one_lt₀ hq) n

end

/-- The fourth moment for `κ ≤ D`. The case `D = 2` is `HadamardGapDeficiency.fourth_moment`. -/
lemma fourth_moment_of_le {q : ℝ} (hq : 1 < q) (D : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (κ : ℝ), Decay ν κ → 0 ≤ κ → κ ≤ D →
    ∀ (l : ℕ → ℝ) (h : ℕ → ℂ) (s : ℝ) (n : ℕ), Lac q l →
    0 ≤ s → (∀ i, ‖h i‖ ≤ s) → ∑ i ∈ range n, ‖h i‖ ^ 2 ≤ s ^ 2 →
    ∫ t, ‖S h l n t‖ ^ 4 ∂ν ≤ C * s ^ 4 := by
  -- the first `p` terms are bounded and the others have a frequency at least `q ^ p`
  obtain ⟨C, hC, h4⟩ := fourth_moment hq
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt D hq
  refine ⟨8 * (p : ℝ) ^ 4 + 8 * C, by positivity, ?_⟩
  intro ν _ κ hν hκ hκD l h s n H hs hh hE
  have hqp : 0 < q ^ p := by positivity
  -- the later terms, seen from the scaled measure
  let ν' : Measure ℝ := ν.map (fun t => q ^ p * t)
  have hm : Measurable fun t : ℝ => q ^ p * t := by fun_prop
  have : IsProbabilityMeasure ν' :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hν' : Decay ν' (κ / q ^ p) := by
    intro ω hω
    rw [integral_map hm.aemeasurable (continuous_ex ω).aestronglyMeasurable]
    have e : ∀ t, ex ω (q ^ p * t) = ex (ω * q ^ p) t := fun t => by
      rw [ex, ex]; congr 2; push_cast; ring
    simp only [e]
    refine (hν _ (by positivity)).trans_eq ?_
    rw [abs_mul, abs_of_pos hqp]; field_simp
  let l' : ℕ → ℝ := fun i => l (p + i) / q ^ p
  let h' : ℕ → ℂ := fun i => if p + i < n then h (p + i) else 0
  have hl' : Lac q l' := ⟨hq, by
      simp only [l']; rw [le_div_iff₀ hqp, one_mul]; simpa using H.pow_le p, fun i => by
      simp only [l']; rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (H.gap (p + i)) hqp.le⟩
  have hh' : ∀ i, ‖h' i‖ ≤ s := fun i => by
    simp only [h']; split_ifs
    · exact hh _
    · simpa using hs
  have hE' : ∑ i ∈ range n, ‖h' i‖ ^ 2 ≤ s ^ 2 := by
    refine le_trans ?_ hE
    let g : ℕ → ℝ := fun i => if i < n then ‖h i‖ ^ 2 else 0
    have e1 : ∀ i, ‖h' i‖ ^ 2 = g (p + i) := fun i => by
      simp only [h', g]; split_ifs <;> simp
    have e2 : ∑ i ∈ range n, ‖h i‖ ^ 2 = ∑ i ∈ range (p + n), g i := by
      rw [← sum_subset (range_mono (Nat.le_add_left n p))]
      · exact sum_congr rfl fun i hi => by simp [g, mem_range.1 hi]
      · intro i _ hi; simp [g, mt mem_range.2 hi]
    rw [e2, sum_range_add, sum_congr rfl fun i _ => e1 i]
    exact le_add_of_nonneg_left (sum_nonneg fun i _ => by simp only [g]; split_ifs <;> positivity)
  have hk' : κ / q ^ p ≤ 2 := by rw [div_le_iff₀ hqp]; linarith
  have b := h4 ν' (κ / q ^ p) hν' (by positivity) hk' l' h' s n hl' hs hh' hE'
  rw [integral_map hm.aemeasurable (by fun_prop)] at b
  let h0 : ℕ → ℂ := fun i => if i < n then h i else 0
  have hh0 : ∀ i, ‖h0 i‖ ≤ s := fun i => by
    simp only [h0]; split_ifs
    · exact hh _
    · simpa using hs
  have split : ∀ t, S h l n t = S h0 l p t + S h' l' n (q ^ p * t) := by
    intro t
    have e1 : S h l n t = S h0 l (p + n) t := by
      rw [S, S, ← sum_subset (range_mono (Nat.le_add_left n p))]
      · exact sum_congr rfl fun i hi => by simp [h0, mem_range.1 hi]
      · intro i _ hi; simp [h0, mt mem_range.2 hi]
    rw [e1, S, S, S, sum_range_add]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [h0, h', l', ex]
    congr 4
    field_simp
  have hpt : ∀ t, ‖S h l n t‖ ^ 4 ≤ 8 * (p * s) ^ 4 + 8 * ‖S h' l' n (q ^ p * t)‖ ^ 4 := by
    intro t
    have h1 : ‖S h l n t‖ ≤ p * s + ‖S h' l' n (q ^ p * t)‖ := by
      rw [split t]
      exact (norm_add_le _ _).trans (by gcongr; exact norm_S_le hh0 l p t)
    have h2 := add_pow_le (show 0 ≤ (p : ℝ) * s by positivity)
      (norm_nonneg (S h' l' n (q ^ p * t))) 4
    calc _ ≤ (p * s + ‖S h' l' n (q ^ p * t)‖) ^ 4 := by gcongr
      _ ≤ _ := by norm_num at h2; linarith
  have i1 : Integrable (fun t => ‖S h' l' n (q ^ p * t)‖ ^ 4) ν := by
    refine integrable_of_bdd' (by fun_prop) (C := (n * s) ^ 4) fun t => ?_
    rw [abs_of_nonneg (by positivity)]
    gcongr; exact norm_S_le hh' l' n _
  calc _ ≤ ∫ t, (8 * (p * s) ^ 4 + 8 * ‖S h' l' n (q ^ p * t)‖ ^ 4) ∂ν :=
        integral_mono (integrable_S_sq hh n 4) ((integrable_const _).add (i1.const_mul 8)) hpt
    _ = 8 * (p * s) ^ 4 + 8 * ∫ t, ‖S h' l' n (q ^ p * t)‖ ^ 4 ∂ν := by
        rw [integral_add (integrable_const _) (i1.const_mul 8), integral_const_mul,
          integral_const_mul]; simp
    _ ≤ 8 * (p * s) ^ 4 + 8 * (C * s ^ 4) := by gcongr
    _ = _ := by ring

/-! ### Moments of infinite sums -/

/-- The sum `∑ h_i e^{i l_i t}`. -/
noncomputable def G (h : ℕ → ℂ) (l : ℕ → ℝ) (t : ℝ) : ℂ := ∑' i, h i * ex (l i) t

section
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {κ q s : ℝ} {l : ℕ → ℝ} {h : ℕ → ℂ}

lemma norm_term (h : ℕ → ℂ) (l : ℕ → ℝ) (i : ℕ) (t : ℝ) : ‖h i * ex (l i) t‖ = ‖h i‖ := by
  rw [norm_mul, norm_ex, mul_one]

lemma summable_term (hc : Summable fun i => ‖h i‖) (l : ℕ → ℝ) (t : ℝ) :
    Summable fun i => h i * ex (l i) t :=
  Summable.of_norm (hc.congr fun i => (norm_term h l i t).symm)

lemma continuous_G (hc : Summable fun i => ‖h i‖) (l : ℕ → ℝ) : Continuous (G h l) :=
  continuous_tsum (fun i => by fun_prop) hc fun i t => (norm_term h l i t).le

lemma norm_G_le (hc : Summable fun i => ‖h i‖) (l : ℕ → ℝ) (t : ℝ) :
    ‖G h l t‖ ≤ ∑' i, ‖h i‖ := by
  refine (norm_tsum_le_tsum_norm (hc.congr fun i => (norm_term h l i t).symm)).trans_eq ?_
  exact tsum_congr fun i => norm_term h l i t

lemma integrable_G {E : Type*} [NormedAddCommGroup E] (hc : Summable fun i => ‖h i‖)
    (l : ℕ → ℝ) {φ : ℂ → E} (hφ : Continuous φ) : Integrable (fun t => φ (G h l t)) ν := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (∑' i, ‖h i‖)).exists_bound_of_continuousOn
    hφ.continuousOn
  exact Integrable.of_bound (hφ.comp (continuous_G hc l)).aestronglyMeasurable B
    (Eventually.of_forall fun t => hB _ (by simpa using norm_G_le hc l t))

lemma tendsto_integral_S {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hc : Summable fun i => ‖h i‖) (l : ℕ → ℝ) {φ : ℂ → E} (hφ : Continuous φ) :
    Tendsto (fun n => ∫ t, φ (S h l n t) ∂ν) atTop (𝓝 (∫ t, φ (G h l t) ∂ν)) := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (∑' i, ‖h i‖)).exists_bound_of_continuousOn
    hφ.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (hφ.comp (continuous_S h l n)).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun t => hB _ ?_) (Eventually.of_forall fun t => ?_)
  · rw [mem_closedBall_zero_iff, S]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_term]
    exact hc.sum_le_tsum _ fun i _ => norm_nonneg _
  · exact (hφ.tendsto _).comp (summable_term hc l t).hasSum.tendsto_sum_nat

lemma summable_sq (hc : Summable fun i => ‖h i‖) : Summable fun i => ‖h i‖ ^ 2 := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun k => ‖h k‖) hc ?_
  filter_upwards [hc.tendsto_atTop_zero.eventually_le_const zero_lt_one] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [norm_nonneg (h k)]

end

/-- The moments of an absolutely convergent lacunary sum for a probability measure whose
characteristic function decays like `κ / |ω|`. This is Lemma 1 of the written proof in the form in
which it is used. -/
theorem lac_moments {q : ℝ} (hq : 1 < q) (D : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (κ : ℝ), Decay ν κ → 0 ≤ κ →
    ∀ (l : ℕ → ℝ) (h : ℕ → ℂ) (s : ℝ), Freq q l → κ / l 0 ≤ D → (Summable fun i => ‖h i‖) →
    (∀ i, ‖h i‖ ≤ s) →
    ‖∫ t, G h l t ∂ν‖ ≤ C * (κ / l 0) * s ∧
    ‖∫ t, G h l t ^ 2 ∂ν‖ ≤ C * (κ / l 0) * s ^ 2 ∧
    |∫ t, ‖G h l t‖ ^ 2 ∂ν - ∑' i, ‖h i‖ ^ 2| ≤ C * (κ / l 0) * s ^ 2 ∧
    ∫ t, ‖G h l t‖ ^ 4 ∂ν ≤ C * (∑' i, ‖h i‖ ^ 2) ^ 2 := by
  obtain ⟨C, hC, h4⟩ := fourth_moment_of_le hq D
  have hcub : 0 ≤ cub q⁻¹ := cub_nonneg (by positivity)
  have hg : 0 < 1 - q⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hq)
  have hc2 : 0 ≤ c2 q := by unfold c2; positivity
  refine ⟨C + 2 * cub q⁻¹ + c2 q, by positivity, ?_⟩
  intro ν _ κ hν hκ l h s H hD hc hh
  have hs : 0 ≤ s := (norm_nonneg _).trans (hh 0)
  have h0 := H.zero
  let ν' : Measure ℝ := ν.map (fun t => l 0 * t)
  have hm : Measurable fun t : ℝ => l 0 * t := by fun_prop
  have : IsProbabilityMeasure ν' :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hν' : Decay ν' (κ / l 0) := by
    intro ω hω
    rw [integral_map hm.aemeasurable (continuous_ex ω).aestronglyMeasurable]
    have e : ∀ t, ex ω (l 0 * t) = ex (ω * l 0) t := fun t => by
      rw [ex, ex]; congr 2; push_cast; ring
    simp only [e]
    refine (hν _ (by positivity)).trans_eq ?_
    rw [abs_mul, abs_of_pos h0]; field_simp
  have hκ' : 0 ≤ κ / l 0 := by positivity
  have L := H.lac
  have e : ∀ n t, S h (fun i => l i / l 0) n (l 0 * t) = S h l n t := by
    intro n t
    refine sum_congr rfl fun i _ => ?_
    rw [ex, ex]; congr 4; field_simp
  have tr : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : ℂ → E), Continuous φ →
      ∀ n, ∫ t, φ (S h (fun i => l i / l 0) n t) ∂ν' = ∫ t, φ (S h l n t) ∂ν := by
    intro E _ _ φ hφ n
    have h1 : Continuous fun t => φ (S h (fun i => l i / l 0) n t) := hφ.comp (continuous_S _ _ _)
    rw [integral_map hm.aemeasurable h1.aestronglyMeasurable]
    simp only [e]
  have hsq := summable_sq hc
  have hT : 0 ≤ ∑' i, ‖h i‖ ^ 2 := tsum_nonneg fun _ => by positivity
  have hd : 0 ≤ (κ / l 0) * s := by positivity
  have hd2 : 0 ≤ (κ / l 0) * s ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_of_tendsto (tendsto_integral_S hc l continuous_id).norm
      (Eventually.of_forall fun n => ?_)
    have h1 := tr _ continuous_id n
    simp only [id] at h1
    have := norm_integral_S_le hν' hκ' L hs hh n
    rw [h1] at this
    refine this.trans ?_
    nlinarith [mul_nonneg hd hC, mul_nonneg hd hcub, mul_nonneg hd hc2]
  · refine le_of_tendsto (tendsto_integral_S hc l (continuous_pow 2)).norm
      (Eventually.of_forall fun n => ?_)
    have := norm_integral_S_sq_le hν' hκ' L hs hh n
    rw [tr (fun z => z ^ 2) (continuous_pow 2) n] at this
    refine this.trans ?_
    nlinarith [mul_nonneg hd2 hC, mul_nonneg hd2 hcub, mul_nonneg hd2 hc2]
  · have hφ : Continuous fun z : ℂ => ‖z‖ ^ 2 := by fun_prop
    refine le_of_tendsto ((tendsto_integral_S hc l hφ).sub hsq.hasSum.tendsto_sum_nat).abs
      (Eventually.of_forall fun n => ?_)
    have := second_moment hν' hκ' L hs hh n
    rw [tr (fun z => ‖z‖ ^ 2) hφ n] at this
    refine this.trans ?_
    nlinarith [mul_nonneg hd2 hC, mul_nonneg hd2 hcub, mul_nonneg hd2 hc2]
  · have hφ : Continuous fun z : ℂ => ‖z‖ ^ 4 := by fun_prop
    refine le_of_tendsto (tendsto_integral_S hc l hφ) (Eventually.of_forall fun n => ?_)
    have h1 : ∀ i, ‖h i‖ ≤ √(∑' i, ‖h i‖ ^ 2) := fun i =>
      Real.le_sqrt_of_sq_le (hsq.le_tsum i fun _ _ => by positivity)
    have := h4 ν' (κ / l 0) hν' hκ' hD _ h _ n L (Real.sqrt_nonneg _) h1 (by
      rw [Real.sq_sqrt hT]; exact hsq.sum_le_tsum _ fun _ _ => by positivity)
    rw [tr (fun z => ‖z‖ ^ 4) hφ n,
      show √(∑' i, ‖h i‖ ^ 2) ^ 4 = (√(∑' i, ‖h i‖ ^ 2) ^ 2) ^ 2 by ring,
      Real.sq_sqrt hT] at this
    refine this.trans ?_
    gcongr
    linarith

/-! ### The mean value over an interval -/

/-- The uniform distribution on the interval `(a, b]`. -/
noncomputable def iv (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (b - a)⁻¹ • volume.restrict (Set.Ioc a b)

variable {a b : ℝ}

lemma isProb_iv (h : a < b) : IsProbabilityMeasure (iv a b) := ⟨by
  have : 0 < b - a := sub_pos.2 h
  rw [iv, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ this.ne', ENNReal.ofReal_one]⟩

lemma integral_iv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : a < b) (φ : ℝ → E) :
    ∫ t, φ t ∂iv a b = (b - a)⁻¹ • ∫ t in Set.Ioc a b, φ t := by
  have : 0 < b - a := sub_pos.2 h
  rw [iv, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

lemma ae_iv (a b : ℝ) : ∀ᵐ t ∂iv a b, t ∈ Set.Ioc a b :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _

lemma decay_iv (h : a < b) : Decay (iv a b) (2 / (b - a)) := by
  intro ω hω
  have hb : 0 < b - a := sub_pos.2 h
  have hw : (ω : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hω) I_ne_zero
  rw [integral_iv h, ← intervalIntegral.integral_of_le h.le, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hb)]
  have e : ∀ t, ex ω t = cexp (ω * I * t) := fun t => by rw [ex]; congr 1; push_cast; ring
  simp only [e]
  rw [integral_exp_mul_complex hw, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, ← e, ← e]
  have h2 : ‖ex ω b - ex ω a‖ ≤ 2 := (norm_sub_le _ _).trans (by
    rw [norm_ex, norm_ex]; norm_num)
  have : 0 < |ω| := abs_pos.2 hω
  calc _ ≤ (b - a)⁻¹ * (2 / |ω|) := by gcongr
    _ = _ := by field_simp

/-- **Lemma 1** of the written proof. The interval is `(a, b]`, the index set `K` has least element
`k₀`, the number `δ = 1 / (|I| n_{k₀})` is at most 2, and the frequencies are `n_k - m` with
`0 ≤ m ≤ n_{k₀} / q`. The constant depends only on `q`. -/
theorem lemma_one {q : ℝ} (hq : 1 < q) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ → ℝ), Freq q n → ∀ a b : ℝ, a < b → ∀ (K : Set ℕ) (k₀ : ℕ), IsLeast K k₀ →
    1 / ((b - a) * n k₀) ≤ 2 → ∀ m : ℝ, 0 ≤ m → m ≤ n k₀ / q →
    ∀ h : ℕ → ℂ, (∀ k ∈ K, ‖h k‖ ≤ 2) → (Summable fun k : K => ‖h k‖) →
    let δ := 1 / ((b - a) * n k₀)
    let H : ℝ → ℂ := fun θ => ∑' k : K, h k * cexp (((n k - m) * θ : ℝ) * I)
    let T := ∑' k : K, ‖h k‖ ^ 2
    ‖∫ θ, H θ ∂iv a b‖ ≤ C * δ ∧ ‖∫ θ, H θ ^ 2 ∂iv a b‖ ≤ C * δ ∧
    |∫ θ, ‖H θ‖ ^ 2 ∂iv a b - T| ≤ C * δ ∧ ∫ θ, ‖H θ‖ ^ 4 ∂iv a b ≤ C * (T ^ 2 + δ) := by
  have hq0 : 0 < 1 - q⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hq)
  obtain ⟨C, hC, hmain⟩ := lac_moments hq (4 / (1 - q⁻¹))
  refine ⟨C * (2 / (1 - q⁻¹)) * 4 + C, by positivity, ?_⟩
  intro n hn a b hab K k₀ hK hδ m hm0 hm h hh hc δ H T
  have := isProb_iv hab
  have hb : 0 < b - a := sub_pos.2 hab
  have hnk := hn.pos k₀
  have hδ0 : 0 < δ := by positivity
  let g : ℕ → ℂ := K.indicator h
  let g' : ℕ → ℂ := fun i => g (k₀ + i)
  have hF : Freq q fun i => n (k₀ + i) - m :=
    (hn.shift k₀).sub hm0 (by simpa [mul_comm] using (le_div_iff₀ (by linarith)).1 hm)
  have hgn : ∀ k, ‖g k‖ = K.indicator (fun k => ‖h k‖) k := fun k => by
    simp only [g]; exact norm_indicator_eq_indicator_norm _ _
  have hgs : Summable fun k => ‖g k‖ := by
    simp only [hgn]; exact summable_subtype_iff_indicator.1 hc
  have hg's : Summable fun i => ‖g' i‖ := hgs.comp_injective (add_right_injective k₀)
  have hg2 : ∀ i, ‖g' i‖ ≤ 2 := fun i => by
    simp only [g', g, Set.indicator]; split_ifs with hi
    · exact hh _ hi
    · simp
  -- sums over `K` are sums over the shifted sequence
  have hsum : ∀ {E : Type} [NormedAddCommGroup E] (φ : ℕ → E), (∀ k ∉ K, φ k = 0) →
      ∑' k : K, φ k = ∑' i, φ (k₀ + i) := by
    intro E _ φ hφ
    have h1 : Function.support φ ⊆ K := fun k hk => by_contra fun h => hk (hφ k h)
    rw [tsum_subtype_eq_of_support_subset h1]
    refine ((add_right_injective k₀).tsum_eq fun k hk => ?_).symm
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (hK.2 (h1 hk))
    exact ⟨i, rfl⟩
  have eH : ∀ θ, H θ = G g' (fun i => n (k₀ + i) - m) θ := by
    intro θ
    have h1 := hsum (fun k => g k * ex (n k - m) θ) fun k hk => by simp [g, hk]
    rw [G, ← h1]
    exact tsum_congr fun k => by simp [g, ex]
  have eT : T = ∑' i, ‖g' i‖ ^ 2 := by
    have h1 := hsum (fun k => ‖g k‖ ^ 2) fun k hk => by simp [g, hk]
    rw [← h1]
    exact tsum_congr fun k => by simp [g]
  have hkap : 2 / (b - a) / (n (k₀ + 0) - m) ≤ 2 / (1 - q⁻¹) * δ := by
    have h1 : (1 - q⁻¹) * n k₀ ≤ n (k₀ + 0) - m := by
      rw [div_eq_mul_inv] at hm; simp only [add_zero]; linarith
    calc _ ≤ 2 / (b - a) / ((1 - q⁻¹) * n k₀) := by gcongr
      _ = _ := by simp only [δ]; field_simp
  have hkap0 : 0 ≤ 2 / (b - a) / (n (k₀ + 0) - m) := div_nonneg (by positivity) hF.zero.le
  obtain ⟨h1, h2, h3, h4⟩ := hmain (iv a b) (2 / (b - a)) (decay_iv hab) (by positivity)
    (fun i => n (k₀ + i) - m) g' 2 hF (hkap.trans (by
      calc _ ≤ 2 / (1 - q⁻¹) * 2 := by gcongr
        _ = _ := by ring)) hg's hg2
  simp only [eH, eT]
  have hle : C * (2 / (b - a) / (n (k₀ + 0) - m)) ≤ C * (2 / (1 - q⁻¹)) * δ := by
    rw [mul_assoc]; gcongr
  have hx : 0 ≤ C * (2 / (1 - q⁻¹)) * δ := by positivity
  have hy : 0 ≤ C * δ := by positivity
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_, h4.trans ?_⟩
  · linarith
  · linarith
  · linarith
  · have h5 : 0 ≤ (∑' i, ‖g' i‖ ^ 2) ^ 2 := sq_nonneg _
    have h6 : 0 ≤ C * (2 / (1 - q⁻¹)) * 4 := by positivity
    nlinarith [mul_nonneg h6 h5]

end HadamardGapLowerGrowth
