import Mathlib.Tactic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Two questions of Burr and Erdős on perturbed sequences

Formalization of the written result in `results/burr-erdos-perturbed-sequences`.

Sequences are functions `ℕ → ℕ` indexed from zero, so the term `s n` is the paper's
`s_{n+1}`. Sums use distinct indices and include the empty sum.

Main statements:

* `gap_lemma` — the alternating sums with a gap of width `J` (Section 2);
* `no_subcomplete_bounded` — every bounded perturbation misses arbitrarily large integers in
  every residue class (Section 4);
* `boundedS_asymptotic` — the sequence of Section 4 is asymptotic to a positive multiple of
  `φ^n`;
* `exists_linear_holes`, `exists_progression_of_power` — under bounds `⌊n^p⌋` with `p > 1`
  some perturbation has only `O(n)` holes, and if the bounds are eventually at least `⌊n^p⌋`
  some perturbation has a whole residue class among its sums (Section 5);
* `obstruction_iff`, `subcompleteness_threshold` — Theorem 1;
* `example_three`, `example_eight`, `no_complete_unit_perturbation` — Theorem 2.
-/

namespace BurrErdosPerturbedSequences

open Filter Topology Finset
open scoped goldenRatio

/-! ## Definitions -/

/-- `m` is a sum of terms of `s` with distinct indices. -/
def IsIndexedSum (s : ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ I : Finset ℕ, (∑ i ∈ I, s i) = m

/-- Every sufficiently large integer is an indexed sum. -/
def IsCompleteSequence (s : ℕ → ℕ) : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m → IsIndexedSum s m

/-- The indexed sums contain an infinite arithmetic progression of positive step. -/
def IsSubcompleteSequence (s : ℕ → ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, IsIndexedSum s (a + k * d)

/-- `t n` lies between `s n` and `s n + X n`. -/
def IsUpwardPerturbation (s t X : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, s n ≤ t n ∧ t n ≤ s n + X n

/-- The successive ratios of `s` tend to the golden ratio. -/
def GoldenRatioGrowth (s : ℕ → ℕ) : Prop :=
  Tendsto (fun n : ℕ => (s (n + 1) : ℝ) / (s n : ℝ)) atTop (𝓝 φ)

/-- Some positive sequence with ratio limit `φ` has no subcomplete `X`-perturbation. -/
def HasSubcompletenessObstruction (X : ℕ → ℕ) : Prop :=
  ∃ s : ℕ → ℕ, (∀ n : ℕ, 0 < s n) ∧ GoldenRatioGrowth s ∧
    ∀ t : ℕ → ℕ, IsUpwardPerturbation s t X → ¬ IsSubcompleteSequence t

/-- The sum of the first `n` terms. -/
def tot (t : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, t i

lemma tot_succ (t : ℕ → ℕ) (n : ℕ) : tot t (n + 1) = tot t n + t n := sum_range_succ _ _

/-! ## Elementary facts about the golden ratio and recursive inequalities -/

lemma phi_gt : (1.6 : ℝ) < φ := by
  have h := Real.goldenRatio_sq
  have h1 := Real.one_lt_goldenRatio
  by_contra h2
  have := mul_nonneg (sub_nonneg.2 (not_lt.1 h2)) (show (0 : ℝ) ≤ φ + 0.6 by linarith)
  nlinarith only [this, h]

lemma phi_lt : φ < (1.7 : ℝ) := by
  have h := Real.goldenRatio_sq
  have h1 := Real.one_lt_goldenRatio
  by_contra h2
  have := mul_nonneg (sub_nonneg.2 (not_lt.1 h2)) (show (0 : ℝ) ≤ φ + 0.7 by linarith)
  nlinarith only [this, h]

lemma phi_inv : φ⁻¹ = φ - 1 := by
  refine inv_eq_of_mul_eq_one_right ?_
  linear_combination Real.goldenRatio_sq

lemma tendsto_zero_of_recurrence {x : ℕ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b < 1) (hx : ∀ n, 0 ≤ x n)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, x (n + 2) ≤ a * x (n + 1) + b * x n + ε) :
    Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set c := a + b with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h ((1 - c) * (ε / 2)) (by
    have : 0 < 1 - c := by linarith
    positivity))
  set z : ℕ → ℝ := fun n => max (max (x n - ε / 2) (x (n + 1) - ε / 2)) 0 with hz
  have hz0 : ∀ n, 0 ≤ z n := fun n => le_max_right _ _
  have step : ∀ n ≥ N, x (n + 2) - ε / 2 ≤ c * z n := by
    intro n hn
    have h1 := hN n hn
    have h2 : x n - ε / 2 ≤ z n := le_trans (le_max_left _ _) (le_max_left _ _)
    have h3 : x (n + 1) - ε / 2 ≤ z n := le_trans (le_max_right _ _) (le_max_left _ _)
    have h4 := mul_le_mul_of_nonneg_left h2 hb
    have h5 := mul_le_mul_of_nonneg_left h3 ha
    rw [hc] at h1 ⊢
    linear_combination h1 + h4 + h5
  have hcz : ∀ n, c * z n ≤ z n := fun n => mul_le_of_le_one_left (hz0 n) hab.le
  have mono : ∀ n ≥ N, z (n + 1) ≤ z n := by
    intro n hn
    refine max_le (max_le ?_ ?_) (hz0 n)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact (step n hn).trans (hcz n)
  have two : ∀ n ≥ N, z (n + 2) ≤ c * z n := by
    intro n hn
    refine max_le (max_le (step n hn) ?_) (mul_nonneg hc0 (hz0 n))
    exact (step (n + 1) (by omega)).trans (mul_le_mul_of_nonneg_left (mono n hn) hc0)
  have geo : ∀ k, z (N + 2 * k) ≤ c ^ k * z N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := two (N + 2 * k) (by omega)
      rw [show N + 2 * (k + 1) = N + 2 * k + 2 by ring, pow_succ']
      calc _ ≤ c * z (N + 2 * k) := this
        _ ≤ c * (c ^ k * z N) := mul_le_mul_of_nonneg_left ih hc0
        _ = _ := by ring
  have : Tendsto (fun k => c ^ k * z N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hab).mul_const (z N)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (this.eventually_lt_const (half_pos hε))
  have anti : ∀ m n, N ≤ m → m ≤ n → z n ≤ z m := by
    intro m n hm hmn
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih => exact (mono n (by omega)).trans ih
  refine ⟨N + 2 * K, fun n hn => ?_⟩
  have h1 : z n < ε / 2 :=
    ((anti (N + 2 * K) n (by omega) hn).trans (geo K)).trans_lt (hK K le_rfl)
  have h2 : x n - ε / 2 ≤ z n := le_trans (le_max_left _ _) (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx n)]
  linarith

lemma tendsto_zero_of_contraction {x η : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hx : ∀ n, 0 ≤ x n) (hη : Tendsto η atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, x (n + 1) ≤ a * x n + η n) : Tendsto x atTop (𝓝 0) := by
  refine tendsto_zero_of_recurrence ha le_rfl (by simpa using ha1) hx fun ε hε => ?_
  have h1 := (tendsto_add_atTop_nat 1).eventually h
  have h2 := (tendsto_add_atTop_nat 1).eventually (hη.eventually_le_const hε)
  filter_upwards [h1, h2] with n h1 h2
  linarith [show x (n + 1 + 1) = x (n + 2) from rfl]

lemma tendsto_zero_of_ratio {y : ℕ → ℝ} {l : ℝ} (hl : l < 1) (hy : ∀ n, 0 < y n)
    (h : Tendsto (fun n => y (n + 1) / y n) atTop (𝓝 l)) : Tendsto y atTop (𝓝 0) := by
  have hl0 : 0 ≤ l :=
    ge_of_tendsto' h fun n => (div_pos (hy _) (hy _)).le
  refine tendsto_zero_of_contraction (a := (l + 1) / 2) (η := fun _ => 0)
    (by linarith) (by linarith) (fun n => (hy n).le) tendsto_const_nhds ?_
  filter_upwards [h.eventually_le_const (show l < (l + 1) / 2 by linarith)] with n hn
  rw [div_le_iff₀ (hy n)] at hn
  linarith

/-- A linear recursion with convergent coefficients. -/
lemma tendsto_affine {x α β : ℕ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hx : ∀ n, 0 ≤ x n) (hα : Tendsto α atTop (𝓝 a)) (hβ : Tendsto β atTop (𝓝 b))
    (h : ∀ n, x (n + 1) = α n * x n + β n) : Tendsto x atTop (𝓝 (b / (1 - a))) := by
  set a' := (a + 1) / 2 with ha'
  have ha'0 : 0 ≤ a' := by positivity
  have ha'1 : a' < 1 := by rw [ha']; linarith
  set K := (b + 1) / (1 - a') with hK
  have hKe : a' * K + (b + 1) = K := by
    rw [hK]; field_simp [show (1 - a') ≠ 0 by linarith]; ring
  have hbd : Tendsto (fun n => max (x n - K) 0) atTop (𝓝 0) := by
    refine tendsto_zero_of_contraction (η := fun _ => 0) ha'0 ha'1
      (fun n => le_max_right _ _) tendsto_const_nhds ?_
    filter_upwards [hα.eventually_le_const (show a < a' by rw [ha']; linarith),
      hβ.eventually_le_const (show b < b + 1 by linarith)] with n h1 h2
    rw [add_zero]
    refine max_le ?_ (mul_nonneg ha'0 (le_max_right _ _))
    have h3 : α n * x n ≤ a' * x n := mul_le_mul_of_nonneg_right h1 (hx n)
    have h4 : a' * (x n - K) ≤ a' * max (x n - K) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) ha'0
    rw [h n]
    linear_combination h3 + h2 + h4 + hKe
  have hbound : ∀ᶠ n in atTop, x n ≤ K + 1 := by
    filter_upwards [hbd.eventually_le_const one_pos] with n hn
    have := (le_max_left (x n - K) 0).trans hn
    linarith
  set L := b / (1 - a) with hL
  have hLe : a * L + b = L := by
    rw [hL]; field_simp [show (1 - a) ≠ 0 by linarith]; ring
  have : Tendsto (fun n => |x n - L|) atTop (𝓝 0) := by
    refine tendsto_zero_of_contraction
      (η := fun n => |α n - a| * (K + 1) + |β n - b|) ha ha1 (fun n => abs_nonneg _) ?_ ?_
    · have h1 := (tendsto_sub_nhds_zero_iff.2 hα).abs.mul_const (K + 1)
      have h2 := (tendsto_sub_nhds_zero_iff.2 hβ).abs
      simpa using h1.add h2
    filter_upwards [hbound] with n hn
    have e : x (n + 1) - L = a * (x n - L) + ((α n - a) * x n + (β n - b)) := by
      rw [h n]; linear_combination hLe
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg ha]
    gcongr
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (hx n)]
    gcongr
  exact tendsto_sub_nhds_zero_iff.1 ((tendsto_zero_iff_abs_tendsto_zero _).2 this)

/-! ## Ratios of the prefix totals -/

section Ratios

variable {t : ℕ → ℕ} (hpos : ∀ n, 0 < t n) (hr : GoldenRatioGrowth t)
include hpos hr

omit hr in
lemma castpos (n : ℕ) : (0 : ℝ) < t n := by exact_mod_cast hpos n

omit hpos in
lemma inv_ratio : Tendsto (fun n => (t n : ℝ) / t (n + 1)) atTop (𝓝 φ⁻¹) := by
  have := hr.inv₀ Real.goldenRatio_ne_zero
  simpa only [inv_div] using this

lemma tot_succ_div : Tendsto (fun n => (tot t (n + 1) : ℝ) / t n) atTop (𝓝 (φ + 1)) := by
  have hc := castpos hpos
  have h1 : φ⁻¹ < 1 := by rw [phi_inv]; linarith [phi_lt]
  have h2 := tendsto_affine (x := fun n => (tot t (n + 1) : ℝ) / t n)
    (α := fun n => (t n : ℝ) / t (n + 1)) (β := fun _ => 1) (a := φ⁻¹) (b := 1)
    (by positivity) h1 (fun n => by positivity) (inv_ratio hr) tendsto_const_nhds (by
      intro n
      have := (hc n).ne'
      have := (hc (n + 1)).ne'
      rw [tot_succ t (n + 1)]
      push_cast
      field_simp)
  have e : 1 / (1 - φ⁻¹) = φ + 1 := by
    rw [phi_inv, div_eq_iff (by linarith [phi_lt])]
    linear_combination Real.goldenRatio_sq
  rwa [e] at h2

lemma tot_div : Tendsto (fun n => (tot t n : ℝ) / t n) atTop (𝓝 φ) := by
  have := (tot_succ_div hpos hr).sub_const 1
  rw [add_sub_cancel_right] at this
  refine this.congr fun n => ?_
  have := (castpos hpos n).ne'
  rw [tot_succ]; push_cast; field_simp; ring

end Ratios

/-! ## Section 2: gaps at alternating sums -/

/-- The paper's `U_{2k+1}`. -/
def alt (t : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ range (k + 1), t (2 * i)

/-- **Section 2.** A super-Fibonacci sequence with first term at least `J + 1` misses the `J`
integers below each alternating sum `t 0 + t 2 + ⋯ + t (2k)`. -/
theorem gap_lemma (t : ℕ → ℕ) (J : ℕ) (h0 : J + 1 ≤ t 0) (h1 : t 0 ≤ t 1)
    (hrec : ∀ n, t n + t (n + 1) ≤ t (n + 2)) (k j : ℕ) (hj : 1 ≤ j) (hjJ : j ≤ J) :
    ¬ IsIndexedSum t (alt t k - j) := by
  have mono : Monotone t := by
    refine monotone_nat_of_le_succ fun n => ?_
    cases n with
    | zero => exact h1
    | succ n => have := hrec n; change t (n + 1) ≤ t (n + 2); omega
  have hsub : ∀ (I : Finset ℕ) (n v : ℕ), (∑ i ∈ I, t i) = v → v < t n → I ⊆ range n := by
    intro I n v hI hv i hi
    rw [mem_range]
    by_contra hc
    have h2 := mono (not_lt.1 hc)
    have h3 := single_le_sum (f := t) (fun i _ => Nat.zero_le _) hi
    omega
  set B : ℕ → ℕ := fun k => ∑ i ∈ range k, t (2 * i + 1) with hB
  have Bs : ∀ k, B (k + 1) = B k + t (2 * k + 1) := fun k => sum_range_succ _ _
  have As : ∀ k, alt t (k + 1) = alt t k + t (2 * k + 2) := fun k => by
    unfold alt; rw [sum_range_succ]; rfl
  have E : ∀ k, B k + J + 1 ≤ t (2 * k) := by
    intro k
    induction k with
    | zero => simpa [hB] using h0
    | succ k ih =>
      have := hrec (2 * k)
      rw [Bs, show 2 * (k + 1) = 2 * k + 2 by ring]
      omega
  have O : ∀ k, alt t k ≤ t (2 * k + 1) := by
    intro k
    induction k with
    | zero => simpa [alt] using h1
    | succ k ih =>
      have := hrec (2 * k + 1)
      rw [As, show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring]
      rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring] at this
      omega
  have pre : ∀ k, tot t (2 * k + 2) = alt t k + B (k + 1) := by
    intro k
    induction k with
    | zero => simp [tot, alt, hB, sum_range_succ]
    | succ k ih =>
      rw [As, Bs (k + 1), show 2 * (k + 1) + 2 = 2 * k + 2 + 1 + 1 by ring,
        tot_succ, tot_succ, ih, show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by ring]
      ring
  induction k with
  | zero =>
    rintro ⟨I, hI⟩
    have e : alt t 0 = t 0 := by simp [alt]
    rw [e] at hI
    have := hsub I 0 _ hI (by omega)
    rw [range_zero, subset_empty] at this
    rw [this, sum_empty] at hI
    omega
  | succ k ih =>
    rintro ⟨I, hI⟩
    have hA := O (k + 1)
    have hE := E (k + 1)
    rw [show 2 * (k + 1) = 2 * k + 2 by ring] at hE hA
    have hBs := Bs k
    have h2 : I ⊆ range (2 * k + 2 + 1) := by
      refine hsub I _ _ hI ?_
      have : t 0 ≤ alt t (k + 1) := by
        unfold alt
        exact single_le_sum (f := fun i => t (2 * i)) (fun i _ => Nat.zero_le _)
          (mem_range.2 (Nat.succ_pos _))
      omega
    have hA2 := As k
    have hmem : 2 * k + 2 ∈ I := by
      by_contra hc
      have h3 : I ⊆ range (2 * k + 2) := by
        intro i hi
        have h4 := h2 hi
        rw [mem_range] at h4 ⊢
        have : i ≠ 2 * k + 2 := fun e => hc (e ▸ hi)
        omega
      have h4 : (∑ i ∈ I, t i) ≤ tot t (2 * k + 2) := sum_le_sum_of_subset h3
      rw [pre] at h4
      omega
    refine ih ⟨I.erase (2 * k + 2), ?_⟩
    have := sum_erase_add I t hmem
    have h5 : J + 1 ≤ alt t k := by
      refine h0.trans ?_
      unfold alt
      exact single_le_sum (f := fun i => t (2 * i)) (fun i _ => Nat.zero_le _)
        (mem_range.2 (Nat.succ_pos _))
    omega

lemma le_alt (t : ℕ → ℕ) (c : ℕ) (h : ∀ i, c ≤ t i) (k : ℕ) : (k + 1) * c ≤ alt t k := by
  unfold alt
  calc (k + 1) * c = ∑ _i ∈ range (k + 1), c := by simp
    _ ≤ _ := sum_le_sum fun i _ => h _

lemma not_complete_of_gap (t : ℕ → ℕ) (h0 : 2 ≤ t 0) (h1 : t 0 ≤ t 1)
    (hrec : ∀ n, t n + t (n + 1) ≤ t (n + 2)) : ¬ IsCompleteSequence t := by
  rintro ⟨N, hN⟩
  have mono : Monotone t := by
    refine monotone_nat_of_le_succ fun n => ?_
    cases n with
    | zero => exact h1
    | succ n => have := hrec n; change t (n + 1) ≤ t (n + 2); omega
  have h2 := le_alt t 2 (fun i => h0.trans (mono (Nat.zero_le i))) N
  exact gap_lemma t 1 h0 h1 hrec N 1 le_rfl le_rfl (hN _ (by omega))

/-! ## Section 3: two subcomplete sequences without complete perturbations -/

/-- The interval criterion: if each term is at most one more than the sum of the earlier ones,
the sums of each prefix fill the interval from zero to its total. -/
lemma prefix_sums_fill (b : ℕ → ℕ) (h : ∀ n, b n ≤ tot b n + 1) (n m : ℕ) (hm : m ≤ tot b n) :
    ∃ I ⊆ range n, ∑ i ∈ I, b i = m := by
  induction n generalizing m with
  | zero => exact ⟨∅, by simp, by simp [tot] at hm; simp [hm]⟩
  | succ n ih =>
    rw [tot_succ] at hm
    by_cases h1 : m ≤ tot b n
    · obtain ⟨I, hI, e⟩ := ih m h1
      exact ⟨I, hI.trans (range_subset_range.2 n.le_succ), e⟩
    · have := h n
      obtain ⟨I, hI, e⟩ := ih (m - b n) (by omega)
      have hn : n ∉ I := fun hc => by simpa using hI hc
      refine ⟨insert n I, ?_, ?_⟩
      · rw [range_add_one]; exact insert_subset_insert _ hI
      · rw [sum_insert hn, e]; omega

lemma isIndexedSum_mul_iff (b : ℕ → ℕ) (c : ℕ) (hb : ∀ n, 0 < b n)
    (h : ∀ n, b n ≤ tot b n + 1) (m : ℕ) :
    IsIndexedSum (fun n => c * b n) m ↔ c ∣ m := by
  constructor
  · rintro ⟨I, rfl⟩
    exact dvd_sum fun i _ => dvd_mul_right _ _
  · rintro ⟨q, rfl⟩
    have hq : ∀ n, n ≤ tot b n := fun n => by
      simpa [tot] using card_nsmul_le_sum (range n) b 1 (fun i _ => hb i)
    obtain ⟨I, -, e⟩ := prefix_sums_fill b h q q (hq q)
    exact ⟨I, by rw [← mul_sum, e]⟩

/-- A super-Fibonacci sequence whose surplus is small compared with its terms has ratio limit
`φ`. -/
lemma growth_of_recurrence (u a : ℕ → ℕ) (hu0 : ∀ n, 0 < u n) (hu1 : u 0 ≤ u 1)
    (hu : ∀ n, u (n + 2) = u (n + 1) + u n + a n)
    (ha : Tendsto (fun n => (a n : ℝ) / u (n + 1)) atTop (𝓝 0)) : GoldenRatioGrowth u := by
  have mono : ∀ n, u n ≤ u (n + 1) := by
    intro n
    cases n with
    | zero => exact hu1
    | succ n => have := hu n; change u (n + 1) ≤ u (n + 2); omega
  have hc : ∀ n, (0 : ℝ) < u n := fun n => by exact_mod_cast hu0 n
  set r : ℕ → ℝ := fun n => (u (n + 1) : ℝ) / u n with hr
  have hr1 : ∀ n, 1 ≤ r n := fun n => by
    rw [hr]; dsimp only
    rw [one_le_div (hc n)]; exact_mod_cast mono n
  have step : ∀ n, r (n + 1) - φ = (φ - r n) / (φ * r n) + (a n : ℝ) / u (n + 1) := by
    intro n
    have := (hc n).ne'
    have := (hc (n + 1)).ne'
    have := Real.goldenRatio_ne_zero
    have e : (u (n + 2) : ℝ) = u (n + 1) + u n + a n := by exact_mod_cast hu n
    have e2 : (φ - r n) / (φ * r n) = (r n)⁻¹ - φ⁻¹ := by
      have : r n ≠ 0 := by linarith [hr1 n]
      field_simp
    have e3 : r (n + 1) = 1 + (r n)⁻¹ + (a n : ℝ) / u (n + 1) := by
      simp only [hr]
      rw [show n + 1 + 1 = n + 2 from rfl, e]; field_simp
    rw [e2, e3, phi_inv]; ring
  have : Tendsto (fun n => |r n - φ|) atTop (𝓝 0) := by
    refine tendsto_zero_of_contraction (a := φ⁻¹) (η := fun n => (a n : ℝ) / u (n + 1))
      (inv_nonneg.2 Real.goldenRatio_pos.le) (by rw [phi_inv]; linarith [phi_lt])
      (fun n => abs_nonneg _) ha (Eventually.of_forall fun n => ?_)
    rw [step n]
    refine (abs_add_le _ _).trans (add_le_add ?_ (abs_of_nonneg (by positivity)).le)
    have h0 : 0 < φ * r n := mul_pos Real.goldenRatio_pos (by linarith [hr1 n])
    rw [abs_div, abs_of_pos h0, abs_sub_comm, inv_mul_eq_div]
    gcongr
    exact le_mul_of_one_le_right Real.goldenRatio_pos.le (hr1 n)
  exact tendsto_sub_nhds_zero_iff.1 ((tendsto_zero_iff_abs_tendsto_zero _).2 this)

lemma phi_pow_le (u : ℕ → ℕ) (h0 : 1 ≤ u 0) (h1 : 2 ≤ u 1)
    (hu : ∀ n, u (n + 1) + u n ≤ u (n + 2)) (n : ℕ) : φ ^ n ≤ (u n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using h0
  | one =>
    have : (2 : ℝ) ≤ u 1 := by exact_mod_cast h1
    rw [pow_one]; linarith [phi_lt]
  | more n ih1 ih2 =>
    have e : φ ^ (n + 2) = φ ^ (n + 1) + φ ^ n := by
      rw [pow_add, Real.goldenRatio_sq, pow_succ]; ring
    have : (u (n + 1) : ℝ) + u n ≤ u (n + 2) := by exact_mod_cast hu n
    rw [e]; linarith

/-- Ratio limit `φ` implies growth slower than `2^n`. -/
lemma little_two_pow (s : ℕ → ℕ) (hs : ∀ n, 0 < s n) (hr : GoldenRatioGrowth s) :
    Tendsto (fun n => (s n : ℝ) / 2 ^ (n + 1)) atTop (𝓝 0) := by
  have hc : ∀ n, (0 : ℝ) < s n := fun n => by exact_mod_cast hs n
  refine tendsto_zero_of_ratio (l := φ / 2) (by linarith [phi_lt])
    (fun n => div_pos (hc n) (by positivity)) ?_
  refine (hr.div_const 2).congr fun n => ?_
  have := (hc n).ne'
  rw [pow_succ 2 (n + 1)]
  field_simp

/-- The paper's `F_{n+2} - 1` in zero-based indexing. -/
def fibMinusOne (n : ℕ) : ℕ := Nat.fib (n + 3) - 1

/-- **Theorem 2, first example**: `s_n = 3 (F_{n+2} - 1)`. Its sums are exactly the multiples of
three, it is `o(2^n)`, its ratios tend to `φ`, and no unit perturbation is complete. -/
theorem example_three :
    let s : ℕ → ℕ := fun n => 3 * (Nat.fib (n + 3) - 1)
    (∀ n, 0 < s n) ∧ (∀ m, IsIndexedSum s m ↔ 3 ∣ m) ∧ GoldenRatioGrowth s ∧
      Tendsto (fun n => (s n : ℝ) / 2 ^ (n + 1)) atTop (𝓝 0) ∧
      ∀ t, IsUpwardPerturbation s t (fun _ => 1) → ¬ IsCompleteSequence t := by
  intro s
  set b : ℕ → ℕ := fibMinusOne with hb
  have hs : ∀ n, s n = 3 * b n := fun n => rfl
  have fibge : ∀ n, 2 ≤ Nat.fib (n + 3) := fun n =>
    le_trans (by decide : 2 ≤ Nat.fib 3) (Nat.fib_mono (by omega))
  have b0 : b 0 = 1 := by decide
  have b1 : b 1 = 2 := by decide
  have brec : ∀ n, b (n + 2) = b (n + 1) + b n + 1 := by
    intro n
    have h1 := fibge n
    have h2 := fibge (n + 1)
    have h3 : Nat.fib (n + 2 + 3) = Nat.fib (n + 3) + Nat.fib (n + 1 + 3) := Nat.fib_add_two
    simp only [hb, fibMinusOne]
    omega
  have bpos : ∀ n, 0 < b n := fun n => by
    have := fibge n; simp only [hb, fibMinusOne]; omega
  have bfill : ∀ n, b n ≤ tot b n + 1 := by
    intro n
    match n with
    | 0 => simp [b0, tot]
    | 1 => simp [b0, b1, tot]
    | n + 2 =>
      have h1 := brec n
      have h2 := tot_succ b n
      have h3 : tot b (n + 2) = tot b (n + 1) + b (n + 1) := tot_succ b (n + 1)
      omega
  have spos : ∀ n, 0 < s n := fun n => by have := bpos n; rw [hs]; omega
  have srec : ∀ n, s (n + 2) = s (n + 1) + s n + 3 := fun n => by
    simp only [hs, brec]; ring
  have hg : GoldenRatioGrowth s := by
    refine growth_of_recurrence s (fun _ => 3) spos (by simp [hs, b0, b1]) srec ?_
    have h1 : ∀ n, φ ^ n ≤ (b n : ℝ) :=
      phi_pow_le b (by omega) (by omega) (fun n => by rw [brec]; omega)
    have h2 : Tendsto (fun n => 3 * (φ⁻¹) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 Real.goldenRatio_pos.le)
        (by rw [phi_inv]; linarith [phi_lt])).const_mul 3
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) h2
    rw [inv_pow, ← div_eq_mul_inv]
    have h3 : φ ^ n ≤ (s (n + 1) : ℝ) := by
      refine (h1 n).trans ?_
      have := brec n
      have : b n ≤ s (n + 1) := by
        have h4 : b n ≤ b (n + 1) := by
          cases n with
          | zero => rw [b0, b1]; omega
          | succ n => have := brec n; change b (n + 1) ≤ b (n + 2); omega
        rw [hs]; omega
      exact_mod_cast this
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos Real.goldenRatio_pos _) h3
  refine ⟨spos, isIndexedSum_mul_iff b 3 bpos bfill, hg, little_two_pow s spos hg,
    fun t ht => ?_⟩
  have key : ∀ n, s n ≤ t n ∧ t n ≤ s n + 1 := ht
  have e0 := key 0
  have e1 := key 1
  simp only [hs, b0, b1] at e0 e1
  refine not_complete_of_gap t (by omega) (by omega) (fun n => ?_)
  have h0 := key n
  have h1 := key (n + 1)
  have h2 := key (n + 2)
  have := srec n
  omega

/-- The surplus `⌈φ^(n-1)⌉` of the second example. -/
noncomputable def surplus (n : ℕ) : ℕ := ⌈φ ^ n / φ⌉₊

/-- The second example's base sequence. -/
noncomputable def bigB : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 => bigB (n + 1) + bigB n + surplus n

lemma bigB_rec (n : ℕ) : bigB (n + 2) = bigB (n + 1) + bigB n + surplus n := by
  rw [bigB]

lemma phi_pow_le_bigB (n : ℕ) : φ ^ n ≤ (bigB n : ℝ) :=
  phi_pow_le bigB (by simp [bigB]) (by simp [bigB]) (fun n => by rw [bigB_rec]; omega) n

lemma bigB_pos (n : ℕ) : 0 < bigB n := by
  have := (pow_pos Real.goldenRatio_pos n).trans_le (phi_pow_le_bigB n)
  exact_mod_cast this

lemma bigB_fill (n : ℕ) : bigB n ≤ tot bigB n + 1 := by
  match n with
  | 0 => simp [bigB, tot]
  | 1 => simp [bigB, tot]
  | n + 2 =>
    have h : surplus n ≤ tot bigB n + 1 := by
      cases n with
      | zero =>
        have : surplus 0 ≤ 1 := by
          unfold surplus
          rw [Nat.ceil_le]
          have := Real.one_lt_goldenRatio
          simpa using inv_le_one_of_one_le₀ this.le
        omega
      | succ n =>
        have : surplus (n + 1) ≤ bigB n := by
          unfold surplus
          rw [Nat.ceil_le, pow_succ, mul_div_cancel_right₀ _ Real.goldenRatio_ne_zero]
          exact phi_pow_le_bigB n
        rw [tot_succ]; omega
    have h2 : bigB (n + 1) ≤ tot bigB (n + 1) + 1 := by
      have := bigB_fill (n + 1); exact this
    rw [tot_succ bigB (n + 1), bigB_rec]
    have e := tot_succ bigB n
    omega

lemma bigB_mono (n : ℕ) : bigB n ≤ bigB (n + 1) := by
  cases n with
  | zero => simp [bigB]
  | succ n => have := bigB_rec n; change bigB (n + 1) ≤ bigB (n + 2); omega

lemma bigB_lower (n : ℕ) : (n : ℝ) * φ ^ n / φ ^ 2 ≤ bigB (n + 1) + bigB n / φ := by
  have hp := Real.goldenRatio_pos
  induction n with
  | zero => simp [bigB]; positivity
  | succ n ih =>
    have e : (bigB (n + 1 + 1) : ℝ) + bigB (n + 1) / φ
        = φ * (bigB (n + 1) + bigB n / φ) + surplus n := by
      rw [show n + 1 + 1 = n + 2 from rfl, bigB_rec]
      push_cast
      rw [div_eq_mul_inv, div_eq_mul_inv, phi_inv]
      have : φ * (bigB n * (φ - 1)) = (bigB n : ℝ) := by
        linear_combination (bigB n : ℝ) * Real.goldenRatio_sq
      linear_combination -this
    have h1 : φ ^ n / φ ≤ (surplus n : ℝ) := Nat.le_ceil _
    have h2 := mul_le_mul_of_nonneg_left ih hp.le
    have e2 : ((n + 1 : ℕ) : ℝ) * φ ^ (n + 1) / φ ^ 2
        = φ * ((n : ℝ) * φ ^ n / φ ^ 2) + φ ^ n / φ := by
      push_cast
      field_simp
      ring
    rw [e, e2]
    exact add_le_add h2 h1

lemma bigB_growth_aux :
    Tendsto (fun n => (surplus n : ℝ) / bigB (n + 1)) atTop (𝓝 0) := by
  have hp := Real.goldenRatio_pos
  have h1 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h2 := h1.const_mul (φ ^ 2 * (1 + φ⁻¹) * (φ⁻¹ + 1))
  rw [mul_zero] at h2
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h2
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hu : (0 : ℝ) < bigB (n + 1) := by exact_mod_cast bigB_pos _
  have hl : (n : ℝ) * φ ^ n / φ ^ 2 ≤ bigB (n + 1) * (1 + φ⁻¹) := by
    refine (bigB_lower n).trans ?_
    rw [mul_add, mul_one, ← div_eq_mul_inv]
    gcongr
    exact bigB_mono n
  have hs : (surplus n : ℝ) ≤ φ ^ n * (φ⁻¹ + 1) := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ φ ^ n / φ by positivity)).le
    unfold surplus
    refine this.trans ?_
    rw [mul_add, mul_one, ← div_eq_mul_inv]
    have := one_le_pow₀ (n := n) Real.one_lt_goldenRatio.le
    linarith
  rw [mul_one_div, div_le_div_iff₀ hu hn']
  have h3 := mul_le_mul_of_nonneg_right hs hn'.le
  have h4 := mul_le_mul_of_nonneg_left hl (show 0 ≤ φ ^ 2 * (φ⁻¹ + 1) by positivity)
  have e : φ ^ 2 * (φ⁻¹ + 1) * ((n : ℝ) * φ ^ n / φ ^ 2) = φ ^ n * (φ⁻¹ + 1) * n := by
    field_simp
  rw [e] at h4
  exact h3.trans (h4.trans_eq (by ring))

/-- **Theorem 2, second example**: `s_n = 8 b_n`. Its sums are exactly the multiples of eight,
it is `o(2^n)`, its ratios tend to `φ`, and no perturbation with bounds `⌊φ^n⌋` is complete. -/
theorem example_eight :
    let s : ℕ → ℕ := fun n => 8 * bigB n
    (∀ n, 0 < s n) ∧ (∀ m, IsIndexedSum s m ↔ 8 ∣ m) ∧ GoldenRatioGrowth s ∧
      Tendsto (fun n => (s n : ℝ) / 2 ^ (n + 1)) atTop (𝓝 0) ∧
      ∀ t, IsUpwardPerturbation s t (fun n => ⌊φ ^ (n + 1)⌋₊) → ¬ IsCompleteSequence t := by
  intro s
  have spos : ∀ n, 0 < s n := fun n => Nat.mul_pos (by norm_num) (bigB_pos n)
  have hg : GoldenRatioGrowth s := by
    refine growth_of_recurrence s (fun n => 8 * surplus n) spos (by simp [s, bigB])
      (fun n => by simp only [s, bigB_rec]; ring) ?_
    refine bigB_growth_aux.congr fun n => ?_
    simp only [s, Nat.cast_mul, Nat.cast_ofNat]
    rw [mul_div_mul_left _ _ (by norm_num : (8 : ℝ) ≠ 0)]
  refine ⟨spos, isIndexedSum_mul_iff bigB 8 bigB_pos bigB_fill, hg, little_two_pow s spos hg,
    fun t ht => ?_⟩
  have hp := Real.goldenRatio_pos
  have e0 := ht 0
  have e1 := ht 1
  have f0 : ⌊φ ^ (0 + 1)⌋₊ ≤ 1 := by
    refine Nat.lt_succ_iff.1 ((Nat.floor_lt (by positivity)).2 ?_)
    simp; linarith [phi_lt]
  simp only [s, bigB] at e0 e1
  refine not_complete_of_gap t (by omega) (by omega) (fun n => ?_)
  have h0 := (ht n).2
  have h1 := (ht (n + 1)).2
  have h2 := (ht (n + 2)).1
  have key : ⌊φ ^ (n + 1)⌋₊ + ⌊φ ^ (n + 1 + 1)⌋₊ ≤ 8 * surplus n := by
    have a := Nat.floor_le (pow_nonneg hp.le (n + 1))
    have b := Nat.floor_le (pow_nonneg hp.le (n + 1 + 1))
    have c : φ ^ n / φ ≤ (surplus n : ℝ) := Nat.le_ceil _
    have d : φ ^ (n + 1) + φ ^ (n + 1 + 1) ≤ 8 * (φ ^ n / φ) := by
      have q : φ ^ 4 = 3 * φ + 2 := by
        linear_combination (φ ^ 2 + φ + 2) * Real.goldenRatio_sq
      have e : φ ^ (n + 1) + φ ^ (n + 1 + 1) = φ ^ 4 * (φ ^ n / φ) := by
        have : φ ^ (n + 1) + φ ^ (n + 1 + 1) = φ ^ n * φ ^ 3 := by
          rw [pow_add φ (n + 1) 1, pow_succ]
          linear_combination (-(φ ^ n) * φ) * Real.goldenRatio_sq
        rw [this]; field_simp
      rw [e]
      gcongr
      rw [q]; linarith [phi_lt]
    have : ((⌊φ ^ (n + 1)⌋₊ + ⌊φ ^ (n + 1 + 1)⌋₊ : ℕ) : ℝ) ≤ ((8 * surplus n : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have := bigB_rec n
  simp only [s] at h0 h1 h2
  omega

/-- **Theorem 2.** There is a subcomplete sequence which is `o(2^n)` and has no complete unit
perturbation. -/
theorem no_complete_unit_perturbation :
    ∃ s : ℕ → ℕ, (∀ n : ℕ, 0 < s n) ∧ IsSubcompleteSequence s ∧
      Tendsto (fun n : ℕ => (s n : ℝ) / (2 : ℝ) ^ (n + 1)) atTop (𝓝 0) ∧
      ∀ t : ℕ → ℕ, IsUpwardPerturbation s t (fun _ => 1) → ¬ IsCompleteSequence t := by
  obtain ⟨h1, h2, -, h4, h5⟩ := example_three
  refine ⟨_, h1, ⟨0, 3, by norm_num, fun k => ?_⟩, h4, h5⟩
  exact (h2 _).2 ⟨k, by ring⟩

/-! ## Section 4: bounded perturbations can all fail to be subcomplete -/

/-- The bounded obstruction. The term of even index `2k` (for `k ≥ 1`) is `1` modulo
`Nat.sqrt k`. -/
def boundedS (B : ℕ) : ℕ → ℕ
  | 0 => B + 4
  | 1 => 4 * B + 10
  | n + 2 =>
    let m := boundedS B n + boundedS B (n + 1) + 2 * B + 2
    if n % 2 = 0 then m + (1 + Nat.sqrt (n / 2 + 1) - m % Nat.sqrt (n / 2 + 1))
      % Nat.sqrt (n / 2 + 1) else m

lemma boundedS_rec (B n : ℕ) : ∃ e ≤ n, boundedS B (n + 2)
    = boundedS B (n + 1) + boundedS B n + (2 * B + 2 + e) := by
  rw [boundedS]
  split
  · have hpos : 0 < Nat.sqrt (n / 2 + 1) := Nat.sqrt_pos.2 (Nat.succ_pos _)
    have hle := Nat.sqrt_le_self (n / 2 + 1)
    refine ⟨(1 + Nat.sqrt (n / 2 + 1)
      - (boundedS B n + boundedS B (n + 1) + 2 * B + 2) % Nat.sqrt (n / 2 + 1))
        % Nat.sqrt (n / 2 + 1), ?_, by omega⟩
    have := Nat.mod_lt (1 + Nat.sqrt (n / 2 + 1)
      - (boundedS B n + boundedS B (n + 1) + 2 * B + 2) % Nat.sqrt (n / 2 + 1)) hpos
    omega
  · exact ⟨0, Nat.zero_le _, by ring⟩

lemma boundedS_mod (B k D : ℕ) (hk : 0 < k) (hD : Nat.sqrt k = D) :
    boundedS B (2 * k) ≡ 1 [MOD D] := by
  have hD0 : 0 < D := hD ▸ Nat.sqrt_pos.2 hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (j + 1) = 2 * j + 2 by ring, boundedS]
  rw [ite_eq_left (by omega), show 2 * j / 2 + 1 = j + 1 by omega, hD]
  generalize boundedS B (2 * j) + boundedS B (2 * j + 1) + 2 * B + 2 = m
  have h1 := Nat.mod_lt m hD0
  have h2 := Nat.div_add_mod m D
  refine (Nat.ModEq.add_left m (Nat.mod_modEq _ D)).trans ?_
  have e : m + (1 + D - m % D) = 1 + D * (m / D + 1) := by
    rw [mul_add, mul_one]; omega
  rw [e]
  simp [Nat.ModEq, Nat.add_mul_mod_self_left]

lemma boundedS_ge (B n : ℕ) : B + 4 ≤ boundedS B n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [boundedS]
  | one => simp [boundedS]; omega
  | more n ih1 ih2 =>
    obtain ⟨e, -, h⟩ := boundedS_rec B n
    omega

lemma boundedS_growth (B : ℕ) : GoldenRatioGrowth (boundedS B) := by
  have hp := Real.goldenRatio_pos
  have pos : ∀ n, 0 < boundedS B n := fun n => by have := boundedS_ge B n; omega
  have h01 : boundedS B 0 ≤ boundedS B 1 := by simp [boundedS]; omega
  choose e he hr using boundedS_rec B
  refine growth_of_recurrence _ (fun n => 2 * B + 2 + e n) pos h01 hr ?_
  have low : ∀ n, φ ^ n ≤ (boundedS B n : ℝ) :=
    phi_pow_le _ (pos 0) (by simp [boundedS]) (fun n => by rw [hr]; omega)
  have l1 : φ⁻¹ < 1 := by rw [phi_inv]; linarith [phi_lt]
  have l0 : 0 ≤ φ⁻¹ := inv_nonneg.2 hp.le
  have t1 := (tendsto_pow_atTop_nhds_zero_of_lt_one l0 l1).const_mul ((2 * B + 2 : ℕ) : ℝ)
  have t2 := tendsto_self_mul_const_pow_of_lt_one l0 l1
  have t3 := t1.add t2
  rw [mul_zero, add_zero] at t3
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) t3
  have h1 : φ ^ n ≤ (boundedS B (n + 1) : ℝ) :=
    (pow_le_pow_right₀ Real.one_lt_goldenRatio.le n.le_succ).trans (low _)
  have h2 : ((2 * B + 2 + e n : ℕ) : ℝ) ≤ ((2 * B + 2 : ℕ) : ℝ) + n := by
    exact_mod_cast Nat.add_le_add_left (he n) _
  rw [← add_mul, inv_pow, ← div_eq_mul_inv]
  exact div_le_div₀ (by positivity) h2 (pow_pos hp _) h1

/-- The bounded obstruction grows exactly like a positive constant times `φ^n`. -/
theorem boundedS_asymptotic (B : ℕ) :
    ∃ c > 0, Tendsto (fun n => (boundedS B n : ℝ) / φ ^ n) atTop (𝓝 c) := by
  have hp := Real.goldenRatio_pos
  choose e he hr using boundedS_rec B
  set u : ℕ → ℝ := fun n => boundedS B n with hu
  set v : ℕ → ℝ := fun n => (u (n + 1) + u n / φ) / φ ^ n with hv
  have vs : ∀ n, v (n + 1) = v n + ((2 * B + 2 + e n : ℕ) : ℝ) / φ ^ (n + 1) := by
    intro n
    have h1 : u (n + 2) = u (n + 1) + u n + ((2 * B + 2 + e n : ℕ) : ℝ) := by
      simp only [hu]; exact_mod_cast hr n
    have key : u (n + 2) + u (n + 1) / φ
        = φ * (u (n + 1) + u n / φ) + ((2 * B + 2 + e n : ℕ) : ℝ) := by
      rw [h1, div_eq_mul_inv, div_eq_mul_inv, phi_inv]
      linear_combination (-(u n)) * Real.goldenRatio_sq
    simp only [hv]
    rw [show n + 1 + 1 = n + 2 from rfl, key, pow_succ]
    field_simp
  have vmono : Monotone v := monotone_nat_of_le_succ fun n => by
    rw [vs]; exact le_add_of_nonneg_right (by positivity)
  have l1 : ‖φ⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.2 hp.le), phi_inv]; linarith [phi_lt]
  have summ : Summable fun n : ℕ => (((2 * B + 2 : ℕ) : ℝ) + n) * (φ⁻¹) ^ n := by
    have s1 := (summable_geometric_of_norm_lt_one l1).mul_left ((2 * B + 2 : ℕ) : ℝ)
    have s2 := summable_pow_mul_geometric_of_norm_lt_one 1 l1
    simp only [pow_one] at s2
    simpa only [add_mul] using s1.add s2
  have vbd : ∀ n, v n ≤ v 0 + ∑' k : ℕ, (((2 * B + 2 : ℕ) : ℝ) + k) * (φ⁻¹) ^ k := by
    intro n
    have h1 : ∀ n, v n ≤ v 0 + ∑ k ∈ range n, (((2 * B + 2 : ℕ) : ℝ) + k) * (φ⁻¹) ^ k := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [vs, sum_range_succ, ← add_assoc]
        refine add_le_add ih ?_
        rw [inv_pow, ← div_eq_mul_inv]
        refine div_le_div₀ (by positivity) ?_ (pow_pos hp _)
          (pow_le_pow_right₀ Real.one_lt_goldenRatio.le n.le_succ)
        exact_mod_cast Nat.add_le_add_left (he n) _
    refine (h1 n).trans ?_
    gcongr
    exact summ.sum_le_tsum _ (fun k _ => by positivity)
  have bdd : BddAbove (Set.range v) := ⟨_, by rintro _ ⟨n, rfl⟩; exact vbd n⟩
  have vlim := tendsto_atTop_ciSup vmono bdd
  set L := ⨆ n, v n with hL
  have v0 : 0 < v 0 := by
    have : (0 : ℝ) < u 1 := by
      simp only [hu]; exact_mod_cast (show 0 < boundedS B 1 by have := boundedS_ge B 1; omega)
    have : (0 : ℝ) ≤ u 0 / φ := by positivity
    simp only [hv, pow_zero, div_one]; linarith
  have Lpos : 0 < L := v0.trans_le (le_ciSup bdd 0)
  set c := (L / φ) / (1 + (φ ^ 2)⁻¹) with hc
  refine ⟨c, by positivity, ?_⟩
  set y : ℕ → ℝ := fun n => u n / φ ^ n with hy
  have ys : ∀ n, y (n + 1) = v n / φ - (φ ^ 2)⁻¹ * y n := by
    intro n
    simp only [hy, hv]
    rw [pow_succ]
    field_simp
    ring
  have ce : c = L / φ - (φ ^ 2)⁻¹ * c := by
    have : (1 + (φ ^ 2)⁻¹) * c = L / φ := by
      rw [hc]; field_simp
    linear_combination this
  have q0 : (0 : ℝ) ≤ (φ ^ 2)⁻¹ := by positivity
  have q1 : (φ ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀
    (one_lt_pow₀ Real.one_lt_goldenRatio two_ne_zero)
  have : Tendsto (fun n => |y n - c|) atTop (𝓝 0) := by
    refine tendsto_zero_of_contraction (η := fun n => |v n / φ - L / φ|) q0 q1
      (fun n => abs_nonneg _) ?_ (Eventually.of_forall fun n => ?_)
    · simpa using ((vlim.div_const φ).sub_const (L / φ)).abs
    have e : y (n + 1) - c = (v n / φ - L / φ) + (-((φ ^ 2)⁻¹ * (y n - c))) := by
      rw [ys]; linear_combination -ce
    rw [e]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_neg, abs_mul, abs_of_nonneg q0, add_comm]
  exact tendsto_sub_nhds_zero_iff.1 ((tendsto_zero_iff_abs_tendsto_zero _).2 this)

/-- **Section 4.** For each constant bound `B` there is a positive sequence with ratio limit `φ`
all of whose `B`-perturbations miss arbitrarily large integers in every residue class of every
modulus. -/
theorem no_subcomplete_bounded (B : ℕ) :
    (∀ n, 0 < boundedS B n) ∧ GoldenRatioGrowth (boundedS B) ∧
      ∀ t, IsUpwardPerturbation (boundedS B) t (fun _ => B) →
        ∀ d, 0 < d → ∀ r N, ∃ m ≥ N, m % d = r % d ∧ ¬ IsIndexedSum t m := by
  refine ⟨fun n => by have := boundedS_ge B n; omega, boundedS_growth B,
    fun t ht d hd r N => ?_⟩
  have key : ∀ n, boundedS B n ≤ t n ∧ t n ≤ boundedS B n + B := ht
  have h0 := key 0
  have h1 := key 1
  have e0 : boundedS B 0 = B + 4 := by simp [boundedS]
  have e1 : boundedS B 1 = 4 * B + 10 := by simp [boundedS]
  have hrec : ∀ n, t n + t (n + 1) ≤ t (n + 2) := by
    intro n
    have a := key n
    have b := key (n + 1)
    have c := key (n + 2)
    obtain ⟨e, -, h⟩ := boundedS_rec B n
    omega
  have gap := gap_lemma t (B + 1) (by omega) (by omega) hrec
  have tge : ∀ i, B + 4 ≤ t i := fun i => (boundedS_ge B i).trans (ht i).1
  set D := d * (N + 1) with hD
  have hDd : d ≤ D := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hDN : N + 1 ≤ D := Nat.le_mul_of_pos_left _ hd
  have hDD : D ≤ D * D := Nat.le_mul_self D
  obtain ⟨k0, hk0⟩ : ∃ k0, D * D = k0 + 1 := ⟨D * D - 1, by omega⟩
  -- the walk through one block
  set v : ℕ → ℕ := fun i => alt t k0
    + ∑ j ∈ range i, (1 + (t (2 * (k0 + j + 1)) - boundedS B (2 * (k0 + j + 1)))) with hv
  have vs : ∀ i, v (i + 1) = v i
      + (1 + (t (2 * (k0 + i + 1)) - boundedS B (2 * (k0 + i + 1)))) := by
    intro i; simp only [hv, sum_range_succ, add_assoc]
  have vmod : ∀ i ≤ d, v i ≡ alt t (k0 + i) [MOD d] := by
    intro i
    induction i with
    | zero => intro _; simp [hv, Nat.ModEq]
    | succ i ih =>
      intro hi
      have hs : Nat.sqrt (k0 + i + 1) = D :=
        (Nat.eq_sqrt.2 ⟨by omega, by rw [Nat.succ_mul, Nat.mul_succ]; omega⟩).symm
      have hm := (boundedS_mod B (k0 + i + 1) D (by omega) hs).of_dvd (dvd_mul_right d _)
      have a : alt t (k0 + (i + 1)) = alt t (k0 + i) + t (2 * (k0 + i + 1)) := by
        unfold alt; rw [← add_assoc, sum_range_succ]
      have b := (ht (2 * (k0 + i + 1))).1
      rw [vs, a]
      refine (ih (by omega)).add ?_
      have := hm.add_right (t (2 * (k0 + i + 1)) - boundedS B (2 * (k0 + i + 1)))
      rw [Nat.add_sub_cancel' b] at this
      exact this.symm
  have vd : v 0 + d ≤ v d := by
    simp only [hv, range_zero, sum_empty, add_zero]
    refine Nat.add_le_add_left ?_ _
    calc d = ∑ _j ∈ range d, 1 := by simp
      _ ≤ _ := sum_le_sum fun j _ => Nat.le_add_right _ _
  obtain ⟨x, hx1, hx2, hx3⟩ : ∃ x, v 0 ≤ x ∧ x < v 0 + d ∧ x % d = r % d := by
    refine ⟨v 0 + (r % d + d - v 0 % d) % d, Nat.le_add_right _ _,
      Nat.add_lt_add_left (Nat.mod_lt _ hd) _, ?_⟩
    have a := Nat.mod_lt (v 0) hd
    have b := Nat.div_add_mod (v 0) d
    have c : v 0 + (r % d + d - v 0 % d) = r % d + d * (v 0 / d + 1) := by
      rw [mul_add, mul_one]; omega
    rw [Nat.add_mod_mod, c, Nat.add_mul_mod_self_left, Nat.mod_mod]
  have ex : ∃ i, x < v i := ⟨d, by omega⟩
  set i := Nat.find ex with hi
  have hi1 : x < v i := Nat.find_spec ex
  have hi0 : i ≠ 0 := fun h => by rw [h] at hi1; omega
  have hid : i ≤ d := Nat.find_min' ex (by omega)
  obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hjx : v j ≤ x := not_lt.1 (Nat.find_min ex (show j < i by omega))
  have vj := vs j
  have hb := key (2 * (k0 + j + 1))
  have hA : (k0 + i + 1) * (B + 4) ≤ alt t (k0 + i) := le_alt t _ tge _
  have hA2 : (k0 + i + 1) * 4 ≤ (k0 + i + 1) * (B + 4) := Nat.mul_le_mul_left _ (by omega)
  have hA3 : (k0 + i + 1) * (B + 4) = (k0 + i) * (B + 4) + (B + 4) := Nat.succ_mul _ _
  have hA4 : k0 + i ≤ (k0 + i) * (B + 4) := Nat.le_mul_of_pos_right _ (by omega)
  set δ := v i - x with hδ
  have hδ1 : 1 ≤ δ := by omega
  have hδ2 : δ ≤ B + 1 := by rw [hj] at hδ; omega
  refine ⟨alt t (k0 + i) - δ, by omega, ?_, gap (k0 + i) δ hδ1 hδ2⟩
  have m1 : (alt t (k0 + i) - δ) + δ ≡ x + δ [MOD d] := by
    rw [Nat.sub_add_cancel (by omega), show x + δ = v i by omega]
    exact (vmod i hid).symm
  have := Nat.ModEq.add_right_cancel' δ m1
  exact this.trans hx3

lemma obstruction_of_le (B : ℕ) (X : ℕ → ℕ) (h : ∀ n, X n ≤ B) :
    HasSubcompletenessObstruction X := by
  obtain ⟨h1, h2, h3⟩ := no_subcomplete_bounded B
  refine ⟨_, h1, h2, fun t ht => ?_⟩
  rintro ⟨a, d, hd, hs⟩
  obtain ⟨m, hm, hmod, hn⟩ := h3 t
    (fun n => ⟨(ht n).1, (ht n).2.trans (Nat.add_le_add_left (h n) _)⟩) d hd a a
  have : d ∣ m - a := (Nat.modEq_iff_dvd' hm).1 hmod.symm
  obtain ⟨k, hk⟩ := this
  refine hn ?_
  have : m = a + k * d := by rw [mul_comm]; omega
  exact this ▸ hs k

/-! ## Section 5: finite prefixes and their holes -/

/-- The sums of the first `n` terms. -/
def Pset (t : ℕ → ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | n + 1 => Pset t n ∪ (Pset t n).image (· + t n)

/-- The integers in `[0, tot t n]` that are not sums of the first `n` terms. -/
def holes (t : ℕ → ℕ) (n : ℕ) : Finset ℕ := range (tot t n + 1) \ Pset t n

/-- The number of holes common to `H` and its translate by `u`. -/
def overlap (H : Finset ℕ) (u : ℕ) : ℕ := (H.filter fun x => u ≤ x ∧ x - u ∈ H).card

section Prefix

variable (t : ℕ → ℕ)

lemma mem_Pset (n m : ℕ) : m ∈ Pset t n ↔ ∃ I ⊆ range n, ∑ i ∈ I, t i = m := by
  induction n generalizing m with
  | zero => simp [Pset, eq_comm]
  | succ n ih =>
    simp only [Pset, mem_union, mem_image, ih]
    constructor
    · rintro (⟨I, hI, e⟩ | ⟨a, ⟨I, hI, e⟩, rfl⟩)
      · exact ⟨I, hI.trans (range_subset_range.2 n.le_succ), e⟩
      · have hn : n ∉ I := fun h => by simpa using hI h
        refine ⟨insert n I, ?_, by rw [sum_insert hn, e, add_comm]⟩
        rw [range_add_one]; exact insert_subset_insert _ hI
    · rintro ⟨I, hI, e⟩
      have key : I.erase n ⊆ range n := fun i hi => by
        rw [mem_erase] at hi
        have := hI hi.2
        rw [mem_range] at this ⊢
        omega
      by_cases hn : n ∈ I
      · refine Or.inr ⟨_, ⟨I.erase n, key, rfl⟩, ?_⟩
        rw [sum_erase_add I t hn, e]
      · exact Or.inl ⟨I, erase_eq_of_notMem hn ▸ key, e⟩

lemma le_of_mem_Pset {n m : ℕ} (h : m ∈ Pset t n) : m ≤ tot t n := by
  obtain ⟨I, hI, rfl⟩ := (mem_Pset t n m).1 h
  exact sum_le_sum_of_subset hI

lemma zero_mem_Pset (n : ℕ) : 0 ∈ Pset t n := (mem_Pset t n 0).2 ⟨∅, by simp, by simp⟩

lemma compl_mem_Pset {n m : ℕ} (h : m ∈ Pset t n) : tot t n - m ∈ Pset t n := by
  obtain ⟨I, hI, rfl⟩ := (mem_Pset t n m).1 h
  refine (mem_Pset t n _).2 ⟨range n \ I, sdiff_subset, ?_⟩
  unfold tot
  have := sum_sdiff (f := t) hI
  omega

lemma mem_holes {n x : ℕ} : x ∈ holes t n ↔ x ≤ tot t n ∧ x ∉ Pset t n := by
  simp [holes]

lemma holes_symm {n x : ℕ} (h : x ∈ holes t n) : tot t n - x ∈ holes t n := by
  rw [mem_holes] at h ⊢
  refine ⟨Nat.sub_le _ _, fun hc => h.2 ?_⟩
  have := compl_mem_Pset t hc
  rwa [Nat.sub_sub_self h.1] at this

lemma card_reflect (n : ℕ) (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ x ∈ holes t n, (p x ↔ q (tot t n - x))) :
    ((holes t n).filter p).card = ((holes t n).filter q).card := by
  have le : ∀ x ∈ holes t n, x ≤ tot t n := fun x hx => ((mem_holes t).1 hx).1
  refine card_nbij' (fun x => tot t n - x) (fun x => tot t n - x) ?_ ?_ ?_ ?_
  · intro x hx
    rw [coe_filter, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨holes_symm t hx.1, (h x hx.1).1 hx.2⟩
  · intro x hx
    rw [coe_filter, Set.mem_ofPred_eq] at hx ⊢
    have h' := holes_symm t hx.1
    refine ⟨h', (h _ h').2 ?_⟩
    rw [Nat.sub_sub_self (le x hx.1)]; exact hx.2
  · intro x hx
    rw [coe_filter, Set.mem_ofPred_eq] at hx
    exact Nat.sub_sub_self (le x hx.1)
  · intro x hx
    rw [coe_filter, Set.mem_ofPred_eq] at hx
    exact Nat.sub_sub_self (le x hx.1)

lemma mem_holes_succ {n x : ℕ} (hov : t n ≤ tot t n) :
    x ∈ holes t (n + 1) ↔
      (x ∈ holes t n ∧ x < t n) ∨ (t n ≤ x ∧ x ∈ holes t n ∧ x - t n ∈ holes t n) ∨
        (tot t n < x ∧ x - t n ∈ holes t n) := by
  have h2 : x ∈ Pset t (n + 1) ↔ x ∈ Pset t n ∨ (t n ≤ x ∧ x - t n ∈ Pset t n) := by
    simp only [Pset, mem_union, mem_image]
    refine or_congr_right ⟨?_, fun h => ⟨x - t n, h.2, Nat.sub_add_cancel h.1⟩⟩
    rintro ⟨a, ha, rfl⟩
    exact ⟨Nat.le_add_left _ _, by rwa [Nat.add_sub_cancel]⟩
  have h3 : x ∈ Pset t n → x ≤ tot t n := le_of_mem_Pset t
  simp only [mem_holes, h2, tot_succ]
  by_cases hx : x < t n
  · have a : ¬ t n ≤ x := not_le.2 hx
    have b : x ≤ tot t n := by omega
    have c : x ≤ tot t n + t n := by omega
    have d : ¬ tot t n < x := by omega
    simp [a, b, c, d, hx]
  · have a : t n ≤ x := not_lt.1 hx
    have e : x - t n ≤ tot t n ↔ x ≤ tot t n + t n := by omega
    by_cases hb : x ≤ tot t n
    · have c : x ≤ tot t n + t n := by omega
      have d : ¬ tot t n < x := not_lt.2 hb
      have f : x - t n ≤ tot t n := by omega
      simp [a, hb, c, d, hx, f]
    · have d : tot t n < x := by omega
      have g : x ∉ Pset t n := fun h => hb (h3 h)
      simp [a, hb, d, hx, g, e]

/-- Number of holes below the next term. -/
def low (n : ℕ) : ℕ := ((holes t n).filter fun x => x < t n).card

/-- Number of holes in the region which will have two children. -/
def mid (n : ℕ) : ℕ := ((holes t n).filter fun x => tot t n - t n < x ∧ x < t n).card

lemma card_holes_succ {n : ℕ} (hov : t n ≤ tot t n) :
    (holes t (n + 1)).card = 2 * low t n + overlap (holes t n) (t n) := by
  set A := (holes t n).filter fun x => x < t n with hA
  set M := (holes t n).filter fun x => t n ≤ x ∧ x - t n ∈ holes t n with hM
  set C := ((holes t n).filter fun x => tot t n - t n < x).image (· + t n) with hC
  have e : holes t (n + 1) = A ∪ M ∪ C := by
    ext x
    rw [mem_holes_succ t hov]
    simp only [mem_union, hA, hM, hC, mem_filter, mem_image]
    constructor
    · rintro (h | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨h2, h1, h3⟩)
      · exact Or.inr ⟨x - t n, ⟨h2, by omega⟩, by omega⟩
    · rintro ((h | ⟨h2, h1, h3⟩) | ⟨y, ⟨hy, h⟩, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inr ⟨by omega, by rwa [Nat.add_sub_cancel]⟩)
  have d1 : Disjoint A M := by
    rw [hA, hM, disjoint_filter]; omega
  have d2 : Disjoint (A ∪ M) C := by
    rw [disjoint_left]
    intro x hx hc
    rw [hC, mem_image] at hc
    obtain ⟨y, hy, rfl⟩ := hc
    rw [mem_filter] at hy
    have : y + t n ≤ tot t n := by
      rcases mem_union.1 hx with h | h
      · exact ((mem_holes t).1 (mem_filter.1 h).1).1
      · exact ((mem_holes t).1 (mem_filter.1 h).1).1
    omega
  have c : C.card = A.card := by
    rw [hC, card_image_of_injective _ (add_left_injective _)]
    refine card_reflect t n _ _ fun x hx => ?_
    have := ((mem_holes t).1 hx).1
    omega
  rw [e, card_union_of_disjoint d2, card_union_of_disjoint d1, c]
  change A.card + M.card + A.card = 2 * A.card + M.card
  ring

lemma two_low {n : ℕ} (hov : t n ≤ tot t n) (h2 : tot t n < 2 * t n) :
    2 * low t n = (holes t n).card + mid t n := by
  have r : low t n = ((holes t n).filter fun x => tot t n - t n < x).card := by
    refine card_reflect t n _ _ fun x hx => ?_
    have := ((mem_holes t).1 hx).1
    omega
  have a := card_filter_add_card_filter_not (s := holes t n) (fun x => x < t n)
  have b := card_filter_add_card_filter_not
    (s := (holes t n).filter fun x => tot t n - t n < x) (fun x => x < t n)
  rw [filter_filter, filter_filter] at b
  have c : ((holes t n).filter fun x => tot t n - t n < x ∧ ¬ x < t n)
      = (holes t n).filter fun x => ¬ x < t n := by
    refine filter_congr fun x _ => ?_
    omega
  rw [c, ← r] at b
  change low t n + _ = _ at a
  change mid t n + _ = _ at b
  omega

lemma mid_add_overlap_le (n : ℕ) :
    mid t n + overlap (holes t n) (t n) ≤ (holes t n).card := by
  unfold mid overlap
  rw [← card_union_of_disjoint]
  · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  · rw [disjoint_filter]; omega

lemma card_holes_succ_eq {n : ℕ} (hov : t n ≤ tot t n) (h2 : tot t n < 2 * t n) :
    (holes t (n + 1)).card = (holes t n).card + mid t n + overlap (holes t n) (t n) := by
  rw [card_holes_succ t hov, two_low t hov h2]

lemma mid_succ {n : ℕ} (hov : t n ≤ tot t n) (h3 : t (n + 1) ≤ 2 * t n)
    (h4 : 2 * t (n + 1) < tot t n + 2 * t n) :
    mid t (n + 1) ≤ mid t n + overlap (holes t n) (t n) := by
  have := h3
  set W := (holes t n).filter fun x => tot t n - t n < x ∧ x < t n with hW
  set M := (holes t n).filter fun x => t n ≤ x ∧ x - t n ∈ holes t n with hM
  set L := W.filter fun x => tot t n + t n - t (n + 1) < x with hL
  set U := W.filter fun x => x + t n < t (n + 1) with hU
  have d : Disjoint L U := by
    rw [hL, hU, disjoint_filter]; omega
  have sub : ((holes t (n + 1)).filter fun x => tot t (n + 1) - t (n + 1) < x ∧ x < t (n + 1))
      ⊆ L ∪ M ∪ U.image (· + t n) := by
    intro z hz
    rw [mem_filter, mem_holes_succ t hov, tot_succ] at hz
    obtain ⟨h | ⟨h1, h5, h6⟩ | ⟨h1, h5⟩, h7, h8⟩ := hz
    · refine mem_union_left _ (mem_union_left _ ?_)
      rw [hL, mem_filter, hW, mem_filter]
      exact ⟨⟨h.1, by omega, h.2⟩, by omega⟩
    · refine mem_union_left _ (mem_union_right _ ?_)
      rw [hM, mem_filter]; exact ⟨h5, h1, h6⟩
    · refine mem_union_right _ (mem_image.2 ⟨z - t n, ?_, by omega⟩)
      rw [hU, mem_filter, hW, mem_filter]
      exact ⟨⟨h5, by omega, by omega⟩, by omega⟩
  have c : L.card + U.card ≤ W.card := by
    rw [← card_union_of_disjoint d]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) card_image_le))
  change mid t (n + 1) ≤ W.card + M.card
  change mid t (n + 1) ≤ L.card + M.card + U.card at this
  omega

/-- Holes on a permanent side, further than `e` from their endpoint. -/
def far (e n : ℕ) : ℕ :=
  ((holes t n).filter fun x => (x ≤ tot t n - t n ∨ t n ≤ x) ∧ e < x ∧ x < tot t n - e).card

lemma far_succ (e : ℕ) {n : ℕ} (hov : t n ≤ tot t n) (h2 : tot t n < 2 * t n) :
    far t e (n + 1) ≤ far t e n + 2 * mid t n + overlap (holes t n) (t n) := by
  set F := (holes t n).filter fun x => (x ≤ tot t n - t n ∨ t n ≤ x) ∧ e < x ∧ x < tot t n - e
    with hF
  set W := (holes t n).filter fun x => tot t n - t n < x ∧ x < t n with hW
  set M := (holes t n).filter fun x => t n ≤ x ∧ x - t n ∈ holes t n with hM
  set L := F.filter fun x => x < t n with hL
  set U := F.filter fun x => ¬ x < t n with hU
  have sub : ((holes t (n + 1)).filter fun x => (x ≤ tot t (n + 1) - t (n + 1) ∨ t (n + 1) ≤ x)
      ∧ e < x ∧ x < tot t (n + 1) - e) ⊆ L ∪ W ∪ M ∪ (U.image (· + t n) ∪ W.image (· + t n)) := by
    intro z hz
    rw [mem_filter, mem_holes_succ t hov, tot_succ] at hz
    obtain ⟨h | ⟨h1, h5, h6⟩ | ⟨h1, h5⟩, -, h7, h8⟩ := hz
    · refine mem_union_left _ (mem_union_left _ ?_)
      by_cases hz : z ≤ tot t n - t n
      · refine mem_union_left _ ?_
        rw [hL, mem_filter, hF, mem_filter]
        exact ⟨⟨h.1, Or.inl hz, h7, by omega⟩, h.2⟩
      · refine mem_union_right _ ?_
        rw [hW, mem_filter]; exact ⟨h.1, by omega, h.2⟩
    · refine mem_union_left _ (mem_union_right _ ?_)
      rw [hM, mem_filter]; exact ⟨h5, h1, h6⟩
    · refine mem_union_right _ ?_
      by_cases hy : t n ≤ z - t n
      · refine mem_union_left _ (mem_image.2 ⟨z - t n, ?_, by omega⟩)
        rw [hU, mem_filter, hF, mem_filter]
        exact ⟨⟨h5, Or.inr hy, by omega, by omega⟩, by omega⟩
      · refine mem_union_right _ (mem_image.2 ⟨z - t n, ?_, by omega⟩)
        rw [hW, mem_filter]; exact ⟨h5, by omega, by omega⟩
  have c : L.card + U.card = F.card := card_filter_add_card_filter_not _
  have := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))))
  change far t e (n + 1) ≤ F.card + 2 * W.card + M.card
  change far t e (n + 1) ≤ L.card + W.card + M.card + (U.card + W.card) at this
  omega

end Prefix

/-! ### Counting along intervals of candidates -/

lemma card_filter_Ico_add (p : ℕ → Prop) [DecidablePred p] (a l m : ℕ) :
    ((Ico a (a + (l + m))).filter p).card
      = ((Ico a (a + l)).filter p).card + ((Ico (a + l) (a + l + m)).filter p).card := by
  rw [← add_assoc, ← card_union_of_disjoint, ← filter_union,
    Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
  exact disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)

lemma card_filter_le_of_free (p : ℕ → Prop) [DecidablePred p] (C : ℕ)
    (h : ∀ a, ∃ u, a ≤ u ∧ u < a + C ∧ ¬ p u) (a B : ℕ) :
    ((Ico a (a + B)).filter p).card + B / C ≤ B := by
  have hC : 0 < C := by
    obtain ⟨u, h1, h2, -⟩ := h 0
    omega
  have blocks : ∀ k a, ((Ico a (a + k * C)).filter p).card + k ≤ k * C := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro a
      have one : ((Ico a (a + C)).filter p).card < C := by
        obtain ⟨u, h1, h2, h3⟩ := h a
        refine lt_of_lt_of_le (card_lt_card (filter_ssubset.2 ⟨u, mem_Ico.2 ⟨h1, h2⟩, h3⟩))
          (by simp)
      have := ih (a + C)
      rw [show (k + 1) * C = C + k * C by ring, card_filter_Ico_add]
      omega
  have e : B = B / C * C + B % C := (Nat.div_add_mod' B C).symm
  have h1 := blocks (B / C) a
  have h2 : ((Ico (a + B / C * C) (a + B / C * C + B % C)).filter p).card ≤ B % C :=
    (card_filter_le _ _).trans (by simp)
  have h3 := card_filter_Ico_add p a (B / C * C) (B % C)
  rw [← e] at h3
  omega

lemma card_filter_le_of_sparse (p : ℕ → Prop) [DecidablePred p] (D h : ℕ) (hD : 0 < D)
    (hp : ∀ a, ((Ico a (a + D)).filter p).card ≤ h) (a B : ℕ) :
    ((Ico a (a + B)).filter p).card ≤ (B / D + 1) * h := by
  have blocks : ∀ k a, ((Ico a (a + k * D)).filter p).card ≤ k * h := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro a
      have h1 := hp a
      have h2 := ih (a + D)
      rw [show (k + 1) * D = D + k * D by ring, card_filter_Ico_add,
        show (k + 1) * h = h + k * h by ring]
      omega
  refine le_trans (card_le_card (filter_subset_filter _ (Ico_subset_Ico_right ?_)))
    (blocks (B / D + 1) a)
  have := Nat.div_add_mod B D
  have := Nat.mod_lt B hD
  rw [add_mul, one_mul, mul_comm (B / D)]
  omega

lemma sum_overlap (H U : Finset ℕ) :
    ∑ u ∈ U, overlap H u = ∑ x ∈ H, (U.filter fun u => u ≤ x ∧ x - u ∈ H).card := by
  unfold overlap
  simp only [card_filter]
  exact sum_comm

/-- The number of candidates shifting `x` into a set which is sparse on short intervals. -/
lemma card_candidates_le (H : Finset ℕ) (D h : ℕ) (hD : 0 < D)
    (hp : ∀ z, (H.filter fun x => z ≤ x ∧ x < z + D).card ≤ h) (x a B : ℕ) :
    ((Ico a (a + B)).filter fun u => u ≤ x ∧ x - u ∈ H).card ≤ (B / D + 1) * h := by
  refine card_filter_le_of_sparse _ D h hD (fun a => ?_) a B
  refine le_trans (card_le_card_of_injOn (fun u => x - u) ?_ ?_) (hp (x + 1 - a - D))
  · intro u hu
    rw [coe_filter, Set.mem_ofPred_eq, mem_Ico] at hu
    rw [coe_filter, Set.mem_ofPred_eq]
    dsimp only
    refine ⟨hu.2.2, ?_, ?_⟩ <;> omega
  · intro u hu v hv e
    rw [coe_filter, Set.mem_ofPred_eq] at hu hv
    dsimp only at e
    omega

/-- Gaps between sums of a prefix are uniformly bounded. -/
lemma exists_gap_bound (t : ℕ → ℕ) (n0 : ℕ) (hov : ∀ n ≥ n0, t n ≤ tot t n) :
    ∃ C, 0 < C ∧ ∀ n z, ∃ w, z ≤ w ∧ w < z + C ∧ w ∉ holes t n := by
  have mono : Monotone (tot t) := monotone_nat_of_le_succ fun n => by rw [tot_succ]; omega
  refine ⟨tot t n0 + 2, by omega, ?_⟩
  set C := tot t n0 + 2 with hC
  have base : ∀ n ≤ n0, ∀ z, ∃ w, z ≤ w ∧ w < z + C ∧ w ∉ holes t n := by
    intro n hn z
    by_cases hz : z ∈ holes t n
    · have := ((mem_holes t).1 hz).1
      have := mono hn
      refine ⟨tot t n0 + 1, by omega, by omega, fun h => ?_⟩
      have := ((mem_holes t).1 h).1
      omega
    · exact ⟨z, le_rfl, by omega, hz⟩
  have step : ∀ n ≥ n0, ∀ z, ∃ w, z ≤ w ∧ w < z + C ∧ w ∉ holes t n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact base n0 le_rfl
    | succ n hn ih =>
      intro z
      have ho := hov n hn
      have key : ∀ w, w ∈ Pset t n ∨ (∃ v ∈ Pset t n, w = v + t n) → w ∉ holes t (n + 1) := by
        intro w hw h
        refine ((mem_holes t).1 h).2 ?_
        simp only [Pset, mem_union, mem_image]
        rcases hw with hw | ⟨v, hv, rfl⟩
        · exact Or.inl hw
        · exact Or.inr ⟨v, hv, rfl⟩
      have inP : ∀ w, w ≤ tot t n → w ∉ holes t n → w ∈ Pset t n := by
        intro w h1 h2
        by_contra h3
        exact h2 ((mem_holes t).2 ⟨h1, h3⟩)
      by_cases h1 : z + C ≤ tot t n + 1
      · obtain ⟨w, a, b, c⟩ := ih z
        exact ⟨w, a, b, key w (Or.inl (inP w (by omega) c))⟩
      by_cases h2 : t n ≤ z
      · obtain ⟨w, a, b, c⟩ := ih (z - t n)
        refine ⟨w + t n, by omega, by omega, ?_⟩
        by_cases h3 : w ≤ tot t n
        · exact key _ (Or.inr ⟨w, inP w h3 c, rfl⟩)
        · intro h
          have := ((mem_holes t).1 h).1
          rw [tot_succ] at this
          omega
      · exact ⟨t n, by omega, by omega,
          key _ (Or.inr ⟨0, zero_mem_Pset t n, (zero_add _).symm⟩)⟩
  intro n
  rcases le_total n n0 with h | h
  · exact base n h
  · exact step n h

/-- Sums of a tail have gaps at most the first term of the tail. -/
lemma tail_gaps (t : ℕ → ℕ) (m : ℕ) (hpos : ∀ n, 0 < t n)
    (h2 : ∀ j ≥ m, t (j + 1) ≤ 2 * t j) (j : ℕ) :
    ∀ z < tot (fun i => t (m + i)) j,
      ∃ y ∈ Pset (fun i => t (m + i)) j, z < y ∧ y ≤ z + t m := by
  set s := fun i => t (m + i) with hs
  have inv : ∀ j, t (m + j) ≤ tot s j + t m := by
    intro j
    induction j with
    | zero => simp [tot]
    | succ j ih =>
      have := h2 (m + j) (Nat.le_add_right _ _)
      rw [tot_succ, show m + (j + 1) = m + j + 1 by ring]
      simp only [hs] at ih ⊢
      omega
  induction j with
  | zero => simp [tot]
  | succ j ih =>
    intro z hz
    rw [tot_succ] at hz
    have c := inv j
    have cpos := hpos (m + j)
    have hsj : s j = t (m + j) := rfl
    have mem : ∀ y, y ∈ Pset s j ∨ (∃ v ∈ Pset s j, y = v + s j) → y ∈ Pset s (j + 1) := by
      intro y hy
      simp only [Pset, mem_union, mem_image]
      rcases hy with hy | ⟨v, hv, rfl⟩
      · exact Or.inl hy
      · exact Or.inr ⟨v, hv, rfl⟩
    by_cases h1 : z < tot s j
    · obtain ⟨y, hy, h⟩ := ih z h1
      exact ⟨y, mem y (Or.inl hy), h⟩
    by_cases h3 : s j ≤ z
    · obtain ⟨y, hy, h⟩ := ih (z - s j) (by omega)
      exact ⟨y + s j, mem _ (Or.inr ⟨y, hy, rfl⟩), by omega, by omega⟩
    · exact ⟨s j, mem _ (Or.inr ⟨0, zero_mem_Pset s j, (zero_add _).symm⟩), by omega, by omega⟩

/-- **Section 5.2.** Short intervals contain at most `h_m` holes of any later prefix. -/
lemma short_interval (t : ℕ → ℕ) (m k : ℕ) (hmk : m ≤ k) (hpos : ∀ n, 0 < t n)
    (h2 : ∀ j ≥ m, t (j + 1) ≤ 2 * t j) (h34 : 4 * t m ≤ 3 * tot t m) (z : ℕ) :
    ((holes t k).filter fun x => z ≤ x ∧ x < z + tot t m / 4).card ≤ (holes t m).card := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmk
  set s := fun i => t (m + i) with hs
  have htot : tot t (m + j) = tot t m + tot s j := sum_range_add _ _ _
  set Y := (Pset s j).filter fun y => y ≤ z with hY
  have Yne : Y.Nonempty := ⟨0, mem_filter.2 ⟨zero_mem_Pset s j, Nat.zero_le _⟩⟩
  obtain ⟨y, hy, hmax⟩ : ∃ y ∈ Y, ∀ y' ∈ Y, y' ≤ y :=
    ⟨Y.max' Yne, Y.max'_mem _, fun y' h => Y.le_max' _ h⟩
  rw [hY, mem_filter] at hy
  have bound : ∀ x ∈ holes t (m + j), z ≤ x → x < z + tot t m / 4 → x ≤ y + tot t m := by
    intro x hx _ h3
    have h4 := ((mem_holes t).1 hx).1
    have h5 := le_of_mem_Pset s hy.1
    rcases h5.lt_or_eq with h6 | h6
    · obtain ⟨y', hy', a, b⟩ := tail_gaps t m hpos h2 j y h6
      have : ¬ y' ≤ z := fun h => by
        have := hmax y' (mem_filter.2 ⟨hy', h⟩)
        omega
      omega
    · omega
  refine card_le_card_of_injOn (fun x => x - y) ?_ ?_
  · intro x hx
    rw [coe_filter, Set.mem_ofPred_eq] at hx
    obtain ⟨hx, h1, h3⟩ := hx
    have h4 := bound x hx h1 h3
    have h5 := hy.2
    rw [mem_coe, mem_holes]
    dsimp only
    refine ⟨by omega, fun hc => ((mem_holes t).1 hx).2 ?_⟩
    obtain ⟨I, hI, e⟩ := (mem_Pset t m _).1 hc
    obtain ⟨J, hJ, e'⟩ := (mem_Pset s j _).1 hy.1
    refine (mem_Pset t _ _).2 ⟨I ∪ J.map (addLeftEmbedding m), ?_, ?_⟩
    · refine union_subset (hI.trans (range_subset_range.2 (Nat.le_add_right _ _))) ?_
      intro i hi
      obtain ⟨a, ha, rfl⟩ := mem_map.1 hi
      have := mem_range.1 (hJ ha)
      simp only [addLeftEmbedding_apply, mem_range]
      omega
    · rw [sum_union, sum_map, e]
      · simp only [addLeftEmbedding_apply]
        change _ + ∑ i ∈ J, s i = _
        omega
      · rw [disjoint_left]
        intro i hi hc'
        obtain ⟨a, -, rfl⟩ := mem_map.1 hc'
        have := mem_range.1 (hI hi)
        simp only [addLeftEmbedding_apply] at this
        omega
  · intro a ha b hb e
    rw [coe_filter, Set.mem_ofPred_eq] at ha hb
    have := hy.2
    dsimp only at e
    omega

/-! ### The greedy perturbation -/

lemma exists_greedy (s b : ℕ → ℕ) : ∃ t : ℕ → ℕ, ∀ n, s n ≤ t n ∧ t n ≤ s n + b n ∧
    ∀ u ∈ Ico (s n) (s n + (b n + 1)),
      overlap (holes t n) (t n) ≤ overlap (holes t n) u := by
  have ex : ∀ (H : Finset ℕ) (n : ℕ), ∃ u ∈ Ico (s n) (s n + (b n + 1)),
      ∀ v ∈ Ico (s n) (s n + (b n + 1)), overlap H u ≤ overlap H v := fun H n =>
    exists_min_image _ (overlap H) (nonempty_Ico.2 (by omega))
  choose f hf hmin using ex
  let state : ℕ → Finset ℕ × ℕ := fun n => Nat.rec ({0}, 0)
    (fun n S => (S.1 ∪ S.1.image (· + f (range (S.2 + 1) \ S.1) n),
      S.2 + f (range (S.2 + 1) \ S.1) n)) n
  set t : ℕ → ℕ := fun n => f (range ((state n).2 + 1) \ (state n).1) n with ht
  have key : ∀ n, (state n).1 = Pset t n ∧ (state n).2 = tot t n := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      have a : (state (n + 1)).1 = (state n).1 ∪ (state n).1.image (· + t n) := rfl
      have b' : (state (n + 1)).2 = (state n).2 + t n := rfl
      rw [a, b', ih.1, ih.2, tot_succ]
      exact ⟨rfl, rfl⟩
  have e : ∀ n, t n = f (holes t n) n := fun n => by
    simp only [ht]
    rw [(key n).1, (key n).2]
    rfl
  refine ⟨t, fun n => ?_⟩
  have h1 := mem_Ico.1 (hf (holes t n) n)
  rw [e n]
  exact ⟨h1.1, by omega, hmin (holes t n) n⟩

/-! ### Analysis of the greedy perturbation -/

section Greedy

variable {s t b : ℕ → ℕ} {p : ℝ} (hp : 1 < p) (hs : ∀ n, 0 < s n) (hr : GoldenRatioGrowth s)
  (hb : ∀ n, (b n : ℝ) ≤ ((n : ℝ) + 1) ^ p)
  (hbig : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) ^ p ≤ (b n : ℝ) + 1)
  (ht : ∀ n, s n ≤ t n ∧ t n ≤ s n + b n ∧
    ∀ u ∈ Ico (s n) (s n + (b n + 1)), overlap (holes t n) (t n) ≤ overlap (holes t n) u)

include hs hr in
lemma power_div : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ p / s n) atTop (𝓝 0) := by
  have hc : ∀ n, (0 : ℝ) < s n := fun n => by exact_mod_cast hs n
  have hn : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  refine tendsto_zero_of_ratio (l := φ⁻¹) (by rw [phi_inv]; linarith [phi_lt])
    (fun n => div_pos (Real.rpow_pos_of_pos (hn n) p) (hc n)) ?_
  have h1 : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) ^ p) atTop (𝓝 1) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    rw [add_zero] at this
    simpa using this.rpow_const (p := p) (Or.inl one_ne_zero)
  have h2 := h1.mul (inv_ratio hr)
  rw [one_mul] at h2
  refine h2.congr fun n => ?_
  have e : 1 + 1 / ((n : ℝ) + 1) = (((n + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) := by
    push_cast; field_simp
  rw [e, Real.div_rpow (by positivity) (by positivity)]
  have := (hc n).ne'
  have := (hc (n + 1)).ne'
  have := (Real.rpow_pos_of_pos (hn n) p).ne'
  field_simp

include hs hr hb ht

omit hr hb in
lemma t_pos (n : ℕ) : 0 < t n := (hs n).trans_le (ht n).1

lemma t_div_s : Tendsto (fun n => (t n : ℝ) / s n) atTop (𝓝 1) := by
  have hc : ∀ n, (0 : ℝ) < s n := fun n => by exact_mod_cast hs n
  have h1 := (power_div (p := p) hs hr).const_add 1
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => ?_) fun n => ?_
  · dsimp only
    rw [one_le_div (hc n)]; exact_mod_cast (ht n).1
  · have h2 : (t n : ℝ) ≤ s n + b n := by exact_mod_cast (ht n).2.1
    have h3 := hb n
    dsimp only
    rw [div_le_iff₀ (hc n), add_mul, one_mul, div_mul_cancel₀ _ (hc n).ne']
    linarith

lemma t_growth : GoldenRatioGrowth t := by
  have h := t_div_s hs hr hb ht
  have h1 := ((h.comp (tendsto_add_atTop_nat 1)).div h one_ne_zero).mul hr
  rw [div_one, one_mul] at h1
  refine h1.congr fun n => ?_
  have h2 : (s n : ℝ) ≠ 0 := by exact_mod_cast (hs n).ne'
  have h3 : (s (n + 1) : ℝ) ≠ 0 := by exact_mod_cast (hs (n + 1)).ne'
  have h4 : (t n : ℝ) ≠ 0 := by exact_mod_cast (t_pos hs ht n).ne'
  simp only [Function.comp_apply, Pi.div_apply]
  field_simp

lemma ratio_tot : Tendsto (fun n => (tot t n : ℝ) / t n) atTop (𝓝 φ) :=
  tot_div (t_pos hs ht) (t_growth hs hr hb ht)

lemma eventually_shape : ∀ᶠ n in atTop, t n ≤ tot t n ∧ tot t n < 2 * t n ∧
    t (n + 1) ≤ 2 * t n ∧ 2 * t (n + 1) < tot t n + 2 * t n ∧ 4 * t n ≤ 3 * tot t n := by
  have h1 := ratio_tot hs hr hb ht
  have h2 := t_growth hs hr hb ht
  filter_upwards [h1.eventually (Ioo_mem_nhds phi_gt phi_lt),
    h2.eventually (Ioo_mem_nhds phi_gt phi_lt)] with n a c
  have hc : (0 : ℝ) < t n := by exact_mod_cast t_pos hs ht n
  rw [lt_div_iff₀ hc, div_lt_iff₀ hc] at a c
  have d1 : (t n : ℝ) ≤ tot t n := by linarith [a.1]
  have d2 : (tot t n : ℝ) < 2 * t n := by linarith [a.2]
  have d3 : (t (n + 1) : ℝ) ≤ 2 * t n := by linarith [c.2]
  have d4 : 2 * (t (n + 1) : ℝ) < tot t n + 2 * t n := by linarith [a.1, c.2]
  have d5 : 4 * (t n : ℝ) ≤ 3 * tot t n := by linarith [a.1]
  exact ⟨by exact_mod_cast d1, by exact_mod_cast d2, by exact_mod_cast d3,
    by exact_mod_cast d4, by exact_mod_cast d5⟩

omit hs hr hb in
/-- The averaging bound of Section 5.1. -/
lemma overlap_le_average (n M : ℕ)
    (h : ∀ x ∈ holes t n, ((Ico (s n) (s n + (b n + 1))).filter
      fun u => u ≤ x ∧ x - u ∈ holes t n).card ≤ if s n ≤ x then M else 0) :
    (b n + 1) * overlap (holes t n) (t n)
      ≤ ((holes t n).filter fun x => s n ≤ x).card * M := by
  have h1 := card_nsmul_le_sum (Ico (s n) (s n + (b n + 1)))
    (fun u => overlap (holes t n) u) _ (ht n).2.2
  rw [Nat.card_Ico, Nat.add_sub_cancel_left, smul_eq_mul, sum_overlap] at h1
  refine h1.trans ((sum_le_sum h).trans ?_)
  rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]

include hp hbig in
/-- **Section 5.1.** The holes have density zero. -/
lemma holes_density : Tendsto (fun n => ((holes t n).card : ℝ) / t n) atTop (𝓝 0) := by
  have hpos := t_pos hs ht
  have hg := t_growth hs hr hb ht
  have hc : ∀ n, (0 : ℝ) < t n := fun n => by exact_mod_cast hpos n
  have shape := eventually_shape hs hr hb ht
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 shape
  obtain ⟨C, hC, hgap⟩ := exists_gap_bound t n0 fun n hn => (hn0 n hn).1
  set q : ℝ := 1 - 1 / (2 * C) with hq
  have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hq1 : q < 1 := by
    have : (0 : ℝ) < 1 / (2 * C) := by positivity
    rw [hq]; linarith
  have hq0 : 0 ≤ q := by
    have : 1 / (2 * (C : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    rw [hq]; linarith
  have bC : ∀ᶠ n : ℕ in atTop, C ≤ b n + 1 := by
    have h1 : ∀ᶠ n : ℕ in atTop, C ≤ n := eventually_ge_atTop C
    have h2 : ∀ᶠ n : ℕ in atTop, (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ p :=
      Eventually.of_forall fun n =>
        Real.self_le_rpow_of_one_le (by simp) hp.le
    filter_upwards [h1, h2, hbig] with n a c d
    have : (C : ℝ) ≤ (b n : ℝ) + 1 := by
      have : (C : ℝ) ≤ n := by exact_mod_cast a
      linarith
    exact_mod_cast this
  -- the contraction for the overlap
  have Rbound : ∀ᶠ n in atTop, (overlap (holes t n) (t n) : ℝ)
      ≤ q * ((holes t n).filter fun x => x ≤ tot t n - s n).card := by
    filter_upwards [shape, bC] with n hn hB
    set B := b n + 1 with hBdef
    have h1 : B * overlap (holes t n) (t n)
        ≤ ((holes t n).filter fun x => s n ≤ x).card * (B - B / C) := by
      refine overlap_le_average ht n _ fun x _ => ?_
      split_ifs with hx
      · have := card_filter_le_of_free (fun u => u ≤ x ∧ x - u ∈ holes t n) C (fun a => by
          by_cases h : a + C - 1 ≤ x
          · obtain ⟨w, h1, h2, h3⟩ := hgap n (x - (a + C - 1))
            refine ⟨x - w, by omega, by omega, fun hu => h3 ?_⟩
            have : x - (x - w) = w := by omega
            exact this ▸ hu.2
          · exact ⟨a + C - 1, by omega, by omega, fun hu => h hu.1⟩) (s n) B
        rw [← hBdef]
        omega
      · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
        intro u hu hc'
        have := (mem_Ico.1 hu).1
        omega
    have h2 : ((holes t n).filter fun x => s n ≤ x).card
        = ((holes t n).filter fun x => x ≤ tot t n - s n).card := by
      refine card_reflect t n _ _ fun x hx => ?_
      have := ((mem_holes t).1 hx).1
      have := (ht n).1
      have := hn.1
      omega
    rw [h2] at h1
    have hBr : (0 : ℝ) < B := by
      rw [hBdef]; push_cast; positivity
    have h3 : ((B - B / C : ℕ) : ℝ) ≤ q * B := by
      have h4 : B ≤ 2 * C * (B / C) := by
        have := Nat.div_add_mod B C
        have := Nat.mod_lt B hC
        have h5 : 1 ≤ B / C := (Nat.one_le_div_iff hC).2 hB
        have := Nat.mul_le_mul_left C h5
        rw [mul_assoc, two_mul]
        omega
      have h6 : (B : ℝ) ≤ 2 * C * ((B / C : ℕ) : ℝ) := by exact_mod_cast h4
      rw [Nat.cast_sub (Nat.div_le_self _ _), hq]
      have h7 : (B : ℝ) / (2 * C) ≤ ((B / C : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have e : (1 - 1 / (2 * (C : ℝ))) * B = B - B / (2 * C) := by ring
      linarith
    have h8 : (B : ℝ) * overlap (holes t n) (t n)
        ≤ ((holes t n).filter fun x => x ≤ tot t n - s n).card * ((B - B / C : ℕ) : ℝ) := by
      exact_mod_cast h1
    refine le_of_mul_le_mul_left (h8.trans ?_) hBr
    refine (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    ring
  set δ : ℕ → ℝ := fun m => |(tot t (m + 1) : ℝ) - s (m + 1) + 1 - t m| with hδ
  set δ' : ℕ → ℝ := fun m => |(t (m + 1) : ℝ) + t (m + 2) - tot t (m + 2)| with hδ'
  -- holes below `t m` are the same at the next stage
  have below : ∀ m, t m ≤ tot t m →
      ((holes t (m + 1)).filter fun x => x < t m).card = low t m := by
    intro m hm
    unfold low
    congr 1
    ext z
    rw [mem_filter, mem_filter, mem_holes_succ t hm]
    constructor
    · rintro ⟨h | h | h, hz⟩
      · exact h
      · omega
      · omega
    · exact fun h => ⟨Or.inl h, h.2⟩
  have main : ∀ᶠ m in atTop,
      (low t (m + 2) : ℝ) ≤ low t (m + 1) + q * (low t m + δ m) + δ' m ∧
      ((holes t (m + 2)).card : ℝ) ≤ 2 * low t (m + 1) + (low t m + δ m) := by
    filter_upwards [shape, (tendsto_add_atTop_nat 1).eventually shape,
      (tendsto_add_atTop_nat 2).eventually shape,
      (tendsto_add_atTop_nat 1).eventually Rbound] with m h0 h1 h2 hR
    have hcard := card_holes_succ t h1.1
    change (holes t (m + 2)).card = 2 * low t (m + 1) + _ at hcard
    set R := overlap (holes t (m + 1)) (t (m + 1)) with hRdef
    have h3 : (((holes t (m + 1)).filter fun x => x ≤ tot t (m + 1) - s (m + 1)).card : ℝ)
        ≤ low t m + δ m := by
      set k := tot t (m + 1) - s (m + 1) with hk
      have sub : ((holes t (m + 1)).filter fun x => x ≤ k)
          ⊆ ((holes t (m + 1)).filter fun x => x < t m) ∪ Ico (t m) (k + 1) := by
        intro z hz
        rw [mem_filter] at hz
        rw [mem_union, mem_filter, mem_Ico]
        rcases lt_or_ge z (t m) with h | h
        · exact Or.inl ⟨hz.1, h⟩
        · exact Or.inr ⟨h, by omega⟩
      have c := (card_le_card sub).trans (card_union_le _ _)
      rw [below m h0.1, Nat.card_Ico] at c
      have hsk : s (m + 1) ≤ tot t (m + 1) := by
        have := (ht (m + 1)).1
        have := h1.1
        omega
      have c2 : ((k + 1 - t m : ℕ) : ℝ) ≤ δ m := by
        rcases le_total (t m) (k + 1) with h | h
        · rw [Nat.cast_sub h, hk, Nat.cast_add, Nat.cast_sub hsk, Nat.cast_one]
          exact le_abs_self _
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
          exact abs_nonneg _
      have := (Nat.cast_le (α := ℝ)).2 c
      rw [Nat.cast_add] at this
      linarith
    have h4 : (R : ℝ) ≤ q * (low t m + δ m) :=
      hR.trans (mul_le_mul_of_nonneg_left h3 hq0)
    have h4' : (R : ℝ) ≤ low t m + δ m :=
      h4.trans (mul_le_of_le_one_left (add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) hq1.le)
    have h5 : (low t (m + 1) : ℝ) ≤ ((holes t (m + 2)).filter
        fun x => t (m + 2) ≤ x).card + δ' m := by
      have r : ((holes t (m + 2)).filter fun x => t (m + 2) ≤ x).card
          = ((holes t (m + 2)).filter fun x => x ≤ tot t (m + 2) - t (m + 2)).card := by
        refine card_reflect t (m + 2) _ _ fun z hz => ?_
        have := ((mem_holes t).1 hz).1
        have := h2.1
        omega
      have sub : ((holes t (m + 2)).filter fun x => x < t (m + 1))
          ⊆ ((holes t (m + 2)).filter fun x => x ≤ tot t (m + 2) - t (m + 2))
            ∪ Ico (tot t (m + 2) - t (m + 2) + 1) (t (m + 1)) := by
        intro z hz
        rw [mem_filter] at hz
        rw [mem_union, mem_filter, mem_Ico]
        rcases le_or_gt z (tot t (m + 2) - t (m + 2)) with h | h
        · exact Or.inl ⟨hz.1, h⟩
        · exact Or.inr ⟨h, hz.2⟩
      have c := (card_le_card sub).trans (card_union_le _ _)
      rw [below (m + 1) h1.1, ← r, Nat.card_Ico] at c
      have c2 : ((t (m + 1) - (tot t (m + 2) - t (m + 2) + 1) : ℕ) : ℝ) ≤ δ' m := by
        rcases le_total (tot t (m + 2) - t (m + 2) + 1) (t (m + 1)) with h | h
        · rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_sub h2.1, Nat.cast_one]
          refine le_trans ?_ (le_abs_self _)
          linarith
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
          exact abs_nonneg _
      have := (Nat.cast_le (α := ℝ)).2 c
      rw [Nat.cast_add] at this
      linarith
    have h6 := card_filter_add_card_filter_not (s := holes t (m + 2)) (fun x => x < t (m + 2))
    have h7 : ((holes t (m + 2)).filter fun x => ¬ x < t (m + 2))
        = (holes t (m + 2)).filter fun x => t (m + 2) ≤ x :=
      filter_congr fun _ _ => not_lt
    rw [h7] at h6
    change low t (m + 2) + _ = _ at h6
    have h6' : (low t (m + 2) : ℝ) + ((holes t (m + 2)).filter fun x => t (m + 2) ≤ x).card
        = (holes t (m + 2)).card := by exact_mod_cast h6
    have hcard' : ((holes t (m + 2)).card : ℝ) = 2 * low t (m + 1) + R := by exact_mod_cast hcard
    constructor <;> linarith
  -- limits of the coefficients and errors
  have ir := inv_ratio hg
  have c1 : Tendsto (fun m => (t (m + 1) : ℝ) / t (m + 2)) atTop (𝓝 φ⁻¹) :=
    ir.comp (tendsto_add_atTop_nat 1)
  have c2 : Tendsto (fun m => (t m : ℝ) / t (m + 2)) atTop (𝓝 (φ⁻¹ * φ⁻¹)) := by
    refine (ir.mul c1).congr fun m => ?_
    have := (hc (m + 1)).ne'
    field_simp
  have a := tot_succ_div hpos hg
  have inv0 : Tendsto (fun m => 1 / (t m : ℝ)) atTop (𝓝 0) := by
    refine tendsto_zero_of_ratio (l := φ⁻¹)
      (by rw [phi_inv]; linarith [phi_lt]) (fun m => one_div_pos.2 (hc m))
      (ir.congr fun m => ?_)
    have := (hc m).ne'
    have := (hc (m + 1)).ne'
    field_simp
  have cδ : Tendsto (fun m => δ m / t m) atTop (𝓝 0) := by
    have s1 : Tendsto (fun m => (s (m + 1) : ℝ) / t m) atTop (𝓝 φ) := by
      have h := (t_div_s hs hr hb ht).comp (tendsto_add_atTop_nat 1)
      have h' := (h.inv₀ one_ne_zero).mul hg
      rw [inv_one, one_mul] at h'
      refine h'.congr fun m => ?_
      have : (s (m + 1) : ℝ) ≠ 0 := by exact_mod_cast (hs (m + 1)).ne'
      have := (hc (m + 1)).ne'
      simp only [Function.comp_apply]
      field_simp
    have lim := (((a.sub s1).add inv0).sub_const 1).abs
    rw [show φ + 1 - φ + 0 - 1 = 0 by ring, abs_zero] at lim
    refine lim.congr fun m => ?_
    have := (hc m).ne'
    have e : (tot t (m + 1) : ℝ) / t m - s (m + 1) / t m + 1 / t m - 1
        = ((tot t (m + 1) : ℝ) - s (m + 1) + 1 - t m) / t m := by field_simp
    rw [e, abs_div, abs_of_pos (hc m)]
  have cδ' : Tendsto (fun m => δ' m / t (m + 1)) atTop (𝓝 0) := by
    have r1 := hg.comp (tendsto_add_atTop_nat 1)
    have a1 := a.comp (tendsto_add_atTop_nat 1)
    have lim := ((r1.const_add 1).sub a1).abs
    rw [show 1 + φ - (φ + 1) = 0 by ring, abs_zero] at lim
    refine lim.congr fun m => ?_
    have := (hc (m + 1)).ne'
    simp only [Function.comp_apply, hδ']
    have e : 1 + (t (m + 1 + 1) : ℝ) / t (m + 1) - (tot t (m + 1 + 1) : ℝ) / t (m + 1)
        = ((t (m + 1) : ℝ) + t (m + 2) - tot t (m + 2)) / t (m + 1) := by
      field_simp
    rw [e, abs_div, abs_of_pos (hc (m + 1))]
  -- the two-step contraction for the holes below the next term
  set x : ℕ → ℝ := fun n => (low t n : ℝ) / t n with hx
  have x0 : ∀ n, 0 ≤ x n := fun n => by positivity
  have x1 : ∀ n, x n ≤ 1 := fun n => by
    rw [hx]; dsimp only
    rw [div_le_one (hc n)]
    have : low t n ≤ t n := by
      refine (card_le_card (t := range (t n)) fun z hz => ?_).trans_eq (card_range _)
      exact mem_range.2 (mem_filter.1 hz).2
    exact_mod_cast this
  have zδ : Tendsto (fun m => δ m / t (m + 2)) atTop (𝓝 0) := by
    have := cδ.mul c2
    rw [zero_mul] at this
    refine this.congr fun m => ?_
    have := (hc m).ne'
    field_simp
  have zδ' : Tendsto (fun m => δ' m / t (m + 2)) atTop (𝓝 0) := by
    have := cδ'.mul c1
    rw [zero_mul] at this
    refine this.congr fun m => ?_
    have := (hc (m + 1)).ne'
    field_simp
  have ip0 : 0 < φ⁻¹ := inv_pos.2 Real.goldenRatio_pos
  have isum : φ⁻¹ + φ⁻¹ * φ⁻¹ = 1 := by
    rw [phi_inv]
    linear_combination Real.goldenRatio_sq
  set ε0 : ℝ := (1 - q) * (φ⁻¹ * φ⁻¹) / 4 with hε0
  have ε0pos : 0 < ε0 := by
    have : 0 < 1 - q := by linarith
    positivity
  have xz : Tendsto x atTop (𝓝 0) := by
    refine tendsto_zero_of_recurrence (a := φ⁻¹ + ε0) (b := q * (φ⁻¹ * φ⁻¹) + ε0)
      (by positivity) (by positivity) ?_ x0 fun ε hε => ?_
    · have e : (1 - q) * (φ⁻¹ * φ⁻¹) = 4 * ε0 := by rw [hε0]; ring
      nlinarith
    have err : Tendsto (fun m => q * (δ m / t (m + 2)) + δ' m / t (m + 2)) atTop (𝓝 0) := by
      simpa using (zδ.const_mul q).add zδ'
    filter_upwards [main, c1.eventually_le_const (show φ⁻¹ < φ⁻¹ + ε0 by linarith),
      (c2.const_mul q).eventually_le_const
        (show q * (φ⁻¹ * φ⁻¹) < q * (φ⁻¹ * φ⁻¹) + ε0 by linarith),
      err.eventually_le_const hε] with m hm k1 k2 k3
    have e : x (m + 2) ≤ ((t (m + 1) : ℝ) / t (m + 2)) * x (m + 1)
        + (q * ((t m : ℝ) / t (m + 2))) * x m
        + (q * (δ m / t (m + 2)) + δ' m / t (m + 2)) := by
      have := div_le_div_of_nonneg_right hm.1 (hc (m + 2)).le
      refine this.trans (le_of_eq ?_)
      simp only [hx]
      have := (hc m).ne'
      have := (hc (m + 1)).ne'
      have := (hc (m + 2)).ne'
      field_simp
      ring
    have u1 := mul_le_mul_of_nonneg_right k1 (x0 (m + 1))
    have u2 := mul_le_mul_of_nonneg_right k2 (x0 m)
    linarith
  -- conclude
  refine (tendsto_add_atTop_iff_nat 2).1 ?_
  have lim : Tendsto (fun m => 2 * x (m + 1) * ((t (m + 1) : ℝ) / t (m + 2))
      + x m * ((t m : ℝ) / t (m + 2)) + δ m / t (m + 2)) atTop (𝓝 0) := by
    have l1 := ((xz.comp (tendsto_add_atTop_nat 1)).const_mul 2).mul c1
    have l2 := xz.mul c2
    simpa using (l1.add l2).add zδ
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ lim
  filter_upwards [main] with m hm
  have := div_le_div_of_nonneg_right hm.2 (hc (m + 2)).le
  refine this.trans (le_of_eq ?_)
  simp only [hx]
  have := (hc m).ne'
  have := (hc (m + 1)).ne'
  have := (hc (m + 2)).ne'
  field_simp
  ring

omit hr hb in
/-- **Section 5.2.** The averaged overlap is controlled by the holes of a short prefix. -/
lemma overlap_le_short (m n : ℕ) (hmn : m ≤ n)
    (h2 : ∀ j ≥ m, t (j + 1) ≤ 2 * t j) (h34 : 4 * t m ≤ 3 * tot t m) (hD : 0 < tot t m / 4) :
    (overlap (holes t n) (t n) : ℝ) ≤ (holes t n).card * ((holes t m).card
      * (1 / ((tot t m / 4 : ℕ) : ℝ) + 1 / ((b n + 1 : ℕ) : ℝ))) := by
  have hpos := t_pos hs ht
  have h1 : (b n + 1) * overlap (holes t n) (t n)
      ≤ (holes t n).card * (((b n + 1) / (tot t m / 4) + 1) * (holes t m).card) := by
    have a := card_nsmul_le_sum (Ico (s n) (s n + (b n + 1)))
      (fun u => overlap (holes t n) u) _ (ht n).2.2
    rw [Nat.card_Ico, Nat.add_sub_cancel_left, smul_eq_mul, sum_overlap] at a
    refine a.trans ?_
    rw [← smul_eq_mul (holes t n).card]
    exact sum_le_card_nsmul _ _ _ fun x _ => card_candidates_le _ _ _ hD
      (fun z => short_interval t m n hmn hpos h2 h34 z) x _ _
  set D := tot t m / 4
  set B := b n + 1 with hB
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hBr : (0 : ℝ) < B := by rw [hB]; push_cast; positivity
  have h3 : (B : ℝ) * overlap (holes t n) (t n)
      ≤ (holes t n).card * ((((B / D : ℕ) : ℝ) + 1) * (holes t m).card) := by
    exact_mod_cast h1
  have h4 : ((B / D : ℕ) : ℝ) ≤ (B : ℝ) / D := Nat.cast_div_le
  refine le_of_mul_le_mul_left (h3.trans ?_) hBr
  have e : (B : ℝ) * ((holes t n).card * ((holes t m).card * (1 / (D : ℝ) + 1 / B)))
      = (holes t n).card * (((B : ℝ) / D + 1) * (holes t m).card) := by
    field_simp
  rw [e]
  gcongr

omit hs hr hb ht in
include hp hbig in
lemma eventually_count_large (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ (b n : ℝ) + 1 := by
  filter_upwards [hbig, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop c]
    with n h1 h2
  have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ p := Real.self_le_rpow_of_one_le (by simp) hp.le
  linarith

include hp hs hr hb hbig ht in
/-- **Section 5.3.** The number of holes grows subexponentially. -/
lemma holes_subexp (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ n, ((holes t n).card : ℝ) ≤ K * Real.exp (δ * n) := by
  have hpos := t_pos hs ht
  -- the length of the blocks
  obtain ⟨L, hL0, hL⟩ : ∃ L : ℕ, 0 < L ∧ 3 * (L : ℝ) + 1 ≤ Real.exp (δ * L) := by
    have h1 : ∀ᶠ L : ℕ in atTop, 16 / δ ^ 2 ≤ (L : ℝ) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop _
    obtain ⟨L, h2, h3⟩ := (h1.and (eventually_gt_atTop 0)).exists
    refine ⟨L, h3, ?_⟩
    have hLr : (1 : ℝ) ≤ L := by exact_mod_cast h3
    have h4 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ δ * L by positivity)
    rw [div_le_iff₀ (by positivity)] at h2
    have h5 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) L)
    nlinarith
  set ε : ℝ := 1 / (L * 2 ^ L) with hε
  have εpos : 0 < ε := by
    have : (0 : ℝ) < L := by exact_mod_cast hL0
    positivity
  have shape := eventually_shape hs hr hb ht
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 shape
  -- a short prefix with few holes
  have big : ∀ᶠ m in atTop, n0 ≤ m ∧ 4 ≤ tot t m ∧
      ((holes t m).card : ℝ) / t m ≤ ε / 16 := by
    have h1 : ∀ᶠ m in atTop, 4 ≤ tot t m := by
      refine eventually_atTop.2 ⟨4, fun m hm => hm.trans ?_⟩
      simpa [tot] using card_nsmul_le_sum (range m) t 1 (fun i _ => hpos i)
    filter_upwards [eventually_ge_atTop n0, h1,
      (holes_density hp hs hr hb hbig ht).eventually_le_const
        (show 0 < ε / 16 by positivity)] with m a b c
    exact ⟨a, b, c⟩
  obtain ⟨m, hm0, hm4, hmd⟩ := big.exists
  have hD : 0 < tot t m / 4 := by omega
  have hR : ∀ᶠ n : ℕ in atTop, (overlap (holes t n) (t n) : ℝ) ≤ ε * (holes t n).card := by
    filter_upwards [eventually_ge_atTop m,
      eventually_count_large hp hbig (2 * (holes t m).card / ε)] with n hmn hB
    have h1 := overlap_le_short hs ht m n hmn (fun j hj => (hn0 j (hm0.trans hj)).2.2.1)
      (hn0 m hm0).2.2.2.2 hD
    set D := tot t m / 4 with hDdef
    set h := (holes t m).card with hh
    have hDr : (0 : ℝ) < D := by exact_mod_cast hD
    have hBr : (0 : ℝ) < ((b n + 1 : ℕ) : ℝ) := by push_cast; positivity
    have htm : (0 : ℝ) < t m := by exact_mod_cast hpos m
    have a1 : (h : ℝ) * (1 / D) ≤ ε / 2 := by
      have c1 : t m ≤ 8 * D := by
        have := (hn0 m hm0).1
        omega
      have c2 : (t m : ℝ) ≤ 8 * D := by exact_mod_cast c1
      rw [div_le_iff₀ htm] at hmd
      rw [mul_one_div, div_le_iff₀ hDr]
      have := mul_le_mul_of_nonneg_left c2 εpos.le
      linarith
    have a2 : (h : ℝ) * (1 / ((b n + 1 : ℕ) : ℝ)) ≤ ε / 2 := by
      rw [mul_one_div, div_le_iff₀ hBr]
      rw [div_le_iff₀ εpos] at hB
      push_cast
      linarith
    refine h1.trans ?_
    rw [mul_comm ε, mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 (hR.and shape)
  set h : ℕ → ℝ := fun n => ((holes t n).card : ℝ) with hh
  set M : ℕ → ℝ := fun n => (mid t n : ℝ) with hM
  set R : ℕ → ℝ := fun n => (overlap (holes t n) (t n) : ℝ) with hRR
  have h0 : ∀ n, 0 ≤ h n := fun n => Nat.cast_nonneg _
  have stepH : ∀ n ≥ n1, h (n + 1) = h n + M n + R n := by
    intro n hn
    have s := (hn1 n hn).2
    simp only [hh, hM, hRR]
    exact_mod_cast card_holes_succ_eq t s.1 s.2.1
  have stepM : ∀ n ≥ n1, M (n + 1) ≤ M n + R n := by
    intro n hn
    have s := (hn1 n hn).2
    simp only [hM, hRR]
    exact_mod_cast mid_succ t s.1 s.2.2.1 s.2.2.2.1
  have MR : ∀ n ≥ n1, M n + R n ≤ h n := by
    intro n _
    simp only [hh, hM, hRR]
    exact_mod_cast mid_add_overlap_le t n
  have dbl : ∀ n ≥ n1, ∀ i, h (n + i) ≤ 2 ^ i * h n := by
    intro n hn i
    induction i with
    | zero => simp
    | succ i ih =>
      have a := stepH (n + i) (by omega)
      have c := MR (n + i) (by omega)
      rw [← add_assoc, pow_succ]
      linarith
  have block : ∀ n ≥ n1, h (n + L) ≤ (3 * L + 1) * h n := by
    intro n hn
    have Rb : ∀ i < L, R (n + i) ≤ h n / L := by
      intro i hi
      have a : R (n + i) ≤ ε * h (n + i) := (hn1 (n + i) (by omega)).1
      have c := dbl n hn i
      have d : (2 : ℝ) ^ i ≤ 2 ^ L := pow_le_pow_right₀ one_le_two hi.le
      refine a.trans ((mul_le_mul_of_nonneg_left
        (c.trans (mul_le_mul_of_nonneg_right d (h0 n))) εpos.le).trans (le_of_eq ?_))
      have : (L : ℝ) ≠ 0 := by exact_mod_cast hL0.ne'
      rw [hε]; field_simp
    have Lr : (0 : ℝ) < L := by exact_mod_cast hL0
    have Mb : ∀ i ≤ L, M (n + i) ≤ h n + i * (h n / L) := by
      intro i
      induction i with
      | zero =>
        intro _
        have a := MR n hn
        have : 0 ≤ R n := Nat.cast_nonneg _
        simp; linarith
      | succ i ih =>
        intro hi
        have a := stepM (n + i) (by omega)
        have c := Rb i (by omega)
        have d := ih (by omega)
        rw [← add_assoc]; push_cast; linarith
    have Hb : ∀ i ≤ L, h (n + i) ≤ (3 * i + 1) * h n := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro hi
        have a := stepH (n + i) (by omega)
        have c := Rb i (by omega)
        have d := Mb i (by omega)
        have e := ih (by omega)
        have f : (i : ℝ) * (h n / L) ≤ h n := by
          rw [mul_div_assoc', div_le_iff₀ Lr, mul_comm (h n)]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : i ≤ L)) (h0 n)
        have g : h n / L ≤ h n := div_le_self (h0 n) (by exact_mod_cast hL0)
        rw [← add_assoc]; push_cast; linarith
    exact Hb L le_rfl
  have blocks : ∀ n ≥ n1, ∀ q, h (n + q * L) ≤ (3 * L + 1) ^ q * h n := by
    intro n hn q
    induction q with
    | zero => simp
    | succ q ih =>
      have a := block (n + q * L) (by omega)
      rw [show n + (q + 1) * L = n + q * L + L by ring, pow_succ']
      refine a.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by positivity)
  have tail : ∀ k, h (n1 + k) ≤ (2 ^ L * h n1) * Real.exp (δ * k) := by
    intro k
    have e : n1 + k = n1 + k % L + (k / L) * L := by
      have := Nat.mod_add_div' k L; omega
    have a := blocks (n1 + k % L) (by omega) (k / L)
    have c := dbl n1 le_rfl (k % L)
    have d : (2 : ℝ) ^ (k % L) ≤ 2 ^ L :=
      pow_le_pow_right₀ one_le_two (Nat.mod_lt _ hL0).le
    have f : (3 * (L : ℝ) + 1) ^ (k / L) ≤ Real.exp (δ * k) := by
      refine (pow_le_pow_left₀ (by positivity) hL _).trans ?_
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have : ((k / L : ℕ) : ℝ) * L ≤ k := by exact_mod_cast Nat.div_mul_le_self k L
      have := mul_le_mul_of_nonneg_left this hδ.le
      linarith
    calc h (n1 + k) = h (n1 + k % L + k / L * L) := by rw [← e]
      _ ≤ (3 * (L : ℝ) + 1) ^ (k / L) * h (n1 + k % L) := a
      _ ≤ Real.exp (δ * k) * (2 ^ L * h n1) :=
          mul_le_mul f (c.trans (mul_le_mul_of_nonneg_right d (h0 _))) (h0 _) (Real.exp_pos _).le
      _ = _ := mul_comm _ _
  refine ⟨2 ^ L * h n1 + ∑ i ∈ range n1, h i, fun n => ?_⟩
  have e1 : 1 ≤ Real.exp (δ * n) := Real.one_le_exp (by positivity)
  have S0 : 0 ≤ ∑ i ∈ range n1, h i := sum_nonneg fun i _ => h0 i
  have P0 : 0 ≤ (2 : ℝ) ^ L * h n1 := mul_nonneg (by positivity) (h0 _)
  change h n ≤ _
  rcases lt_or_ge n n1 with hn | hn
  · have a : h n ≤ ∑ i ∈ range n1, h i :=
      single_le_sum (fun i _ => h0 i) (mem_range.2 hn)
    have c := mul_le_mul_of_nonneg_left e1 (add_nonneg P0 S0)
    linarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    refine (tail k).trans (mul_le_mul (by linarith) ?_ (Real.exp_pos _).le (add_nonneg P0 S0))
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hδ.le)
    exact_mod_cast Nat.le_add_left _ _

include hp hs hr hb hbig ht in
/-- The moving short prefix of Section 5.4 makes the fraction of holes summable. -/
lemma exists_summable_fraction (n0 : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∃ m,
    n0 ≤ m ∧ m ≤ n ∧ 0 < tot t m / 4 ∧
    ((holes t m).card : ℝ) * (1 / ((tot t m / 4 : ℕ) : ℝ) + 1 / ((b n + 1 : ℕ) : ℝ))
      ≤ K * ((n : ℝ) + 1) ^ (-((p + 1) / 2)) := by
  have hpos := t_pos hs ht
  have hg := t_growth hs hr hb ht
  have φpos := Real.goldenRatio_pos
  set l := Real.log φ with hl
  have lpos : 0 < l := Real.log_pos Real.one_lt_goldenRatio
  set θ : ℝ := (p - 1) / (4 * p) with hθ
  have p0 : 0 < p := by linarith
  have θpos : 0 < θ := div_pos (by linarith) (by linarith)
  have θlt : θ < 1 / 4 := by
    rw [hθ, div_lt_iff₀ (by linarith)]; linarith
  set δ := θ * l with hδ
  have δpos : 0 < δ := mul_pos θpos lpos
  obtain ⟨K1, hK1⟩ := holes_subexp hp hs hr hb hbig ht δ δpos
  have K10 : 0 ≤ K1 := by
    have := hK1 0
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at this
    exact (Nat.cast_nonneg _).trans this
  have totpos : ∀ n, 0 < n → 0 < tot t n := fun n hn => by
    have := single_le_sum (f := t) (s := range n) (fun i _ => Nat.zero_le _) (mem_range.2 hn)
    exact (hpos 0).trans_le this
  have totge : ∀ n, n ≤ tot t n := fun n => by
    simpa [tot] using card_nsmul_le_sum (range n) t 1 (fun i _ => hpos i)
  -- exponential growth of the totals
  have gr : Tendsto (fun n => (tot t (n + 1) : ℝ) / tot t n) atTop (𝓝 φ) := by
    have a := (tot_succ_div hpos hg).div (tot_div hpos hg) φpos.ne'
    have e : (φ + 1) / φ = φ := by
      rw [div_eq_iff φpos.ne', ← sq, Real.goldenRatio_sq]
    rw [e] at a
    refine a.congr fun n => ?_
    have : (t n : ℝ) ≠ 0 := by exact_mod_cast (hpos n).ne'
    simp only [Pi.div_apply]
    field_simp
  have low : Real.exp (l - δ) < φ := by
    conv_rhs => rw [← Real.exp_log φpos]
    exact Real.exp_lt_exp.2 (by linarith)
  obtain ⟨m1, hm1⟩ := eventually_atTop.1
    ((gr.eventually_const_le low).and (eventually_gt_atTop 0))
  have tot_low : ∀ k, (tot t m1 : ℝ) * Real.exp (l - δ) ^ k ≤ tot t (m1 + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have a := (hm1 (m1 + k) (by omega)).1
      have : (0 : ℝ) < tot t (m1 + k) := by
        have := (hm1 (m1 + k) (by omega)).2
        exact_mod_cast totpos _ this
      rw [le_div_iff₀ this] at a
      rw [pow_succ, ← mul_assoc, ← add_assoc]
      refine le_trans ?_ a
      rw [mul_comm (Real.exp (l - δ))]
      exact mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
  set c : ℝ := tot t m1 * Real.exp (-(l - δ) * m1) with hc
  have cpos : 0 < c := by
    have : 0 < tot t m1 := totpos _ (hm1 m1 le_rfl).2
    have : (0 : ℝ) < tot t m1 := by exact_mod_cast this
    exact mul_pos this (Real.exp_pos _)
  have tot_exp : ∀ m ≥ m1, c * Real.exp ((l - δ) * m) ≤ tot t m := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    refine le_trans (le_of_eq ?_) (tot_low k)
    rw [hc, mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 2
    push_cast; ring
  set K2 : ℝ := 8 / c * Real.exp (l - δ) with hK2
  have K20 : 0 ≤ K2 := by positivity
  refine ⟨K1 * (K2 + 1), mul_nonneg K10 (by linarith), ?_⟩
  set M := max (max n0 m1) 4 with hM
  have ev1 : ∀ᶠ n : ℕ in atTop, Real.exp (l * (M + 1)) ≤ (b n : ℝ) + 1 :=
    eventually_count_large hp hbig _
  have ev2 : ∀ᶠ n : ℕ in atTop, Real.log 2 + p * Real.log ((n : ℝ) + 1) ≤ l * n := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 := (Real.isLittleO_log_id_atTop.comp_tendsto h1).def
      (show 0 < l / (2 * p) by positivity)
    filter_upwards [h2, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (2 * Real.log 2 / l + 1)] with n a d
    have n1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by simp
    simp only [Function.comp_apply, id_eq] at a
    rw [Real.norm_of_nonneg (Real.log_nonneg n1),
      Real.norm_of_nonneg (by positivity)] at a
    have a' := mul_le_mul_of_nonneg_left a p0.le
    have e : p * (l / (2 * p) * ((n : ℝ) + 1)) = l * ((n : ℝ) + 1) / 2 := by field_simp
    rw [e] at a'
    have d' : 2 * Real.log 2 / l ≤ (n : ℝ) - 1 := by linarith
    rw [div_le_iff₀ lpos] at d'
    linarith
  filter_upwards [ev1, ev2, hbig] with n h1 h2 h3
  set B : ℝ := (b n : ℝ) + 1 with hB
  have B1 : 1 ≤ B := by
    rw [hB]; have := Nat.cast_nonneg (α := ℝ) (b n); linarith
  have B0 : 0 < B := by linarith
  set m := ⌊Real.log B / l⌋₊ with hm
  have logB : l * (M + 1) ≤ Real.log B := by
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have q0 : 0 ≤ Real.log B / l := div_nonneg (Real.log_nonneg B1) lpos.le
  have ml : (m : ℝ) ≤ Real.log B / l := Nat.floor_le q0
  have mu : Real.log B / l < m + 1 := Nat.lt_floor_add_one _
  have mM : M ≤ m := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ lpos]; linarith
  have mn : m ≤ n := by
    have p1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ p := Real.one_le_rpow (by simp) p0.le
    have Bu : B ≤ 2 * ((n : ℝ) + 1) ^ p := by
      have := hb n
      rw [hB]; linarith
    have := Real.log_le_log B0 Bu
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_rpow (by positivity)] at this
    have : Real.log B / l ≤ n := by
      rw [div_le_iff₀ lpos]; linarith
    exact_mod_cast ml.trans this
  have m4 : 4 ≤ m := (le_max_right _ _).trans mM
  have m1m : m1 ≤ m := ((le_max_right _ _).trans (le_max_left _ _)).trans mM
  have tm4 : 4 ≤ tot t m := m4.trans (totge m)
  have hD : 0 < tot t m / 4 := by omega
  refine ⟨m, ((le_max_left _ _).trans (le_max_left _ _)).trans mM, mn, hD, ?_⟩
  set D := tot t m / 4 with hDd
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  -- the three estimates in powers of `B`
  have hm_le : ((holes t m).card : ℝ) ≤ K1 * B ^ θ := by
    refine (hK1 m).trans (mul_le_mul_of_nonneg_left ?_ K10)
    rw [Real.rpow_def_of_pos B0]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left ml δpos.le
    have e : δ * (Real.log B / l) = Real.log B * θ := by
      rw [hδ]; field_simp
    linarith
  have D_le : 1 / (D : ℝ) ≤ K2 * B ^ (θ - 1) := by
    have d1 : tot t m ≤ 8 * D := by omega
    have d2 : (tot t m : ℝ) ≤ 8 * D := by exact_mod_cast d1
    have d3 := (tot_exp m m1m).trans d2
    have d4 : Real.exp (-(l - δ)) * B ^ (1 - θ) ≤ Real.exp ((l - δ) * m) := by
      rw [Real.rpow_def_of_pos B0, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have lδ : 0 ≤ l - δ := by
        have := mul_nonneg (show 0 ≤ 1 - θ by linarith) lpos.le
        rw [hδ]; linarith
      have := mul_le_mul_of_nonneg_left (show Real.log B / l - 1 ≤ m by linarith) lδ
      have e : (l - δ) * (Real.log B / l - 1) = -(l - δ) + Real.log B * (1 - θ) := by
        rw [hδ]; field_simp; ring
      linarith
    have d5 := (mul_le_mul_of_nonneg_left d4 cpos.le).trans d3
    have e : B ^ (θ - 1) = (B ^ (1 - θ))⁻¹ := by
      rw [← Real.rpow_neg B0.le, neg_sub]
    have Bp : (0 : ℝ) < B ^ (1 - θ) := Real.rpow_pos_of_pos B0 _
    rw [e, ← div_eq_mul_inv, div_le_div_iff₀ hDr Bp, one_mul, hK2]
    have d6 := mul_le_mul_of_nonneg_left d5 (show 0 ≤ Real.exp (l - δ) / c by positivity)
    have e1 : Real.exp (l - δ) / c * (c * (Real.exp (-(l - δ)) * B ^ (1 - θ))) = B ^ (1 - θ) := by
      have : Real.exp (l - δ) * Real.exp (-(l - δ)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      field_simp
      linear_combination this
    have e2 : Real.exp (l - δ) / c * (8 * D) = 8 / c * Real.exp (l - δ) * D := by
      ring
    linarith
  have B_le : 1 / B ≤ B ^ (θ - 1) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le B1 (by linarith)
  have pow_le : B ^ (2 * θ - 1) ≤ ((n : ℝ) + 1) ^ (-((p + 1) / 2)) := by
    have e : -((p + 1) / 2) = p * (2 * θ - 1) := by
      rw [hθ]; field_simp; ring
    rw [e, Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)
  have cast : ((b n + 1 : ℕ) : ℝ) = B := by rw [hB]; push_cast; ring
  rw [cast]
  calc ((holes t m).card : ℝ) * (1 / (D : ℝ) + 1 / B)
      ≤ (K1 * B ^ θ) * (K2 * B ^ (θ - 1) + B ^ (θ - 1)) :=
        mul_le_mul hm_le (add_le_add D_le B_le) (by positivity)
          (mul_nonneg K10 (by positivity))
    _ = K1 * (K2 + 1) * B ^ (2 * θ - 1) := by
        have : B ^ (2 * θ - 1) = B ^ θ * B ^ (θ - 1) := by
          rw [← Real.rpow_add B0]; ring_nf
        rw [this]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left pow_le (mul_nonneg K10 (by linarith))

include hp hs hr hb hbig ht in
/-- **Section 5.4.** The greedy perturbation has only linearly many holes. -/
lemma greedy_holes_linear : ∃ C : ℕ, ∀ n, (holes t n).card ≤ C * (n + 1) := by
  have hpos := t_pos hs ht
  have hg := t_growth hs hr hb ht
  have hc : ∀ n, (0 : ℝ) < t n := fun n => by exact_mod_cast hpos n
  -- the candidates lie well inside the prefix
  have range_ev : ∀ᶠ n in atTop, tot t n ≤ 10 * s n ∧ 5 * (s n + b n) ≤ 4 * tot t n := by
    have a : Tendsto (fun n => (t n : ℝ) / tot t n) atTop (𝓝 φ⁻¹) :=
      ((ratio_tot hs hr hb ht).inv₀ Real.goldenRatio_ne_zero).congr fun n => inv_div _ _
    have st : Tendsto (fun n => (s n : ℝ) / t n) atTop (𝓝 1) := by
      have := (t_div_s hs hr hb ht).inv₀ one_ne_zero
      simpa only [inv_div, inv_one] using this
    have bt : Tendsto (fun n => ((s n : ℝ) + b n) / t n) atTop (𝓝 1) := by
      have up : Tendsto (fun n : ℕ => (s n : ℝ) / t n + ((n : ℝ) + 1) ^ p / s n) atTop (𝓝 1) := by
        simpa using st.add (power_div (p := p) hs hr)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le st up (fun n => ?_) fun n => ?_
      · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) (hc n).le
      · dsimp only
        rw [add_div]
        have hsn : (0 : ℝ) < s n := by exact_mod_cast hs n
        have hst : (s n : ℝ) ≤ t n := by exact_mod_cast (ht n).1
        exact add_le_add le_rfl (div_le_div₀ (by positivity) (hb n) hsn hst)
    have r1 : Tendsto (fun n => (s n : ℝ) / tot t n) atTop (𝓝 φ⁻¹) := by
      have := st.mul a
      rw [one_mul] at this
      refine this.congr fun n => ?_
      have := (hc n).ne'
      field_simp
    have r2 : Tendsto (fun n => ((s n : ℝ) + b n) / tot t n) atTop (𝓝 φ⁻¹) := by
      have := bt.mul a
      rw [one_mul] at this
      refine this.congr fun n => ?_
      have := (hc n).ne'
      field_simp
    have i1 : (1 / 10 : ℝ) < φ⁻¹ := by rw [phi_inv]; linarith [phi_gt]
    have i2 : φ⁻¹ < 4 / 5 := by rw [phi_inv]; linarith [phi_lt]
    filter_upwards [r1.eventually_const_le i1, r2.eventually_le_const i2,
      eventually_gt_atTop 0] with n a1 a2 a3
    have tp : (0 : ℝ) < tot t n := by
      have := single_le_sum (f := t) (s := range n) (fun i _ => Nat.zero_le _) (mem_range.2 a3)
      exact_mod_cast (hpos 0).trans_le this
    rw [le_div_iff₀ tp] at a1
    rw [div_le_iff₀ tp] at a2
    have c1 : (tot t n : ℝ) ≤ 10 * s n := by linarith
    have c2 : 5 * ((s n : ℝ) + b n) ≤ 4 * tot t n := by linarith
    exact ⟨by exact_mod_cast c1, by exact_mod_cast c2⟩
  obtain ⟨k, hk⟩ := eventually_atTop.1 (eventually_shape hs hr hb ht)
  set R : ℕ → ℕ := fun n => overlap (holes t n) (t n) with hR
  set M : ℕ → ℕ := fun j => (holes t k).card + ∑ i ∈ Ico k j, R i with hM
  have Msucc : ∀ j ≥ k, M (j + 1) = M j + R j := fun j hj => by
    simp only [hM, sum_Ico_succ_top hj, add_assoc]
  have Mmono : Monotone M := fun a b hab =>
    Nat.add_le_add_left (sum_le_sum_of_subset (Ico_subset_Ico_right hab)) _
  have midM : ∀ j ≥ k, mid t j ≤ M j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact le_trans (card_filter_le _ _) (Nat.le_add_right _ _)
    | succ j hj ih =>
      have s := hk j hj
      have := mid_succ t s.1 s.2.2.1 s.2.2.2.1
      rw [Msucc j hj]
      exact this.trans (Nat.add_le_add_right ih _)
  -- holes in the central part of the prefix
  have central : ∀ j ≥ k + 6, ((holes t j).filter
      fun x => tot t j ≤ 10 * x ∧ 10 * x ≤ 9 * tot t j).card ≤ 14 * M j := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 6 := ⟨j - 6, by omega⟩
    have hi : k ≤ i := by omega
    set e := tot t i with he
    have grow : ∀ l ≥ k, 3 * tot t l ≤ 2 * tot t (l + 1) := by
      intro l hl
      have := (hk l hl).2.1
      rw [tot_succ]; omega
    have far0 : far t e i = 0 := by
      rw [far, card_eq_zero, filter_eq_empty_iff]
      intro x _ h
      omega
    have farle : ∀ l ≤ 6, far t e (i + l) ≤ ∑ a ∈ Ico i (i + l), (2 * mid t a + R a) := by
      intro l
      induction l with
      | zero => intro _; simp [far0]
      | succ l ih =>
        intro hl
        have s := hk (i + l) (by omega)
        have := far_succ t e s.1 s.2.1
        rw [← add_assoc, sum_Ico_succ_top (Nat.le_add_right _ _)]
        have := ih (by omega)
        simp only [hR] at this ⊢
        omega
    have midsum : ∑ a ∈ Ico i (i + 6), mid t a ≤ 6 * M (i + 6) := by
      refine (sum_le_card_nsmul _ _ (M (i + 6)) fun a ha => ?_).trans (by simp)
      rw [mem_Ico] at ha
      exact (midM a (by omega)).trans (Mmono (by omega))
    have Rsum : ∑ a ∈ Ico i (i + 6), R a ≤ M (i + 6) :=
      (sum_le_sum_of_subset (Ico_subset_Ico_left hi)).trans (Nat.le_add_left _ _)
    have fb : far t e (i + 6) ≤ 13 * M (i + 6) := by
      refine (farle 6 le_rfl).trans ?_
      rw [sum_add_distrib, ← mul_sum]
      omega
    have small : 729 * e ≤ 64 * tot t (i + 6) := by
      have g0 := grow i (by omega)
      have g1 := grow (i + 1) (by omega)
      have g2 := grow (i + 2) (by omega)
      have g3 := grow (i + 3) (by omega)
      have g4 := grow (i + 4) (by omega)
      have g5 := grow (i + 5) (by omega)
      simp only [add_assoc, Nat.reduceAdd] at g1 g2 g3 g4 g5
      omega
    have sub : ((holes t (i + 6)).filter
        fun x => tot t (i + 6) ≤ 10 * x ∧ 10 * x ≤ 9 * tot t (i + 6))
        ⊆ ((holes t (i + 6)).filter
            fun x => tot t (i + 6) - t (i + 6) < x ∧ x < t (i + 6))
          ∪ (holes t (i + 6)).filter fun x => (x ≤ tot t (i + 6) - t (i + 6) ∨ t (i + 6) ≤ x)
            ∧ e < x ∧ x < tot t (i + 6) - e := by
      intro x hx
      rw [mem_filter] at hx
      rw [mem_union, mem_filter, mem_filter]
      by_cases h : tot t (i + 6) - t (i + 6) < x ∧ x < t (i + 6)
      · exact Or.inl ⟨hx.1, h⟩
      · have s := (hk (i + 6) (by omega)).2.1
        have : 0 < tot t (i + 6) := (hpos 0).trans_le
          (single_le_sum (f := t) (fun i _ => Nat.zero_le _) (mem_range.2 (by omega)))
        exact Or.inr ⟨hx.1, by omega, by omega, by omega⟩
    have := (card_le_card sub).trans (card_union_le _ _)
    change _ ≤ mid t (i + 6) + far t e (i + 6) at this
    have := midM (i + 6) (by omega)
    omega
  obtain ⟨K, K0, hK⟩ := exists_summable_fraction hp hs hr hb hbig ht k
  set a : ℕ → ℝ := fun n => 28 * K * ((n : ℝ) + 1) ^ (-((p + 1) / 2)) with ha
  have a0 : ∀ n, 0 ≤ a n := fun n => by positivity
  have asum : Summable a := by
    have h1 : Summable fun n : ℕ => (n : ℝ) ^ (-((p + 1) / 2)) :=
      Real.summable_nat_rpow.2 (by linarith)
    have h2 := (summable_nat_add_iff 1).2 h1
    simp only [Nat.cast_add, Nat.cast_one] at h2
    exact h2.mul_left _
  -- the overlap bound
  have Rle : ∀ᶠ n in atTop, (R n : ℝ) ≤ a n * M n := by
    filter_upwards [range_ev, hK, eventually_ge_atTop (k + 6)] with n hr1 ⟨m, m0, mn, hD, hq⟩ hn
    set A := tot t n with hA
    set Cen := (holes t n).filter fun x => A ≤ 10 * x ∧ 10 * x ≤ 9 * A with hCen
    set B := b n + 1 with hB
    set D := tot t m / 4 with hDd
    set hm := (holes t m).card with hhm
    have hmin : B * R n ≤ ∑ c ∈ Cen, 2 * ((Ico (s n) (s n + B)).filter
        fun u => u ≤ A - c ∧ A - c - u ∈ holes t n).card := by
      have m1 := card_nsmul_le_sum (Ico (s n) (s n + (b n + 1)))
        (fun u => overlap (holes t n) u) _ (ht n).2.2
      rw [Nat.card_Ico, Nat.add_sub_cancel_left, smul_eq_mul] at m1
      refine m1.trans ?_
      have each : ∀ u ∈ Ico (s n) (s n + B), overlap (holes t n) u
          ≤ 2 * (Cen.filter fun c => c ≤ A - u ∧ A - u - c ∈ holes t n).card := by
        intro u hu
        rw [mem_Ico] at hu
        have u1 : A ≤ 10 * u := by omega
        have u2 : 5 * u ≤ 4 * A := by omega
        set F := Cen.filter fun c => c ≤ A - u ∧ A - u - c ∈ holes t n with hF
        set G := (holes t n).filter fun x => u ≤ x ∧ x - u ∈ holes t n with hG
        change G.card ≤ 2 * F.card
        have le : ∀ x ∈ holes t n, x ≤ A := fun x hx => ((mem_holes t).1 hx).1
        have c1 : (G.filter fun x => A ≤ 10 * (A - x) ∧ 10 * (A - x) ≤ 9 * A).card
            ≤ F.card := by
          refine card_le_card_of_injOn (fun x => A - x) (fun x hx => ?_) fun x hx y hy e => ?_
          · rw [coe_filter, Set.mem_ofPred_eq, hG, mem_filter] at hx
            obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hx
            have := le x h1
            rw [mem_coe, hF, mem_filter, hCen, mem_filter]
            dsimp only
            refine ⟨⟨holes_symm t h1, h4⟩, by omega, ?_⟩
            rw [show A - u - (A - x) = x - u by omega]; exact h3
          · rw [coe_filter, Set.mem_ofPred_eq, hG, mem_filter] at hx hy
            have := le x hx.1.1
            have := le y hy.1.1
            dsimp only at e
            omega
        have c2 : (G.filter fun x => ¬ (A ≤ 10 * (A - x) ∧ 10 * (A - x) ≤ 9 * A)).card
            ≤ F.card := by
          refine card_le_card_of_injOn (fun x => x - u) (fun x hx => ?_) fun x hx y hy e => ?_
          · rw [coe_filter, Set.mem_ofPred_eq, hG, mem_filter] at hx
            obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hx
            have := le x h1
            rw [mem_coe, hF, mem_filter, hCen, mem_filter]
            dsimp only
            refine ⟨⟨h3, by omega, by omega⟩, by omega, ?_⟩
            rw [show A - u - (x - u) = A - x by omega]; exact holes_symm t h1
          · rw [coe_filter, Set.mem_ofPred_eq, hG, mem_filter] at hx hy
            dsimp only at e
            have := hx.1.2.1
            have := hy.1.2.1
            omega
        have := card_filter_add_card_filter_not (s := G)
          (fun x => A ≤ 10 * (A - x) ∧ 10 * (A - x) ≤ 9 * A)
        omega
      refine (sum_le_sum each).trans (le_of_eq ?_)
      rw [← mul_sum, ← mul_sum]
      congr 1
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun c hc' => sum_congr rfl fun u hu => ?_
      rw [mem_Ico] at hu
      rw [hCen, mem_filter] at hc'
      have := ((mem_holes t).1 hc'.1).1
      have u2 : 5 * u ≤ 4 * A := by omega
      refine if_congr ?_ rfl rfl
      rw [show A - u - c = A - c - u by omega]
      exact and_congr_left' (by omega)
    have hsum : B * R n ≤ Cen.card * (2 * ((B / D + 1) * hm)) := by
      refine hmin.trans ?_
      rw [← smul_eq_mul Cen.card]
      refine sum_le_card_nsmul _ _ _ fun c _ => Nat.mul_le_mul_left _ ?_
      exact card_candidates_le _ _ _ hD (fun z => short_interval t m n mn hpos
        (fun j hj => (hk j (m0.trans hj)).2.2.1) (hk m m0).2.2.2.2 z) _ _ _
    have cen := central n hn
    have hsum' : B * R n ≤ 14 * M n * (2 * ((B / D + 1) * hm)) :=
      hsum.trans (Nat.mul_le_mul_right _ cen)
    have hDr : (0 : ℝ) < D := by exact_mod_cast hD
    have hBr : (0 : ℝ) < B := by rw [hB]; push_cast; positivity
    have h3 : (B : ℝ) * R n ≤ 14 * M n * (2 * ((((B / D : ℕ) : ℝ) + 1) * hm)) := by
      exact_mod_cast hsum'
    have h4 : ((B / D : ℕ) : ℝ) ≤ (B : ℝ) / D := Nat.cast_div_le
    have h5 : (B : ℝ) * R n ≤ B * (28 * M n * ((hm : ℝ) * (1 / (D : ℝ) + 1 / B))) := by
      have e : (B : ℝ) * (28 * M n * ((hm : ℝ) * (1 / (D : ℝ) + 1 / B)))
          = 14 * M n * (2 * (((B : ℝ) / D + 1) * hm)) := by
        field_simp
        ring
      rw [e]
      refine h3.trans ?_
      gcongr
    have h6 := le_of_mul_le_mul_left h5 hBr
    refine h6.trans ?_
    have := mul_le_mul_of_nonneg_left hq (show (0 : ℝ) ≤ 28 * M n by positivity)
    refine this.trans (le_of_eq ?_)
    simp only [ha]; ring
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 (Rle.and (eventually_ge_atTop k))
  have prod : ∀ j, (M (n1 + j) : ℝ) ≤ M n1 * Real.exp (∑ i ∈ range j, a (n1 + i)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := hn1 (n1 + j) (Nat.le_add_right _ _)
      rw [← add_assoc, Msucc _ h1.2, sum_range_succ, Real.exp_add, ← mul_assoc]
      push_cast
      have h2 : (M (n1 + j) : ℝ) + R (n1 + j) ≤ M (n1 + j) * Real.exp (a (n1 + j)) := by
        have h3 := Real.add_one_le_exp (a (n1 + j))
        have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) (M (n1 + j)))
        linarith [h1.1]
      exact h2.trans (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)
  obtain ⟨Mb, hMb⟩ : ∃ Mb : ℕ, ∀ n, M n ≤ Mb := by
    refine ⟨⌈(M n1 : ℝ) * Real.exp (∑' i, a i)⌉₊, fun n => ?_⟩
    refine (Mmono (Nat.le_add_left n n1)).trans ?_
    have h1 : (M (n1 + n) : ℝ) ≤ M n1 * Real.exp (∑' i, a i) := by
      refine (prod n).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _))
      have h2 : ∑ i ∈ range n, a (n1 + i) ≤ ∑ i ∈ range (n1 + n), a i := by
        rw [sum_range_add]
        exact le_add_of_nonneg_left (sum_nonneg fun i _ => a0 i)
      exact h2.trans (asum.sum_le_tsum _ fun i _ => a0 i)
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have lin : ∀ j, (holes t (k + j)).card ≤ (holes t k).card + j * (2 * Mb) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have s := hk (k + j) (Nat.le_add_right _ _)
      rw [← add_assoc, card_holes_succ_eq t s.1 s.2.1, Nat.succ_mul]
      have h1 := (midM (k + j) (Nat.le_add_right _ _)).trans (hMb _)
      have h2 : R (k + j) ≤ Mb := by
        have := Msucc (k + j) (Nat.le_add_right _ _)
        have := hMb (k + j + 1)
        omega
      change _ + mid t (k + j) + R (k + j) ≤ _
      omega
  refine ⟨2 * Mb + ∑ i ∈ range (k + 1), (holes t i).card, fun n => ?_⟩
  set S := ∑ i ∈ range (k + 1), (holes t i).card with hS
  have small : ∀ i ≤ k, (holes t i).card ≤ S := fun i hi =>
    single_le_sum (f := fun i => (holes t i).card) (fun i _ => Nat.zero_le _)
      (mem_range.2 (by omega))
  have expand : (2 * Mb + S) * (n + 1) = 2 * Mb * n + S * n + 2 * Mb + S := by ring
  rcases le_total n k with h | h
  · have := small n h
    omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 := lin j
    have h2 := small k le_rfl
    have h3 : j * (2 * Mb) ≤ 2 * Mb * (k + j) := by
      rw [mul_comm j]; exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    omega

end Greedy

/-! ### One residue class, and Theorem 1 -/

/-- **Sections 5.1 to 5.4.** Under `⌊n^p⌋`-bounds there is a perturbation whose first `n` terms miss
only `O(n)` integers up to their total. -/
theorem exists_linear_holes (s : ℕ → ℕ) (hs : ∀ n, 0 < s n) (hr : GoldenRatioGrowth s)
    (p : ℝ) (hp : 1 < p) (N0 : ℕ) :
    ∃ t : ℕ → ℕ, (∀ n, s n ≤ t n ∧
        t n ≤ s n + if N0 ≤ n then ⌊((n : ℝ) + 1) ^ p⌋₊ else 0) ∧
      ∃ C : ℕ, ∀ n, (holes t n).card ≤ C * (n + 1) := by
  set b : ℕ → ℕ := fun n => if N0 ≤ n then ⌊((n : ℝ) + 1) ^ p⌋₊ else 0 with hbdef
  have hb : ∀ n, (b n : ℝ) ≤ ((n : ℝ) + 1) ^ p := by
    intro n
    have h0 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ p := by positivity
    simp only [hbdef]
    split_ifs
    · exact Nat.floor_le h0
    · simpa using h0
  have hbig : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) ^ p ≤ (b n : ℝ) + 1 := by
    filter_upwards [eventually_ge_atTop N0] with n hn
    simp only [hbdef, ite_eq_left hn]
    exact (Nat.lt_floor_add_one _).le
  obtain ⟨t, ht⟩ := exists_greedy s b
  exact ⟨t, fun n => ⟨(ht n).1, (ht n).2.1⟩, greedy_holes_linear hp hs hr hb hbig ht⟩

/-- **Assertion 2 of Section 1** (Section 5). If the bounds are eventually at least `⌊n^p⌋` for
a fixed `p > 1`, every reference sequence with ratio limit `φ` has a perturbation whose sums
contain `r + dℕ` with `r < d`. -/
theorem exists_progression_of_power (s X : ℕ → ℕ) (hs : ∀ n, 0 < s n)
    (hr : GoldenRatioGrowth s) (p : ℝ) (hp : 1 < p)
    (hX : ∀ᶠ n : ℕ in atTop, ⌊((n : ℝ) + 1) ^ p⌋₊ ≤ X n) :
    ∃ t : ℕ → ℕ, IsUpwardPerturbation s t X ∧
      ∃ r d : ℕ, r < d ∧ ∀ k : ℕ, IsIndexedSum t (r + k * d) := by
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hX
  obtain ⟨t, ht, C, hC⟩ := exists_linear_holes s hs hr p hp N0
  have p0 : 0 < p := by linarith
  have large : ∀ᶠ N : ℕ in atTop, N0 ≤ N ∧ C * (N + 1) + 1 ≤ ⌊((N : ℝ) + 1) ^ p⌋₊ := by
    have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ (p - 1)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop N0, h1.eventually_ge_atTop ((C : ℝ) + 1)] with N a c
    refine ⟨a, Nat.le_floor ?_⟩
    have n1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have e : ((N : ℝ) + 1) ^ p = ((N : ℝ) + 1) ^ (p - 1) * ((N : ℝ) + 1) := by
      rw [Real.rpow_sub_one n1.ne', div_mul_cancel₀ _ n1.ne']
    have := mul_le_mul_of_nonneg_right c n1.le
    rw [e]
    push_cast
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    linarith
  have room : ∀ᶠ j : ℕ in atTop, s j + ⌊((j : ℝ) + 1) ^ p⌋₊ ≤ tot s j := by
    have a := tot_div hs hr
    have c := power_div (p := p) hs hr
    filter_upwards [a.eventually_const_le (show (1.5 : ℝ) < φ by linarith [phi_gt]),
      c.eventually_le_const (show (0 : ℝ) < 0.5 by norm_num)] with j h1 h2
    have sj : (0 : ℝ) < s j := by exact_mod_cast hs j
    rw [le_div_iff₀ sj] at h1
    rw [div_le_iff₀ sj] at h2
    have h3 := Nat.floor_le (show (0 : ℝ) ≤ ((j : ℝ) + 1) ^ p by positivity)
    have : (s j : ℝ) + ⌊((j : ℝ) + 1) ^ p⌋₊ ≤ tot s j := by
      linarith
    exact_mod_cast this
  obtain ⟨n2, hn2⟩ := eventually_atTop.1 room
  obtain ⟨N, ⟨hN, hNd⟩, hN2⟩ := (large.and (eventually_ge_atTop n2)).exists
  set d := (holes t N).card + 1 with hd
  have dle : d ≤ ⌊((N : ℝ) + 1) ^ p⌋₊ := by
    have := hC N
    omega
  have d0 : 0 < d := Nat.succ_pos _
  -- a residue class without holes
  obtain ⟨r, rd, hfull⟩ : ∃ r < d, ∀ z ≤ tot t N, z % d = r → z ∈ Pset t N := by
    by_contra hc
    push Not at hc
    have : range d ⊆ (holes t N).image (· % d) := by
      intro r hr'
      obtain ⟨z, h1, h2, h3⟩ := hc r (mem_range.1 hr')
      exact mem_image.2 ⟨z, (mem_holes t).2 ⟨h1, h3⟩, h2⟩
    have := (card_le_card this).trans card_image_le
    rw [card_range] at this
    omega
  set t' : ℕ → ℕ := fun i => if i < N then t i else d * ((s i + d - 1) / d) with ht'
  have tail : ∀ i ≥ N, s i ≤ t' i ∧ t' i ≤ s i + (d - 1) ∧ d ∣ t' i := by
    intro i hi
    have e : t' i = d * ((s i + d - 1) / d) := ite_eq_right (by omega)
    have h1 := Nat.div_add_mod (s i + d - 1) d
    have h2 := Nat.mod_lt (s i + d - 1) d0
    rw [e]
    exact ⟨by omega, by omega, dvd_mul_right _ _⟩
  have pert : ∀ i, s i ≤ t' i ∧ t' i ≤ s i + X i := by
    intro i
    by_cases hi : i < N
    · have e : t' i = t i := ite_eq_left hi
      have h := ht i
      rw [e]
      refine ⟨h.1, h.2.trans (Nat.add_le_add_left ?_ _)⟩
      split_ifs with h'
      · exact hN0 i h'
      · exact Nat.zero_le _
    · have hi' : N ≤ i := not_lt.1 hi
      have h := tail i hi'
      refine ⟨h.1, h.2.1.trans (Nat.add_le_add_left ?_ _)⟩
      have h1 : ⌊((N : ℝ) + 1) ^ p⌋₊ ≤ ⌊((i : ℝ) + 1) ^ p⌋₊ := by
        refine Nat.floor_le_floor (Real.rpow_le_rpow (by positivity) ?_ p0.le)
        have : (N : ℝ) ≤ i := by exact_mod_cast hi'
        linarith
      have h2 := hN0 i (hN.trans hi')
      omega
  have full : ∀ j ≥ N, ∀ z ≤ tot t' j, z % d = r → z ∈ Pset t' j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      have c : ∀ n ≤ N, Pset t' n = Pset t n ∧ tot t' n = tot t n := by
        intro n
        induction n with
        | zero => intro _; exact ⟨rfl, rfl⟩
        | succ n ih =>
          intro hn
          have e : t' n = t n := ite_eq_left (by omega : n < N)
          obtain ⟨a, b⟩ := ih (by omega)
          exact ⟨by rw [Pset, Pset, a, e], by rw [tot_succ, tot_succ, b, e]⟩
      rw [(c N le_rfl).1, (c N le_rfl).2]
      exact hfull
    | succ j hj ih =>
      intro z hz hzr
      rw [tot_succ] at hz
      rw [Pset, mem_union, mem_image]
      rcases le_or_gt z (tot t' j) with h | h
      · exact Or.inl (ih z h hzr)
      · have h1 := tail j hj
        have h2 : t' j ≤ tot t' j := by
          have h3 := hn2 j (hN2.trans hj)
          have h4 : tot s j ≤ tot t' j := sum_le_sum fun i _ => (pert i).1
          have h5 : ⌊((N : ℝ) + 1) ^ p⌋₊ ≤ ⌊((j : ℝ) + 1) ^ p⌋₊ := by
            refine Nat.floor_le_floor (Real.rpow_le_rpow (by positivity) ?_ p0.le)
            have : (N : ℝ) ≤ j := by exact_mod_cast hj
            linarith
          omega
        refine Or.inr ⟨z - t' j, ih _ (by omega) ?_, by omega⟩
        obtain ⟨q, hq⟩ := h1.2.2
        rw [← hzr, hq, Nat.sub_mul_mod (by omega)]
  refine ⟨t', pert, r, d, rd, fun k => ?_⟩
  set z := r + k * d with hz
  set j := max N z with hj
  have zj : z ≤ tot t' j := by
    have : j ≤ tot t' j := by
      simpa [tot] using card_nsmul_le_sum (range j) t' 1
        (fun i _ => (hs i).trans_le (pert i).1)
    exact (le_max_right _ _).trans this
  have zr : z % d = r := by
    rw [hz, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt rd]
  have := full j (le_max_left _ _) z zj zr
  obtain ⟨I, -, e⟩ := (mem_Pset t' j z).1 this
  exact ⟨I, e⟩

/-- Above base one the bounds `⌊β^n⌋` cannot obstruct subcompleteness. -/
theorem no_obstruction_of_one_lt (β : ℝ) (hβ : 1 < β) :
    ¬ HasSubcompletenessObstruction (fun n => ⌊β ^ (n + 1)⌋₊) := by
  rintro ⟨s, hs, hr, h⟩
  have hX : ∀ᶠ n : ℕ in atTop, ⌊((n : ℝ) + 1) ^ (2 : ℝ)⌋₊ ≤ ⌊β ^ (n + 1)⌋₊ := by
    have h1 := (tendsto_pow_const_div_const_pow_of_one_lt 2 hβ).comp (tendsto_add_atTop_nat 1)
    filter_upwards [h1.eventually_le_const one_pos] with n hn
    simp only [Function.comp_apply] at hn
    rw [div_le_one (pow_pos (by linarith) _)] at hn
    refine Nat.floor_le_floor ?_
    rw [Real.rpow_two]
    exact_mod_cast hn
  obtain ⟨t, ht, r, d, rd, hk⟩ := exists_progression_of_power s _ hs hr 2 one_lt_two hX
  exact h t ht ⟨r, d, (Nat.zero_le r).trans_lt rd, hk⟩

/-- Up to base one the bounds `⌊β^n⌋` allow an obstruction. -/
theorem obstruction_of_le_one (β : ℝ) (hβ0 : 0 ≤ β) (hβ : β ≤ 1) :
    HasSubcompletenessObstruction (fun n => ⌊β ^ (n + 1)⌋₊) := by
  refine obstruction_of_le 1 _ fun n => ?_
  exact Nat.floor_le_of_le (by simpa using pow_le_one₀ (n := n + 1) hβ0 hβ)

/-- **Theorem 1**, for every positive base. -/
theorem obstruction_iff (β : ℝ) (hβ : 0 < β) :
    HasSubcompletenessObstruction (fun n => ⌊β ^ (n + 1)⌋₊) ↔ β ≤ 1 := by
  constructor
  · intro h
    by_contra hc
    exact no_obstruction_of_one_lt β (not_le.1 hc) h
  · exact obstruction_of_le_one β hβ.le

/-- Every constant bound allows an obstruction, and for `0 < β < φ` the bounds `⌊β^n⌋` allow
one exactly when `β ≤ 1` (**Theorem 1**). -/
theorem subcompleteness_threshold :
    (∀ B : ℕ, HasSubcompletenessObstruction (fun _ => B)) ∧
    (∀ β : ℝ, 0 < β → β < φ →
      (HasSubcompletenessObstruction (fun n => ⌊β ^ (n + 1)⌋₊) ↔ β ≤ 1)) :=
  ⟨fun B => obstruction_of_le B _ fun _ => le_rfl, fun β hβ _ => obstruction_iff β hβ⟩

/-- Section 3, second example: `b_m ~ m φ^(m-3) / √5`, with `bigB n = b_{n+1}`. -/
theorem bigB_asymptotic :
    Tendsto (fun n : ℕ => (bigB n : ℝ) / (((n : ℝ) + 1) * φ ^ n / (φ ^ 2 * Real.sqrt 5)))
      atTop (𝓝 1) := by
  have hp := Real.goldenRatio_pos
  set u : ℕ → ℝ := fun n => bigB n with hu
  set v : ℕ → ℝ := fun n => (u (n + 1) + u n / φ) / φ ^ n with hv
  have vs : ∀ n, v (n + 1) - v n = (surplus n : ℝ) / φ ^ (n + 1) := by
    intro n
    have h1 : u (n + 2) = u (n + 1) + u n + (surplus n : ℝ) := by
      simp only [hu]; exact_mod_cast bigB_rec n
    have key : u (n + 2) + u (n + 1) / φ
        = φ * (u (n + 1) + u n / φ) + (surplus n : ℝ) := by
      rw [h1, div_eq_mul_inv, div_eq_mul_inv, phi_inv]
      linear_combination (-(u n)) * Real.goldenRatio_sq
    simp only [hv]
    rw [show n + 1 + 1 = n + 2 from rfl, key, pow_succ]
    field_simp
    ring
  have inv0 : Tendsto (fun n : ℕ => (φ⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hp.le)
      (by rw [phi_inv]; linarith [phi_lt])
  have dlim : Tendsto (fun n => v (n + 1) - v n) atTop (𝓝 (φ ^ 2)⁻¹) := by
    have lo : ∀ n, (φ ^ 2)⁻¹ ≤ v (n + 1) - v n := by
      intro n
      rw [vs, le_div_iff₀ (pow_pos hp _)]
      have : φ ^ n / φ ≤ (surplus n : ℝ) := Nat.le_ceil _
      refine le_trans (le_of_eq ?_) this
      rw [pow_succ]; field_simp
      try (rw [Real.goldenRatio]; ring)
    have hi : ∀ n, v (n + 1) - v n ≤ (φ ^ 2)⁻¹ + (φ⁻¹) ^ n := by
      intro n
      rw [vs, div_le_iff₀ (pow_pos hp _)]
      have h1 : (surplus n : ℝ) ≤ φ ^ n / φ + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      refine h1.trans ?_
      have e : ((φ ^ 2)⁻¹ + (φ⁻¹) ^ n) * φ ^ (n + 1) = φ ^ n / φ + φ := by
        rw [inv_pow, pow_succ]; field_simp
        try (rw [Real.goldenRatio]; ring)
      rw [e]; linarith [Real.one_lt_goldenRatio]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ lo hi
    simpa using tendsto_const_nhds.add inv0
  have vlim : Tendsto (fun n : ℕ => v n / n) atTop (𝓝 (φ ^ 2)⁻¹) := by
    have h := dlim.cesaro
    have : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (v n - v 0) + v 0 * (n : ℝ)⁻¹) atTop
        (𝓝 ((φ ^ 2)⁻¹ + v 0 * 0)) := by
      refine Tendsto.add (h.congr fun n => ?_) (tendsto_inv_atTop_nhds_zero_nat.const_mul _)
      rw [Finset.sum_range_sub v]
    rw [mul_zero, add_zero] at this
    exact this.congr fun n => by ring
  set c := (φ ^ 2 * Real.sqrt 5)⁻¹ with hc
  have s5 : Real.sqrt 5 = 2 * φ - 1 := by rw [Real.goldenRatio]; ring
  have s50 : (0:ℝ) < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have gen : ∀ a r : ℝ, 0 < a → 0 < r → a ^ 2 + 1 = a * r →
      (a ^ 2 * r)⁻¹ = (a ^ 2)⁻¹ / a - (a ^ 2)⁻¹ * (a ^ 2 * r)⁻¹ := by
    intro a r ha hr h
    rw [eq_sub_iff_add_eq]; field_simp; linear_combination h
  have h5 : φ ^ 2 + 1 = φ * Real.sqrt 5 := by
    rw [s5]; linear_combination -Real.goldenRatio_sq
  have c1 : c = (φ ^ 2)⁻¹ / φ - (φ ^ 2)⁻¹ * c := by
    rw [hc]; exact gen _ _ hp s50 h5
  set y : ℕ → ℝ := fun n => u n / φ ^ n / ((n:ℝ) + 1) with hy
  have q0 : (0 : ℝ) ≤ (φ ^ 2)⁻¹ := by positivity
  have q1 : (φ ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀
    (one_lt_pow₀ Real.one_lt_goldenRatio two_ne_zero)
  have ynn : ∀ n, 0 ≤ y n := fun n => by simp only [hy, hu]; positivity
  have ys : ∀ n : ℕ, y (n + 1) * (((n:ℝ) + 2) / ((n:ℝ)+1))
      = v n / ((n:ℝ)+1) / φ - (φ ^ 2)⁻¹ * y n := by
    intro n
    have a : (0:ℝ) < (n:ℝ)+1 := by positivity
    have b : (0:ℝ) < (n:ℝ)+2 := by positivity
    simp only [hy, hv]
    rw [pow_succ, Nat.cast_add, Nat.cast_one, show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
    field_simp
    ring
  have vlim' : Tendsto (fun n : ℕ => v n / ((n:ℝ)+1)) atTop (𝓝 (φ ^ 2)⁻¹) := by
    have := vlim.mul (tendsto_natCast_div_add_atTop (1:ℝ))
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n:ℝ) ≠ 0 := by positivity
    field_simp
  set w : ℕ → ℝ := fun n => y (n + 1) * (((n:ℝ) + 2) / ((n:ℝ)+1)) - y (n+1) with hw
  have ybd : ∀ n, y (n+1) ≤ v n / ((n:ℝ)+1) / φ := by
    intro n
    have h1 : y (n+1) ≤ y (n + 1) * (((n:ℝ) + 2) / ((n:ℝ)+1)) := by
      refine le_mul_of_one_le_right (ynn _) ?_
      rw [one_le_div (by positivity)]; linarith
    have := mul_nonneg q0 (ynn n)
    rw [ys] at h1; linarith
  have wlim : Tendsto w atTop (𝓝 0) := by
    have hi : ∀ n, w n ≤ v n / ((n:ℝ)+1) / φ * (1 / ((n:ℝ)+1)) := by
      intro n
      have e : w n = y (n+1) * (1 / ((n:ℝ)+1)) := by
        have : (n:ℝ)+1 ≠ 0 := by positivity
        simp only [hw]; field_simp; ring
      rw [e]; exact mul_le_mul_of_nonneg_right (ybd n) (by positivity)
    have lo : ∀ n, 0 ≤ w n := by
      intro n
      have : y (n+1) ≤ y (n + 1) * (((n:ℝ) + 2) / ((n:ℝ)+1)) := by
        refine le_mul_of_one_le_right (ynn _) ?_
        rw [one_le_div (by positivity)]; linarith
      simp only [hw]; linarith
    refine squeeze_zero lo hi ?_
    simpa using (vlim'.div_const φ).mul tendsto_one_div_add_atTop_nhds_zero_nat
  clear_value w y v
  have key : Tendsto (fun n => |y n - c|) atTop (𝓝 0) := by
    refine tendsto_zero_of_contraction
      (η := fun n => |v n / ((n:ℝ)+1) / φ - (φ ^ 2)⁻¹ / φ - w n|) q0 q1
      (fun n => abs_nonneg _) ?_ (Eventually.of_forall fun n => ?_)
    · have h := (((vlim'.div_const φ).sub_const ((φ ^ 2)⁻¹ / φ)).sub wlim).abs
      rw [sub_self, sub_zero, abs_zero] at h
      exact h
    have e : y (n + 1) - c = (v n / ((n:ℝ)+1) / φ - (φ ^ 2)⁻¹ / φ - w n)
        + (-((φ ^ 2)⁻¹ * (y n - c))) := by
      simp only [hw]; rw [ys]; linear_combination -c1
    rw [e]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_neg, abs_mul, abs_of_nonneg q0, add_comm]
  have ylim : Tendsto y atTop (𝓝 c) :=
    tendsto_sub_nhds_zero_iff.1 ((tendsto_zero_iff_abs_tendsto_zero _).2 key)
  have c0 : c ≠ 0 := by rw [hc]; positivity
  have := ylim.div_const c
  rw [div_self c0] at this
  refine this.congr fun n => ?_
  have e : ∀ a b d f : ℝ, a / b / d / f⁻¹ = a / (d * b / f) := fun a b d f => by
    rw [div_inv_eq_mul, div_div, div_div_eq_mul_div, mul_comm b d, div_mul_eq_mul_div]
  rw [hc]
  simp only [hy, hu]
  exact e _ _ _ _

end BurrErdosPerturbedSequences

