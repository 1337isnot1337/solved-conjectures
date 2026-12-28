import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform distribution modulo one is stable under vanishing perturbations modulo one

`UD y` says that the real sequence `(y i)_{i ≥ 0}` is uniformly distributed modulo one: every
half-open interval `[l, u) ⊆ [0, 1]` receives the limiting proportion `u - l` of the fractional
parts.  The main lemma `UD.of_tendsto` says that if `x i - y i - m i → 0` for integers `m i`
and `y` is uniformly distributed modulo one, then so is `x`.
-/

namespace MendesFrancePisotCantor

open Filter Topology Finset

noncomputable section

/-- The proportion of `i < n` with `fract (y i) ∈ [l, u)`. -/
def freq (y : ℕ → ℝ) (l u : ℝ) (n : ℕ) : ℝ :=
  (((Finset.range n).filter fun i => Int.fract (y i) ∈ Set.Ico l u).card : ℝ) / n

/-- Uniform distribution modulo one of a real sequence indexed by `ℕ`. -/
def UD (y : ℕ → ℝ) : Prop :=
  ∀ l u : ℝ, 0 ≤ l → l < u → u ≤ 1 → Tendsto (freq y l u) atTop (𝓝 (u - l))

lemma freq_nonneg (y : ℕ → ℝ) (l u : ℝ) (n : ℕ) : 0 ≤ freq y l u n := by
  unfold freq; positivity

/-- The three counts over `[0, l)`, `[l, u)` and `[u, 1)` add up to `n`. -/
lemma freq_split (y : ℕ → ℝ) {l u : ℝ} (hlu : l ≤ u) {n : ℕ}
    (hn : 0 < n) : freq y 0 l n + freq y l u n + freq y u 1 n = 1 := by
  unfold freq
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [← add_div, ← add_div, div_eq_one_iff_eq hn']
  simp only [Finset.card_filter]
  push_cast
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have : ∀ i ∈ Finset.range n,
      ((if Int.fract (y i) ∈ Set.Ico 0 l then (1 : ℝ) else 0) +
        (if Int.fract (y i) ∈ Set.Ico l u then 1 else 0) +
        (if Int.fract (y i) ∈ Set.Ico u 1 then 1 else 0)) = 1 := by
    intro i _
    have h0 := Int.fract_nonneg (y i)
    have h1 := Int.fract_lt_one (y i)
    simp only [Set.mem_Ico]
    rcases lt_or_ge (Int.fract (y i)) l with ha | ha
    · have hb : Int.fract (y i) < u := lt_of_lt_of_le ha hlu
      simp [h0, ha, not_le.mpr ha, not_le.mpr hb]
    · rcases lt_or_ge (Int.fract (y i)) u with hb | hb
      · simp [h0, ha, hb, not_lt.mpr ha, not_le.mpr hb]
      · simp [h0, h1, hb, not_lt.mpr hb, not_lt.mpr ha]
  rw [Finset.sum_congr rfl this]; simp

/-- The lower bound: eventually the proportion for `x` is at least `u - l - η`. -/
lemma lower_bound {x y : ℕ → ℝ} {m : ℕ → ℤ} (hy : UD y)
    (hxy : Tendsto (fun i => x i - y i - m i) atTop (𝓝 0)) {l u : ℝ} (hl : 0 ≤ l)
    (hu : u ≤ 1) {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop, u - l - η ≤ freq x l u n := by
  by_cases hsmall : u - l ≤ η
  · exact Eventually.of_forall fun n => by linarith [freq_nonneg x l u n]
  push Not at hsmall
  set δ := η / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hxy) δ hδ0
  have hy' := (Metric.tendsto_atTop.mp
    (hy (l + δ) (u - δ) (by linarith) (by linarith) (by linarith))) δ hδ0
  obtain ⟨N1, hN1⟩ := hy'
  obtain ⟨N2, hN2⟩ : ∃ N2 : ℕ, (N0 : ℝ) / δ < N2 := exists_nat_gt _
  filter_upwards [eventually_ge_atTop (max (max N1 N2) 1)] with n hn
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnpos : 0 < n := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hn)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  -- the count for `y` on the shrunken interval, minus the first `N0` indices
  have hsub : ((Finset.range n).filter fun i => Int.fract (y i) ∈ Set.Ico (l + δ) (u - δ)) ⊆
      ((Finset.range n).filter fun i => Int.fract (x i) ∈ Set.Ico l u) ∪ Finset.range N0 := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Set.mem_Ico] at hi ⊢
    by_cases hiN : i < N0
    · exact Or.inr hiN
    · left
      refine ⟨hi.1, ?_⟩
      have hclose := hN0 i (le_of_not_gt hiN)
      rw [Real.dist_eq, sub_zero] at hclose
      have habs := abs_lt.mp hclose
      have hfr : Int.fract (x i) = x i - ((m i + ⌊y i⌋ : ℤ) : ℝ) := by
        rw [Int.fract_eq_iff]
        have hfy : y i = ⌊y i⌋ + Int.fract (y i) := (Int.floor_add_fract (y i)).symm
        refine ⟨?_, ?_, ⟨m i + ⌊y i⌋, ?_⟩⟩
        · push_cast; linarith
        · push_cast; linarith
        · push_cast; ring
      rw [hfr]
      have hfy : y i = ⌊y i⌋ + Int.fract (y i) := (Int.floor_add_fract (y i)).symm
      push_cast
      constructor <;> linarith
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hcard
  have hcardR : (((Finset.range n).filter fun i =>
      Int.fract (y i) ∈ Set.Ico (l + δ) (u - δ)).card : ℝ) ≤
      (((Finset.range n).filter fun i => Int.fract (x i) ∈ Set.Ico l u).card : ℝ) + N0 := by
    exact_mod_cast hcard
  have hfy := hN1 n hn1
  rw [Real.dist_eq] at hfy
  have hfy' := (abs_lt.mp hfy).1
  have hfx : freq y (l + δ) (u - δ) n ≤ freq x l u n + N0 / n := by
    unfold freq; rw [← add_div]; gcongr
  have hN0n : (N0 : ℝ) / n < δ := by
    rw [div_lt_iff₀ hnR]
    have h2 : (N0 : ℝ) / δ < n := lt_of_lt_of_le hN2 (by exact_mod_cast hn2)
    rw [div_lt_iff₀ hδ0] at h2; linarith
  linarith

/-- If `y` is uniformly distributed modulo one and `x i - y i` tends to zero modulo one, i.e.
`x i - y i - m i → 0` for some integers `m i`, then `x` is uniformly distributed modulo one. -/
theorem UD.of_tendsto {x y : ℕ → ℝ} {m : ℕ → ℤ} (hy : UD y)
    (hxy : Tendsto (fun i => x i - y i - m i) atTop (𝓝 0)) : UD x := by
  intro l u hl hlu hu
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hη : 0 < ε / 3 := by positivity
  have h1 := lower_bound hy hxy hl hu hη
  have h2 := lower_bound hy hxy le_rfl (hlu.le.trans hu) hη
  have h3 := lower_bound hy hxy (hl.trans hlu.le) le_rfl hη
  obtain ⟨N, hN⟩ := (h1.and (h2.and (h3.and (eventually_ge_atTop 1)))).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hN n hn
  have hs := freq_split x hlu.le (n := n) a4
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end

end MendesFrancePisotCantor
