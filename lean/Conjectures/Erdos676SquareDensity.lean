import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.PSeries

/-!
# Erdős's square-modulus density criterion

Formalization of Theorem 1 of `results/erdos-676-square-density/proof.md`.

For widths `0 ≤ w m ≤ m ^ 2` at bases `m ≥ 2` and a fixed `a0 ≥ 1`, a *hit* at base `m` is a
representation `n = a * m ^ 2 + b` with `a ≥ a0` and `0 ≤ b < w m` (`Hit`).

* `erdos676_density_criterion`: the positive integers with no hit (`Exceptions`) have a natural
  density (`HasNatDensity`, defined by the limit of `#(S ∩ [1, X]) / X`), and it is positive iff
  every `w m < m ^ 2` and `∑_{m ≥ 2} w m / m ^ 2 < ∞`.
* `erdos676_almost_all_k_hits` / `erdos676_density_one_k_hits`: if the sum diverges, then for
  every fixed `k`, almost all positive integers have at least `k` distinct hitting bases.
* `erdos676_reciprocal_criterion`, `erdos676_printed_criterion`,
  `erdos676_printed_reciprocal_criterion`: Erdős's reciprocal-sum specialization, also with the
  printed endpoints `a > 1`, `0 < b < v m`.

The divergent case is the repository's second-moment argument: hits whose quotient has a
square divisor `s ^ 2` with `s > R` are discarded (`HitR`, `count_loss_le`); pairs forced to
share an offset then cannot both survive unless both reduced bases are at most `R`
(`hitR_pair_small`); the remaining pair correlations are bounded by `pair_bound`, `sum_c2_le`
and the weight estimate `sum_c4_le`, giving `second_moment` and Chebyshev's inequality.
The convergent case uses periodicity of each finite cutoff and the tail bound
`countUpTo_cutoff_le`; positivity uses the progression `n ≡ -1 (mod (Y!)^2)`
(`density_pos_of_summable`).
-/

open Filter Topology Finset

noncomputable section
open scoped Classical

namespace Erdos676SquareDensity

/-- A hit at base `m` for `n`: `n = a * m ^ 2 + b` with `a ≥ a0` and `0 ≤ b < w m`. -/
def Hit (w : ℕ → ℕ) (a0 n m : ℕ) : Prop :=
  ∃ a b, n = a * m ^ 2 + b ∧ a0 ≤ a ∧ b < w m

/-- The positive integers with no hit at any base `m ≥ 2`. -/
def Exceptions (w : ℕ → ℕ) (a0 : ℕ) : Set ℕ :=
  {n | 1 ≤ n ∧ ∀ m, 2 ≤ m → ¬ Hit w a0 n m}

/-- Number of elements of `S` in `{1, …, X}`. -/
def countUpTo (S : Set ℕ) (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter (· ∈ S)).card

/-- Natural density: `#(S ∩ [1, X]) / X → δ`. -/
def HasNatDensity (S : Set ℕ) (δ : ℝ) : Prop :=
  Tendsto (fun X : ℕ => (countUpTo S X : ℝ) / X) atTop (𝓝 δ)

/-- The density `w m / m ^ 2` of the hits at base `m`. -/
def dens (w : ℕ → ℕ) (m : ℕ) : ℝ := (w m : ℝ) / (m : ℝ) ^ 2

lemma dens_nonneg (w : ℕ → ℕ) (m : ℕ) : 0 ≤ dens w m := by
  unfold dens; positivity

/-! ### Elementary facts about hits -/

lemma hit_mod {w : ℕ → ℕ} {a0 n m : ℕ} (hw : w m ≤ m ^ 2) (h : Hit w a0 n m) :
    n % m ^ 2 < w m := by
  obtain ⟨a, b, rfl, -, hb⟩ := h
  have : b < m ^ 2 := lt_of_lt_of_le hb hw
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt this]
  exact hb

lemma hit_le {w : ℕ → ℕ} {a0 n m : ℕ} (ha0 : 1 ≤ a0) (h : Hit w a0 n m) : m ^ 2 ≤ n := by
  obtain ⟨a, b, rfl, ha, -⟩ := h
  nlinarith

lemma hit_of_mod {w : ℕ → ℕ} {a0 n m : ℕ} (hm : 0 < m) (hn : a0 * m ^ 2 ≤ n)
    (hmod : n % m ^ 2 < w m) : Hit w a0 n m := by
  refine ⟨n / m ^ 2, n % m ^ 2, (Nat.div_add_mod' n (m ^ 2)).symm, ?_, hmod⟩
  exact (Nat.le_div_iff_mul_le (by positivity)).2 hn

/-! ### Counting lemmas -/

lemma Icc_one_eq_Ioc (X : ℕ) : Finset.Icc 1 X = Finset.Ioc 0 X := by
  ext n; simp; omega

lemma countUpTo_succ (S : Set ℕ) (X : ℕ) :
    (countUpTo S (X + 1) : ℝ) = countUpTo S X + if X + 1 ∈ S then 1 else 0 := by
  unfold countUpTo
  rw [Icc_one_eq_Ioc, Icc_one_eq_Ioc, Finset.card_filter, Finset.card_filter,
    Finset.sum_Ioc_succ_top (Nat.zero_le X)]
  push_cast
  split_ifs <;> simp

lemma countUpTo_mono {S T : Set ℕ} (h : S ⊆ T) (X : ℕ) : countUpTo S X ≤ countUpTo T X := by
  unfold countUpTo
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, h hn.2⟩

lemma countUpTo_le (S : Set ℕ) (X : ℕ) : countUpTo S X ≤ X := by
  unfold countUpTo
  calc _ ≤ (Finset.Icc 1 X).card := Finset.card_filter_le _ _
    _ = X := by simp

/-- Points of `[0, N]` pairwise congruent modulo `q` number at most `N / q + 1`. -/
lemma card_le_of_modEq {S : Finset ℕ} {N q : ℕ} (hS : S ⊆ Finset.range (N + 1))
    (hc : ∀ x ∈ S, ∀ y ∈ S, x % q = y % q) : S.card ≤ N / q + 1 := by
  have h := Finset.card_le_card_of_injOn (s := S) (fun x => x / q) (t := Finset.range (N / q + 1)) ?_ ?_
  · simpa using h
  · intro x hx
    have := hS hx
    simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_range] at this ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  · intro x hx y hy hxy
    simp only at hxy
    rw [← Nat.div_add_mod x q, ← Nat.div_add_mod y q, hxy, hc x hx y hy]

/-- The number of hits at base `m` in `[1, X]` is at most `w m * X / m ^ 2`. -/
lemma count_hit_le (w : ℕ → ℕ) {a0 m : ℕ} (ha0 : 1 ≤ a0) (hm : 0 < m) (X : ℕ) :
    ((((Finset.Icc 1 X).filter (fun n => Hit w a0 n m)).card : ℕ) : ℝ) ≤
      (w m : ℝ) * X / (m : ℝ) ^ 2 := by
  have hsub : (Finset.Icc 1 X).filter (fun n => Hit w a0 n m) ⊆
      ((Finset.Icc 1 (X / m ^ 2)) ×ˢ Finset.range (w m)).image
        (fun p : ℕ × ℕ => p.1 * m ^ 2 + p.2) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨-, hnX⟩, a, b, rfl, ha, hb⟩ := hn
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Finset.mem_range,
      Prod.exists]
    refine ⟨a, b, ⟨⟨by omega, ?_⟩, hb⟩, rfl⟩
    exact (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_product] at h1
  simp only [Nat.card_Icc, add_tsub_cancel_right, Finset.card_range] at h1
  have h2 : ((X / m ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / (m : ℝ) ^ 2 := by
    have := Nat.cast_div_le (α := ℝ) (m := X) (n := m ^ 2)
    simpa using this
  calc ((((Finset.Icc 1 X).filter (fun n => Hit w a0 n m)).card : ℕ) : ℝ)
      ≤ ((X / m ^ 2 * w m : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ((X / m ^ 2 : ℕ) : ℝ) * w m := by push_cast; ring
    _ ≤ (X : ℝ) / (m : ℝ) ^ 2 * w m := by gcongr
    _ = (w m : ℝ) * X / (m : ℝ) ^ 2 := by ring

/-! ### Analytic lemmas -/

lemma exists_tendsto_of_approx (f : ℕ → ℝ)
    (h : ∀ ε > 0, ∃ c : ℝ, ∀ᶠ X in atTop, |f X - c| ≤ ε) : ∃ δ, Tendsto f atTop (𝓝 δ) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨c, hc⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have h2 := hN N le_rfl
  rw [Real.dist_eq]
  calc |f n - f N| = |(f n - c) - (f N - c)| := by ring_nf
    _ ≤ |f n - c| + |f N - c| := abs_sub _ _
    _ ≤ ε / 3 + ε / 3 := add_le_add h1 h2
    _ < ε := by linarith

lemma hasNatDensity_of_periodic (S : Set ℕ) (L N0 : ℕ) (hL : 0 < L)
    (h : ∀ n, N0 ≤ n → (n + L ∈ S ↔ n ∈ S)) : ∃ δ, HasNatDensity S δ := by
  set c : ℕ → ℝ := fun X => (countUpTo S X : ℝ) with hc
  set p : ℝ := c (N0 + L) - c N0 with hp
  have step : ∀ j, c (N0 + j + L) = c (N0 + j) + p := by
    intro j
    induction j with
    | zero => simp [hp]
    | succ j ih =>
      have e1 : N0 + (j + 1) + L = (N0 + j + L) + 1 := by ring
      have e2 : N0 + (j + 1) = (N0 + j) + 1 := by ring
      rw [e1, e2, hc]
      simp only
      rw [countUpTo_succ, countUpTo_succ]
      have hmem : (N0 + j + L + 1 ∈ S ↔ N0 + j + 1 ∈ S) := by
        have := h (N0 + j + 1) (by omega)
        rwa [show N0 + j + 1 + L = N0 + j + L + 1 by ring] at this
      simp only [hc] at ih
      rw [ih]
      by_cases hm : N0 + j + 1 ∈ S
      · simp only [hm, hmem.2 hm, ite_true]; ring
      · have hm' : N0 + j + L + 1 ∉ S := fun h' => hm (hmem.1 h')
        simp only [hm, hm', ite_false]; ring
  set hfun : ℕ → ℝ := fun X => c X - p * X / L with hhf
  have hper : ∀ j, hfun (N0 + j + L) = hfun (N0 + j) := by
    intro j
    simp only [hhf]
    rw [step j]
    push_cast
    field_simp
    ring
  set B : ℝ := ∑ i ∈ Finset.range L, |hfun (N0 + i)| with hB
  have hbound : ∀ j, |hfun (N0 + j)| ≤ B := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < L
      · exact Finset.single_le_sum (f := fun i => |hfun (N0 + i)|)
          (fun i _ => abs_nonneg _) (Finset.mem_range.2 hj)
      · have : N0 + j = N0 + (j - L) + L := by omega
        rw [this, hper]
        exact ih _ (by omega)
  refine ⟨p / L, ?_⟩
  unfold HasNatDensity
  have hlim : Tendsto (fun X : ℕ => c X / X - p / L) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq, sub_zero]
    apply squeeze_zero' (g := fun X : ℕ => B / X) (Eventually.of_forall fun _ => abs_nonneg _)
    · filter_upwards [eventually_ge_atTop (N0 + 1)] with X hX
      have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
      have e : c X / X - p / L = hfun X / X := by
        simp only [hhf]; field_simp
      rw [e, abs_div, abs_of_pos hXpos]
      gcongr
      have := hbound (X - N0)
      rwa [show N0 + (X - N0) = X by omega] at this
    · exact tendsto_const_div_atTop_nhds_zero_nat B
  have := hlim.add_const (p / L)
  simp only [sub_add_cancel, zero_add] at this
  exact this


lemma hasNatDensity_unique {S : Set ℕ} {δ δ' : ℝ} (h : HasNatDensity S δ)
    (h' : HasNatDensity S δ') : δ = δ' := tendsto_nhds_unique h h'

lemma hasNatDensity_zero_of_bounded {S : Set ℕ} (C : ℕ) (h : ∀ X, countUpTo S X ≤ C) :
    HasNatDensity S 0 := by
  unfold HasNatDensity
  apply squeeze_zero (fun X => by positivity) (g := fun X : ℕ => (C : ℝ) / X)
  · intro X
    gcongr
    exact_mod_cast h X
  · exact tendsto_const_div_atTop_nhds_zero_nat _

/-! ### Finite cutoffs and the convergent case -/

/-- Positive integers with no hit at a base `2 ≤ m ≤ Y`. -/
def ExceptionsUpTo (w : ℕ → ℕ) (a0 Y : ℕ) : Set ℕ :=
  {n | 1 ≤ n ∧ ∀ m, 2 ≤ m → m ≤ Y → ¬ Hit w a0 n m}

lemma exceptions_subset (w : ℕ → ℕ) (a0 Y : ℕ) : Exceptions w a0 ⊆ ExceptionsUpTo w a0 Y :=
  fun _ hn => ⟨hn.1, fun m hm _ => hn.2 m hm⟩

lemma hit_iff_mod {w : ℕ → ℕ} {a0 n m : ℕ} (hm : 0 < m) (hw : w m ≤ m ^ 2)
    (hn : a0 * m ^ 2 ≤ n) : Hit w a0 n m ↔ n % m ^ 2 < w m :=
  ⟨hit_mod hw, hit_of_mod hm hn⟩

lemma exceptionsUpTo_hasDensity {w : ℕ → ℕ} (hw : ∀ m, 2 ≤ m → w m ≤ m ^ 2) (a0 Y : ℕ) :
    ∃ δ, HasNatDensity (ExceptionsUpTo w a0 Y) δ := by
  apply hasNatDensity_of_periodic _ ((Y.factorial) ^ 2) (a0 * Y ^ 2 + 1) (by positivity)
  intro n hn
  have key : ∀ m, 2 ≤ m → m ≤ Y →
      (Hit w a0 (n + Y.factorial ^ 2) m ↔ Hit w a0 n m) := by
    intro m hm2 hmY
    have hm0 : 0 < m := by omega
    have hm2Y : a0 * m ^ 2 ≤ a0 * Y ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmY 2)
    rw [hit_iff_mod hm0 (hw m hm2) (by omega), hit_iff_mod hm0 (hw m hm2) (by omega)]
    obtain ⟨k, hk⟩ := pow_dvd_pow_of_dvd (Nat.dvd_factorial hm0 hmY) 2
    rw [hk, Nat.add_mul_mod_self_left]
  simp only [ExceptionsUpTo, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, h⟩
    exact ⟨by omega, fun m hm hmY hhit => h m hm hmY ((key m hm hmY).2 hhit)⟩
  · rintro ⟨-, h⟩
    exact ⟨by omega, fun m hm hmY hhit => h m hm hmY ((key m hm hmY).1 hhit)⟩

/-- Tail `∑_{m > Y} w m / m ^ 2`. -/
def tail (w : ℕ → ℕ) (Y : ℕ) : ℝ := ∑' k, dens w (k + (Y + 1))

lemma tail_nonneg (w : ℕ → ℕ) (Y : ℕ) : 0 ≤ tail w Y :=
  tsum_nonneg (fun _ => dens_nonneg _ _)

lemma tendsto_tail (w : ℕ → ℕ) : Tendsto (tail w) atTop (𝓝 0) :=
  (tendsto_sum_nat_add (fun k => dens w k)).comp (tendsto_add_atTop_nat 1)

lemma sum_Ioc_le_tail {w : ℕ → ℕ} (hs : Summable (dens w)) (Y X : ℕ) :
    ∑ m ∈ Finset.Ioc Y X, dens w m ≤ tail w Y := by
  have hIoc : Finset.Ioc Y X = Finset.Ico (Y + 1) (X + 1) := by ext; simp only [mem_Ioc, mem_Ico]; omega
  rw [hIoc, Finset.sum_Ico_eq_sum_range]
  unfold tail
  have hs' : Summable (fun k => dens w (k + (Y + 1))) := (summable_nat_add_iff (Y + 1)).2 hs
  calc ∑ k ∈ range (X + 1 - (Y + 1)), dens w (Y + 1 + k)
      = ∑ k ∈ range (X + 1 - (Y + 1)), dens w (k + (Y + 1)) := by
        apply Finset.sum_congr rfl; intro k _; rw [add_comm]
    _ ≤ _ := hs'.sum_le_tsum _ (fun i _ => dens_nonneg _ _)

lemma countUpTo_cutoff_le {w : ℕ → ℕ} {a0 : ℕ} (ha0 : 1 ≤ a0) (hs : Summable (dens w))
    (Y X : ℕ) :
    (countUpTo (ExceptionsUpTo w a0 Y) X : ℝ) ≤ countUpTo (Exceptions w a0) X + X * tail w Y := by
  have hsub : (Icc 1 X).filter (· ∈ ExceptionsUpTo w a0 Y) ⊆
      (Icc 1 X).filter (· ∈ Exceptions w a0) ∪
        (Ioc Y X).biUnion (fun m => (Icc 1 X).filter (fun n => Hit w a0 n m)) := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨h1, hX⟩, -, hY⟩ := hn
    by_cases hE : n ∈ Exceptions w a0
    · exact mem_union_left _ (mem_filter.2 ⟨mem_Icc.2 ⟨h1, hX⟩, hE⟩)
    · apply mem_union_right
      simp only [Exceptions, Set.mem_ofPred_eq, not_and, not_forall, not_not] at hE
      obtain ⟨m, hm2, hhit⟩ := hE h1
      have hmY : Y < m := by
        by_contra hc; exact hY m hm2 (by omega) hhit
      have hmn := hit_le ha0 hhit
      have : m ≤ X := by nlinarith
      simp only [mem_biUnion, mem_Ioc, mem_filter, mem_Icc]
      exact ⟨m, ⟨hmY, this⟩, ⟨h1, hX⟩, hhit⟩
  have hc := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  unfold countUpTo
  calc ((filter (· ∈ ExceptionsUpTo w a0 Y) (Icc 1 X)).card : ℝ)
      ≤ ((filter (· ∈ Exceptions w a0) (Icc 1 X)).card : ℝ) +
          ∑ m ∈ Ioc Y X, (((Icc 1 X).filter (fun n => Hit w a0 n m)).card : ℝ) := by
        exact_mod_cast hc
    _ ≤ _ + ∑ m ∈ Ioc Y X, (X : ℝ) * dens w m := by
        gcongr with m hm
        have hm0 : 0 < m := by simp only [mem_Ioc] at hm; omega
        calc _ ≤ (w m : ℝ) * X / (m : ℝ) ^ 2 := count_hit_le w ha0 hm0 X
          _ = X * dens w m := by unfold dens; ring
    _ ≤ _ := by
        rw [← mul_sum]
        gcongr
        exact sum_Ioc_le_tail hs Y X

theorem exists_density_of_summable {w : ℕ → ℕ} {a0 : ℕ} (hw : ∀ m, 2 ≤ m → w m ≤ m ^ 2)
    (ha0 : 1 ≤ a0) (hs : Summable (dens w)) : ∃ δ, HasNatDensity (Exceptions w a0) δ := by
  apply exists_tendsto_of_approx
  intro ε hε
  obtain ⟨Y, hY⟩ := eventually_atTop.1
    ((tendsto_order.1 (tendsto_tail w)).2 (ε / 2) (by positivity))
  obtain ⟨δY, hδY⟩ := exceptionsUpTo_hasDensity hw a0 Y
  refine ⟨δY, ?_⟩
  have h1 := (Metric.tendsto_nhds.1 hδY) (ε / 2) (by positivity)
  filter_upwards [h1, eventually_ge_atTop 1] with X hX hX1
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
  have hle1 : (countUpTo (Exceptions w a0) X : ℝ) ≤ countUpTo (ExceptionsUpTo w a0 Y) X := by
    exact_mod_cast countUpTo_mono (exceptions_subset w a0 Y) X
  have hle2 := countUpTo_cutoff_le ha0 hs Y X
  have htY := hY Y le_rfl
  rw [Real.dist_eq, abs_sub_lt_iff] at hX
  have a1 : (countUpTo (Exceptions w a0) X : ℝ) / X ≤ countUpTo (ExceptionsUpTo w a0 Y) X / X :=
    div_le_div_of_nonneg_right hle1 hXpos.le
  have a2 : (countUpTo (ExceptionsUpTo w a0 Y) X : ℝ) / X ≤
      countUpTo (Exceptions w a0) X / X + tail w Y := by
    rw [div_le_iff₀ hXpos, add_mul, div_mul_cancel₀ _ hXpos.ne']
    linarith
  rw [abs_le]
  constructor <;> linarith

/-! ### Positivity in the convergent proper case -/

lemma nat_div_ge (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b - 1 ≤ ((a / b : ℕ) : ℝ) := by
  have h := Nat.div_add_mod a b
  have hlt := Nat.mod_lt a hb
  have e : (a : ℝ) = b * ((a / b : ℕ) : ℝ) + ((a % b : ℕ) : ℝ) := by exact_mod_cast h.symm
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hlt' : ((a % b : ℕ) : ℝ) < b := by exact_mod_cast hlt
  rw [div_sub_one hbpos.ne', div_le_iff₀ hbpos]
  nlinarith

lemma count_dvd_succ_ge (L X : ℕ) (hL : 2 ≤ L) :
    (X + 1) / L ≤ ((Icc 1 X).filter (fun n => L ∣ n + 1)).card := by
  have := card_le_card_of_injOn (s := range ((X + 1) / L))
    (t := (Icc 1 X).filter (fun n => L ∣ n + 1)) (fun j => j * L + (L - 1)) ?_ ?_
  · simpa using this
  · intro j hj
    simp only [coe_range, Set.mem_Iio] at hj
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq]
    have h1 : (j + 1) * L ≤ X + 1 :=
      (Nat.le_div_iff_mul_le (by omega)).1 (show j + 1 ≤ (X + 1) / L by omega)
    have h2 : (j + 1) * L = j * L + L := by ring
    refine ⟨⟨by omega, by omega⟩, ⟨j + 1, ?_⟩⟩
    rw [Nat.add_assoc, Nat.sub_add_cancel (by omega)]
    ring
  · intro j _ j' _ h
    simp only at h
    have : j * L = j' * L := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) this

lemma count_dvd_hit_le (w : ℕ → ℕ) (a0 : ℕ) {L m : ℕ} (X : ℕ) (hL : 0 < L) (hm : 0 < m)
    (hw : w m ≤ m ^ 2) :
    (((Icc 1 X).filter (fun n => L ∣ n + 1 ∧ Hit w a0 n m)).card : ℝ) ≤
      dens w m * X / L + w m := by
  set D := Nat.gcd (m ^ 2) L with hD
  set Q := Nat.lcm (m ^ 2) L with hQ
  have hDpos : 0 < D := Nat.gcd_pos_of_pos_right _ hL
  have hQpos : 0 < Q := Nat.lcm_pos (by positivity) hL
  have hDQ : D * Q = m ^ 2 * L := Nat.gcd_mul_lcm _ _
  set B := (range (w m)).filter (fun b => D ∣ b + 1) with hB
  have hsub : (Icc 1 X).filter (fun n => L ∣ n + 1 ∧ Hit w a0 n m) ⊆
      B.biUnion (fun b => (Icc 1 X).filter (fun n => L ∣ n + 1 ∧ n % m ^ 2 = b)) := by
    intro n hn
    simp only [mem_filter] at hn
    obtain ⟨hnI, hLn, hhit⟩ := hn
    have hb := hit_mod hw hhit
    simp only [mem_biUnion, mem_filter, mem_range, hB]
    refine ⟨n % m ^ 2, ⟨hb, ?_⟩, hnI, hLn, rfl⟩
    have h1 : D ∣ n + 1 := (Nat.gcd_dvd_right _ _).trans hLn
    have h2 : D ∣ m ^ 2 * (n / m ^ 2) := (Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _)
    have h3 : n + 1 = m ^ 2 * (n / m ^ 2) + (n % m ^ 2 + 1) := by
      have := Nat.div_add_mod n (m ^ 2); omega
    rw [h3] at h1
    exact (Nat.dvd_add_right h2).1 h1
  have hB_card : B.card ≤ w m / D := by
    have := card_le_card_of_injOn (s := B) (t := Icc 1 (w m / D)) (fun b => (b + 1) / D) ?_ ?_
    · simpa using this
    · intro b hb
      simp only [hB, coe_filter, mem_range, Set.mem_ofPred_eq] at hb
      simp only [coe_Icc, Set.mem_Icc]
      obtain ⟨hbw, k, hk⟩ := hb
      constructor
      · rw [hk, Nat.mul_div_cancel_left _ hDpos]
        rcases k with _ | k
        · simp at hk
        · omega
      · exact Nat.div_le_div_right (by omega)
    · intro b hb b' hb' h
      simp only [hB, coe_filter, mem_range, Set.mem_ofPred_eq] at hb hb'
      have e1 := Nat.div_mul_cancel hb.2
      have e2 := Nat.div_mul_cancel hb'.2
      simp only at h
      have : b + 1 = b' + 1 := by rw [← e1, ← e2, h]
      omega
  have hfiber : ∀ b ∈ B,
      ((Icc 1 X).filter (fun n => L ∣ n + 1 ∧ n % m ^ 2 = b)).card ≤ X / Q + 1 := by
    intro b _
    apply card_le_of_modEq
    · intro n hn
      simp only [mem_filter, mem_Icc] at hn
      simp only [mem_range]
      omega
    · intro x hx y hy
      simp only [mem_filter] at hx hy
      have hxy1 : x ≡ y [MOD L] := by
        have : x + 1 ≡ y + 1 [MOD L] :=
          (Nat.modEq_zero_iff_dvd.2 hx.2.1).trans (Nat.modEq_zero_iff_dvd.2 hy.2.1).symm
        exact Nat.ModEq.add_right_cancel' 1 this
      have hxy2 : x ≡ y [MOD m ^ 2] := by
        show x % m ^ 2 = y % m ^ 2
        rw [hx.2.2, hy.2.2]
      exact Nat.mod_lcm hxy2 hxy1
  have hcard := (card_le_card hsub).trans card_biUnion_le
  have hcard2 : ((Icc 1 X).filter (fun n => L ∣ n + 1 ∧ Hit w a0 n m)).card ≤
      (w m / D) * (X / Q + 1) := by
    calc _ ≤ _ := hcard
      _ ≤ ∑ _b ∈ B, (X / Q + 1) := Finset.sum_le_sum hfiber
      _ = B.card * (X / Q + 1) := by simp
      _ ≤ (w m / D) * (X / Q + 1) := Nat.mul_le_mul_right _ hB_card
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hDpos
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hmr : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hDQr : (D : ℝ) * Q = (m : ℝ) ^ 2 * L := by exact_mod_cast hDQ
  have c1 : ((w m / D : ℕ) : ℝ) ≤ (w m : ℝ) / D := Nat.cast_div_le
  have c2 : ((X / Q : ℕ) : ℝ) ≤ (X : ℝ) / Q := Nat.cast_div_le
  calc (((Icc 1 X).filter (fun n => L ∣ n + 1 ∧ Hit w a0 n m)).card : ℝ)
      ≤ (((w m / D) * (X / Q + 1) : ℕ) : ℝ) := by exact_mod_cast hcard2
    _ = ((w m / D : ℕ) : ℝ) * (((X / Q : ℕ) : ℝ) + 1) := by push_cast; ring
    _ ≤ ((w m : ℝ) / D) * ((X : ℝ) / Q + 1) := by gcongr
    _ = (w m : ℝ) * X / (D * Q) + (w m : ℝ) / D := by field_simp
    _ ≤ dens w m * X / L + w m := by
        rw [hDQr]
        unfold dens
        have : (w m : ℝ) / D ≤ w m := div_le_self (by positivity) hDr
        have e : (w m : ℝ) * X / ((m : ℝ) ^ 2 * L) = (w m : ℝ) / (m : ℝ) ^ 2 * X / L := by
          field_simp
        linarith


theorem density_pos_of_summable {w : ℕ → ℕ} {a0 : ℕ} (hw : ∀ m, 2 ≤ m → w m ≤ m ^ 2)
    (ha0 : 1 ≤ a0) (hs : Summable (dens w)) (hproper : ∀ m, 2 ≤ m → w m < m ^ 2) {δ : ℝ}
    (hδ : HasNatDensity (Exceptions w a0) δ) : 0 < δ := by
  obtain ⟨Y0, hY0⟩ := eventually_atTop.1
    ((tendsto_order.1 (tendsto_tail w)).2 (1 / 2) (by norm_num))
  set Y := max Y0 2 with hYdef
  have hY2 : 2 ≤ Y := le_max_right _ _
  set L := (Y.factorial) ^ 2 with hLdef
  have hfac : 2 ≤ Y.factorial := le_trans hY2 (Nat.self_le_factorial Y)
  have hL2 : 2 ≤ L := by
    have : Y.factorial ≤ Y.factorial ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  obtain ⟨Y1, hY1⟩ := eventually_atTop.1
    ((tendsto_order.1 (tendsto_tail w)).2 (1 / (4 * L)) (by positivity))
  set Y' := max Y1 Y with hY'def
  have htY : tail w Y < 1 / 2 := hY0 Y (le_max_left _ _)
  have htY' : tail w Y' < 1 / (4 * L) := hY1 Y' (le_max_left _ _)
  set C : ℝ := ∑ m ∈ Ioc Y Y', (w m : ℝ) with hC
  -- lower bound for the finite cutoff `Y'`
  have key : ∀ X : ℕ, (X : ℝ) / L - 1 - ((X : ℝ) * tail w Y / L + C) ≤
      countUpTo (ExceptionsUpTo w a0 Y') X := by
    intro X
    have hsub : (Icc 1 X).filter (fun n => L ∣ n + 1) ⊆
        (Icc 1 X).filter (· ∈ ExceptionsUpTo w a0 Y') ∪
          (Ioc Y Y').biUnion (fun m => (Icc 1 X).filter (fun n => L ∣ n + 1 ∧ Hit w a0 n m)) := by
      intro n hn
      simp only [mem_filter, mem_Icc] at hn
      obtain ⟨⟨h1, hX⟩, hLn⟩ := hn
      by_cases hE : n ∈ ExceptionsUpTo w a0 Y'
      · exact mem_union_left _ (mem_filter.2 ⟨mem_Icc.2 ⟨h1, hX⟩, hE⟩)
      · apply mem_union_right
        simp only [ExceptionsUpTo, Set.mem_ofPred_eq, not_and, not_forall, not_not] at hE
        obtain ⟨m, hm2, hmY', hhit⟩ := hE h1
        have hmY : Y < m := by
          by_contra hc
          have hmL : m ^ 2 ∣ L := pow_dvd_pow_of_dvd (Nat.dvd_factorial (by omega) (by omega)) 2
          obtain ⟨a, b, rfl, -, hb⟩ := hhit
          have hlt := hproper m hm2
          have h3 : m ^ 2 ∣ a * m ^ 2 + (b + 1) := by
            have := hmL.trans hLn; rwa [Nat.add_assoc] at this
          have h4 : m ^ 2 ∣ b + 1 := (Nat.dvd_add_right (dvd_mul_left _ _)).1 h3
          have := Nat.le_of_dvd (by omega) h4
          omega
        simp only [mem_biUnion, mem_Ioc, mem_filter, mem_Icc]
        exact ⟨m, ⟨hmY, hmY'⟩, ⟨h1, hX⟩, hLn, hhit⟩
    have hc := (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    have hP := count_dvd_succ_ge L X hL2
    have hP' : (X : ℝ) / L - 1 ≤ (((Icc 1 X).filter (fun n => L ∣ n + 1)).card : ℝ) := by
      have h1 := nat_div_ge (X + 1) L (by omega)
      have h2 : ((((X + 1) / L : ℕ)) : ℝ) ≤ (((Icc 1 X).filter (fun n => L ∣ n + 1)).card : ℝ) := by
        exact_mod_cast hP
      have h3 : (X : ℝ) / L ≤ ((X + 1 : ℕ) : ℝ) / L := by
        gcongr; exact_mod_cast Nat.le_succ X
      linarith
    have hsum : ∑ m ∈ Ioc Y Y',
        (((Icc 1 X).filter (fun n => L ∣ n + 1 ∧ Hit w a0 n m)).card : ℝ) ≤
        (X : ℝ) * tail w Y / L + C := by
      calc _ ≤ ∑ m ∈ Ioc Y Y', (dens w m * X / L + w m) := by
            apply Finset.sum_le_sum
            intro m hm
            simp only [mem_Ioc] at hm
            exact count_dvd_hit_le w a0 X (by omega) (by omega) (hw m (by omega))
        _ = (X : ℝ) * (∑ m ∈ Ioc Y Y', dens w m) / L + C := by
            have e : ∀ m, dens w m * X / L = ((X : ℝ) / L) * dens w m := by intro m; ring
            simp_rw [Finset.sum_add_distrib, e, ← Finset.mul_sum, hC]
            ring
        _ ≤ (X : ℝ) * tail w Y / L + C := by
            gcongr
            exact sum_Ioc_le_tail hs Y Y'
    unfold countUpTo
    have hc' : (((Icc 1 X).filter (fun n => L ∣ n + 1)).card : ℝ) ≤
        ((filter (· ∈ ExceptionsUpTo w a0 Y') (Icc 1 X)).card : ℝ) +
          ∑ m ∈ Ioc Y Y', (((Icc 1 X).filter (fun n => L ∣ n + 1 ∧ Hit w a0 n m)).card : ℝ) := by
      exact_mod_cast hc
    linarith
  -- pass to the limit
  have hlim : Tendsto (fun X : ℕ => (countUpTo (Exceptions w a0) X : ℝ) / X + (1 + C) / X)
      atTop (𝓝 (δ + 0)) := hδ.add (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [add_zero] at hlim
  have hlow : (1 : ℝ) / (4 * L) ≤ δ := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 1] with X hX1
    have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
    have k1 := key X
    have k2 := countUpTo_cutoff_le ha0 hs Y' X
    have htn := tail_nonneg w Y
    -- countUpTo E X ≥ X/L - 1 - X tail Y / L - C - X tail Y'
    have k3 : (X : ℝ) * (1 / (4 * L)) ≤ countUpTo (Exceptions w a0) X + (1 + C) := by
      have e1 : (X : ℝ) * tail w Y / L ≤ (X : ℝ) * (1 / 2) / L := by gcongr
      have e2 : (X : ℝ) * tail w Y' ≤ (X : ℝ) * (1 / (4 * L)) := by gcongr
      have e3 : (X : ℝ) * (1 / (4 * L)) = (X : ℝ) / L - (X : ℝ) * (1 / 2) / L -
          (X : ℝ) * (1 / (4 * L)) := by field_simp; ring
      linarith
    have : (countUpTo (Exceptions w a0) X : ℝ) / X + (1 + C) / X =
        ((countUpTo (Exceptions w a0) X : ℝ) + (1 + C)) / X := by ring
    rw [this, le_div_iff₀ hXpos]
    linarith
  have : (0 : ℝ) < 1 / (4 * L) := by positivity
  linarith

theorem density_zero_of_full {w : ℕ → ℕ} {a0 m0 : ℕ} (hm0 : 2 ≤ m0) (hfull : w m0 = m0 ^ 2) :
    HasNatDensity (Exceptions w a0) 0 := by
  apply hasNatDensity_zero_of_bounded (a0 * m0 ^ 2)
  intro X
  unfold countUpTo
  calc ((Icc 1 X).filter (· ∈ Exceptions w a0)).card ≤ (range (a0 * m0 ^ 2)).card := by
        apply card_le_card
        intro n hn
        rw [mem_filter] at hn
        simp only [mem_range]
        by_contra hc
        apply hn.2.2 m0 hm0
        apply hit_of_mod (by omega) (by omega)
        rw [hfull]
        exact Nat.mod_lt _ (by positivity)
    _ = a0 * m0 ^ 2 := card_range _


/-! ### The second-moment estimate: elementary inputs -/

/-- A hit whose quotient `a` has no square divisor `s ^ 2` with `s > R`. -/
def HitR (w : ℕ → ℕ) (a0 R n m : ℕ) : Prop :=
  ∃ a b, n = a * m ^ 2 + b ∧ a0 ≤ a ∧ b < w m ∧ ∀ s, R < s → ¬ s ^ 2 ∣ a

lemma HitR.hit {w : ℕ → ℕ} {a0 R n m : ℕ} (h : HitR w a0 R n m) : Hit w a0 n m := by
  obtain ⟨a, b, h1, h2, h3, -⟩ := h
  exact ⟨a, b, h1, h2, h3⟩

lemma cast_sub_ge (x y : ℕ) : (x : ℝ) - y ≤ ((x - y : ℕ) : ℝ) := by
  rcases le_total y x with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]
    have : (x : ℝ) ≤ y := by exact_mod_cast h
    simp only [Nat.cast_zero]; linarith

lemma sum_inv_sq_Ioc_le (K N : ℕ) :
    ∑ v ∈ Ioc K (K + N), (1 : ℝ) / (v : ℝ) ^ 2 ≤ 2 / ((K : ℝ) + 1) - 2 / ((K : ℝ) + N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show K + (N + 1) = (K + N) + 1 by ring, Finset.sum_Ioc_succ_top (by omega)]
    have key : (1 : ℝ) / (((K + N + 1 : ℕ)) : ℝ) ^ 2 ≤
        2 / ((K : ℝ) + N + 1) - 2 / ((K : ℝ) + ((N + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      have hx : (0 : ℝ) < K + N + 1 := by positivity
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma sum_inv_sq_tail_le {R : ℕ} (hR : 1 ≤ R) (X : ℕ) :
    ∑ s ∈ Icc (R + 1) X, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 2 / R := by
  have hsub : Icc (R + 1) X ⊆ Ioc R (R + X) := by
    intro s hs; simp only [mem_Icc, mem_Ioc] at hs ⊢; omega
  have h1 := sum_inv_sq_Ioc_le R X
  have h2 : ∑ s ∈ Icc (R + 1) X, (1 : ℝ) / (s : ℝ) ^ 2 ≤ ∑ s ∈ Ioc R (R + X), (1 : ℝ) / (s : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h3 : 2 / ((R : ℝ) + 1) ≤ 2 / R := by gcongr; linarith
  have h4 : 0 ≤ 2 / ((R : ℝ) + X + 1) := by positivity
  linarith

lemma sum_min_le (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (K N : ℕ) :
    ∑ v ∈ Icc 1 N, min a (c / (v : ℝ) ^ 2) ≤ K * a + 2 * c / ((K : ℝ) + 1) := by
  have hsplit : ∑ v ∈ Icc 1 N, min a (c / (v : ℝ) ^ 2) ≤
      ∑ v ∈ Icc 1 N, ((if v ≤ K then a else 0) + c * (if K < v then 1 / (v : ℝ) ^ 2 else 0)) := by
    apply Finset.sum_le_sum
    intro v _
    by_cases hv : v ≤ K
    · have : ¬ K < v := by omega
      simp only [hv, this, ite_true, ite_false, mul_zero, add_zero]
      exact min_le_left _ _
    · have : K < v := by omega
      simp only [hv, this, ite_true, ite_false, zero_add]
      rw [mul_one_div]
      exact min_le_right _ _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsplit
  have h1 : ∑ v ∈ Icc 1 N, (if v ≤ K then a else 0) ≤ K * a := by
    rw [← Finset.sum_filter]
    calc ∑ v ∈ (Icc 1 N).filter (· ≤ K), a = ((Icc 1 N).filter (· ≤ K)).card * a := by simp
      _ ≤ K * a := by
        gcongr
        have : (Icc 1 N).filter (· ≤ K) ⊆ Icc 1 K := by
          intro v hv; simp only [mem_filter, mem_Icc] at hv ⊢; omega
        have := card_le_card this
        simp only [Nat.card_Icc, add_tsub_cancel_right] at this
        exact_mod_cast this
  have h2 : ∑ v ∈ Icc 1 N, (if K < v then 1 / (v : ℝ) ^ 2 else 0) ≤ 2 / ((K : ℝ) + 1) := by
    rw [← Finset.sum_filter]
    have hsub : (Icc 1 N).filter (K < ·) ⊆ Ioc K (K + N) := by
      intro v hv; simp only [mem_filter, mem_Icc, mem_Ioc] at hv ⊢; omega
    have := sum_inv_sq_Ioc_le K N
    have h4 : 0 ≤ 2 / ((K : ℝ) + N + 1) := by positivity
    have h5 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun v : ℕ => (1 : ℝ) / (v : ℝ) ^ 2) (fun _ _ _ => by positivity)
    linarith
  have h3 : c * ∑ v ∈ Icc 1 N, (if K < v then 1 / (v : ℝ) ^ 2 else 0) ≤ c * (2 / ((K : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left h2 hc
  have h6 : c * (2 / ((K : ℝ) + 1)) = 2 * c / ((K : ℝ) + 1) := by ring
  linarith

/-- The hits lost by the square-divisor truncation. -/
lemma count_loss_le (w : ℕ → ℕ) {a0 R m : ℕ} (ha0 : 1 ≤ a0) (hm : 0 < m) (hR : 1 ≤ R) (X : ℕ) :
    (((Icc 1 X).filter (fun n => Hit w a0 n m ∧ ¬ HitR w a0 R n m)).card : ℝ) ≤
      2 * dens w m * X / R := by
  have hsub : (Icc 1 X).filter (fun n => Hit w a0 n m ∧ ¬ HitR w a0 R n m) ⊆
      (Icc (R + 1) X).biUnion (fun s => ((Icc 1 (X / (m ^ 2 * s ^ 2))) ×ˢ range (w m)).image
        (fun p : ℕ × ℕ => p.1 * (m ^ 2 * s ^ 2) + p.2)) := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨-, hnX⟩, ⟨a, b, rfl, ha, hb⟩, hnot⟩ := hn
    have : ∃ s, R < s ∧ s ^ 2 ∣ a := by
      by_contra hc
      push Not at hc
      exact hnot ⟨a, b, rfl, ha, hb, fun s hs hd => hc s hs hd⟩
    obtain ⟨s, hs, c, rfl⟩ := this
    have hc1 : 1 ≤ c := by
      rcases c with _ | c
      · simp at ha; omega
      · omega
    have hs1 : 1 ≤ s := by omega
    have hsX : s ≤ X := by
      have : s ≤ s ^ 2 := Nat.le_self_pow (by norm_num) s
      have : s ^ 2 ≤ s ^ 2 * c := Nat.le_mul_of_pos_right _ (by omega)
      have : s ^ 2 * c ≤ s ^ 2 * c * m ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    simp only [mem_biUnion, mem_Icc, mem_image, mem_product, mem_range, Prod.exists]
    refine ⟨s, ⟨by omega, hsX⟩, c, b, ⟨⟨hc1, ?_⟩, hb⟩, by ring⟩
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    have : c * (m ^ 2 * s ^ 2) = s ^ 2 * c * m ^ 2 := by ring
    omega
  have hcard := (card_le_card hsub).trans card_biUnion_le
  have hterm : ∀ s ∈ Icc (R + 1) X, ((((Icc 1 (X / (m ^ 2 * s ^ 2))) ×ˢ range (w m)).image
        (fun p : ℕ × ℕ => p.1 * (m ^ 2 * s ^ 2) + p.2)).card : ℝ) ≤
        (w m : ℝ) * X / (m : ℝ) ^ 2 * (1 / (s : ℝ) ^ 2) := by
    intro s hs
    have hs0 : 0 < s := by simp only [mem_Icc] at hs; omega
    have h1 := card_image_le (s := (Icc 1 (X / (m ^ 2 * s ^ 2))) ×ˢ range (w m))
      (f := fun p : ℕ × ℕ => p.1 * (m ^ 2 * s ^ 2) + p.2)
    rw [card_product] at h1
    simp only [Nat.card_Icc, add_tsub_cancel_right, card_range] at h1
    have h2 : ((X / (m ^ 2 * s ^ 2) : ℕ) : ℝ) ≤ (X : ℝ) / ((m : ℝ) ^ 2 * (s : ℝ) ^ 2) := by
      have := Nat.cast_div_le (α := ℝ) (m := X) (n := m ^ 2 * s ^ 2)
      simpa using this
    calc _ ≤ ((X / (m ^ 2 * s ^ 2) * w m : ℕ) : ℝ) := by exact_mod_cast h1
      _ = ((X / (m ^ 2 * s ^ 2) : ℕ) : ℝ) * w m := by push_cast; ring
      _ ≤ (X : ℝ) / ((m : ℝ) ^ 2 * (s : ℝ) ^ 2) * w m := by gcongr
      _ = _ := by field_simp
  calc (((Icc 1 X).filter (fun n => Hit w a0 n m ∧ ¬ HitR w a0 R n m)).card : ℝ)
      ≤ ∑ s ∈ Icc (R + 1) X, ((((Icc 1 (X / (m ^ 2 * s ^ 2))) ×ˢ range (w m)).image
        (fun p : ℕ × ℕ => p.1 * (m ^ 2 * s ^ 2) + p.2)).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ s ∈ Icc (R + 1) X, (w m : ℝ) * X / (m : ℝ) ^ 2 * (1 / (s : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (w m : ℝ) * X / (m : ℝ) ^ 2 * ∑ s ∈ Icc (R + 1) X, (1 / (s : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ (w m : ℝ) * X / (m : ℝ) ^ 2 * (2 / R) := by
        gcongr
        exact sum_inv_sq_tail_le hR X
    _ = 2 * dens w m * X / R := by unfold dens; ring

lemma count_hit_ge (w : ℕ → ℕ) {a0 m : ℕ} (ha0 : 1 ≤ a0) (hm : 0 < m) (hw : w m ≤ m ^ 2)
    (X : ℕ) :
    dens w m * X - (a0 + 2) * w m ≤ (((Icc 1 X).filter (fun n => Hit w a0 n m)).card : ℝ) := by
  set q := X / m ^ 2 with hq
  have hsub : ((Icc a0 (q - 1)) ×ˢ range (w m)).image (fun p : ℕ × ℕ => p.1 * m ^ 2 + p.2) ⊆
      (Icc 1 X).filter (fun n => Hit w a0 n m) := by
    intro n hn
    simp only [mem_image, mem_product, mem_Icc, mem_range, Prod.exists] at hn
    obtain ⟨a, b, ⟨⟨ha, haq⟩, hb⟩, rfl⟩ := hn
    have hq1 : a + 1 ≤ q := by omega
    have : (a + 1) * m ^ 2 ≤ X := (Nat.le_div_iff_mul_le (by positivity)).1 hq1
    have hm2 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨?_, ?_⟩, a, b, rfl, ha, hb⟩
    · nlinarith
    · nlinarith
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * m ^ 2 + p.2)
      (((Icc a0 (q - 1)) ×ˢ range (w m) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
    simp only [coe_product, coe_Icc, coe_range, Set.mem_prod, Set.mem_Icc, Set.mem_Iio] at hab hab'
    simp only at h
    have hm2 : 0 < m ^ 2 := by positivity
    have hb1 : b < m ^ 2 := lt_of_lt_of_le hab.2 hw
    have hb2 : b' < m ^ 2 := lt_of_lt_of_le hab'.2 hw
    have e1 : (a * m ^ 2 + b) / m ^ 2 = a := by
      rw [Nat.mul_comm, Nat.mul_add_div hm2, Nat.div_eq_of_lt hb1, add_zero]
    have e2 : (a' * m ^ 2 + b') % m ^ 2 = b' := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb2]
    have e3 : (a * m ^ 2 + b) % m ^ 2 = b := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb1]
    have e4 : (a' * m ^ 2 + b') / m ^ 2 = a' := by
      rw [Nat.mul_comm, Nat.mul_add_div hm2, Nat.div_eq_of_lt hb2, add_zero]
    rw [h] at e1 e3
    exact Prod.ext (e1.symm.trans e4) (e3.symm.trans e2)
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hinj, card_product, Nat.card_Icc, card_range] at hcard
  have hqr : (X : ℝ) / (m : ℝ) ^ 2 - 1 ≤ (q : ℝ) := by
    have := nat_div_ge X (m ^ 2) (by positivity)
    simpa [hq] using this
  have h1 : (q : ℝ) - 1 - a0 ≤ ((q - 1 + 1 - a0 : ℕ) : ℝ) := by
    have := cast_sub_ge (q - 1 + 1) a0
    have h2 := cast_sub_ge q 1
    have h3 : ((q - 1 + 1 : ℕ) : ℝ) = ((q - 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    push_cast at h2
    linarith
  have hcr : ((q - 1 + 1 - a0 : ℕ) : ℝ) * w m ≤
      (((Icc 1 X).filter (fun n => Hit w a0 n m)).card : ℝ) := by exact_mod_cast hcard
  have hw0 : (0 : ℝ) ≤ w m := by positivity
  have : dens w m * X - (a0 + 2) * w m ≤ ((q : ℝ) - 1 - a0) * w m := by
    unfold dens
    have e : (w m : ℝ) / (m : ℝ) ^ 2 * X = (X / (m : ℝ) ^ 2) * w m := by ring
    rw [e]
    nlinarith
  nlinarith


lemma count_pair_le_aux (w : ℕ → ℕ) (a0 : ℕ) {m l : ℕ} (hm : 0 < m) (hl : 0 < l)
    (hwm : w m ≤ m ^ 2) (hwl : w l ≤ l ^ 2) (X : ℕ) :
    (((Icc 1 X).filter (fun n => Hit w a0 n m ∧ Hit w a0 n l)).card : ℝ) ≤
      X * ((w m : ℝ) * w l + w m * ((Nat.gcd m l : ℕ) : ℝ) ^ 2) / ((m : ℝ) ^ 2 * (l : ℝ) ^ 2) +
        w m * (w l + 1) := by
  set G := Nat.gcd (m ^ 2) (l ^ 2) with hG
  have hGg : G = (Nat.gcd m l) ^ 2 := Nat.pow_gcd_pow
  set Q := Nat.lcm (m ^ 2) (l ^ 2) with hQ
  have hGpos : 0 < G := Nat.gcd_pos_of_pos_left _ (by positivity)
  have hQpos : 0 < Q := Nat.lcm_pos (by positivity) (by positivity)
  have hGQ : G * Q = m ^ 2 * l ^ 2 := Nat.gcd_mul_lcm _ _
  have hsub : (Icc 1 X).filter (fun n => Hit w a0 n m ∧ Hit w a0 n l) ⊆
      (range (w m)).biUnion (fun b => ((range (w l)).filter (fun b' => b' % G = b % G)).biUnion
        (fun b' => (Icc 1 X).filter (fun n => n % m ^ 2 = b ∧ n % l ^ 2 = b'))) := by
    intro n hn
    simp only [mem_filter] at hn
    obtain ⟨hnI, h1, h2⟩ := hn
    simp only [mem_biUnion, mem_filter, mem_range]
    refine ⟨n % m ^ 2, hit_mod hwm h1, n % l ^ 2, ⟨hit_mod hwl h2, ?_⟩, hnI, rfl, rfl⟩
    rw [Nat.mod_mod_of_dvd n (Nat.gcd_dvd_right _ _), Nat.mod_mod_of_dvd n (Nat.gcd_dvd_left _ _)]
  have hfiber : ∀ b b', ((Icc 1 X).filter (fun n => n % m ^ 2 = b ∧ n % l ^ 2 = b')).card ≤
      X / Q + 1 := by
    intro b b'
    apply card_le_of_modEq
    · intro n hn
      simp only [mem_filter, mem_Icc] at hn
      simp only [mem_range]
      omega
    · intro x hx y hy
      simp only [mem_filter] at hx hy
      have h1 : x ≡ y [MOD m ^ 2] := by
        show x % m ^ 2 = y % m ^ 2; rw [hx.2.1, hy.2.1]
      have h2 : x ≡ y [MOD l ^ 2] := by
        show x % l ^ 2 = y % l ^ 2; rw [hx.2.2, hy.2.2]
      exact Nat.mod_lcm h1 h2
  have hB : ∀ b, ((range (w l)).filter (fun b' => b' % G = b % G)).card ≤ w l / G + 1 := by
    intro b
    apply card_le_of_modEq
    · intro x hx
      simp only [mem_filter, mem_range] at hx ⊢
      omega
    · intro x hx y hy
      simp only [mem_filter] at hx hy
      rw [hx.2, hy.2]
  have hcard : ((Icc 1 X).filter (fun n => Hit w a0 n m ∧ Hit w a0 n l)).card ≤
      w m * ((w l / G + 1) * (X / Q + 1)) := by
    calc _ ≤ _ := card_le_card hsub
      _ ≤ ∑ b ∈ range (w m), (((range (w l)).filter (fun b' => b' % G = b % G)).biUnion
            (fun b' => (Icc 1 X).filter (fun n => n % m ^ 2 = b ∧ n % l ^ 2 = b'))).card :=
          card_biUnion_le
      _ ≤ ∑ b ∈ range (w m), ∑ b' ∈ (range (w l)).filter (fun b' => b' % G = b % G),
            ((Icc 1 X).filter (fun n => n % m ^ 2 = b ∧ n % l ^ 2 = b')).card :=
          Finset.sum_le_sum (fun b _ => card_biUnion_le)
      _ ≤ ∑ b ∈ range (w m), ∑ b' ∈ (range (w l)).filter (fun b' => b' % G = b % G),
            (X / Q + 1) :=
          Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun b' _ => hfiber b b'))
      _ ≤ ∑ b ∈ range (w m), (w l / G + 1) * (X / Q + 1) := by
          apply Finset.sum_le_sum
          intro b _
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (hB b)
      _ = w m * ((w l / G + 1) * (X / Q + 1)) := by simp
  have hGr : (1 : ℝ) ≤ G := by exact_mod_cast hGpos
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hmr : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hlr : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  have hGQr : (G : ℝ) * Q = (m : ℝ) ^ 2 * (l : ℝ) ^ 2 := by exact_mod_cast hGQ
  have hGgr : (G : ℝ) = ((Nat.gcd m l : ℕ) : ℝ) ^ 2 := by exact_mod_cast hGg
  have c1 : ((w l / G : ℕ) : ℝ) ≤ (w l : ℝ) / G := Nat.cast_div_le
  have c2 : ((X / Q : ℕ) : ℝ) ≤ (X : ℝ) / Q := Nat.cast_div_le
  have hwl0 : (0 : ℝ) ≤ w l := by positivity
  have c3 : (w l : ℝ) / G ≤ w l := div_le_self hwl0 hGr
  calc (((Icc 1 X).filter (fun n => Hit w a0 n m ∧ Hit w a0 n l)).card : ℝ)
      ≤ ((w m * ((w l / G + 1) * (X / Q + 1)) : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (w m : ℝ) * ((((w l / G : ℕ) : ℝ) + 1) * (((X / Q : ℕ) : ℝ) + 1)) := by push_cast; ring
    _ ≤ (w m : ℝ) * (((w l : ℝ) / G + 1) * ((X : ℝ) / Q + 1)) := by gcongr
    _ = X * ((w m : ℝ) * w l + w m * G) / ((m : ℝ) ^ 2 * (l : ℝ) ^ 2) +
          (w m : ℝ) * ((w l : ℝ) / G + 1) := by
        rw [← hGQr]; field_simp
    _ ≤ X * ((w m : ℝ) * w l + w m * ((Nat.gcd m l : ℕ) : ℝ) ^ 2) /
          ((m : ℝ) ^ 2 * (l : ℝ) ^ 2) + w m * (w l + 1) := by
        rw [← hGgr]; gcongr

/-- The pair error term `min(w m, w l) * gcd(m,l)^2 / (m^2 l^2)`. -/
def pairErr (w : ℕ → ℕ) (m l : ℕ) : ℝ :=
  ((min (w m) (w l) : ℕ) : ℝ) * ((Nat.gcd m l : ℕ) : ℝ) ^ 2 / ((m : ℝ) ^ 2 * (l : ℝ) ^ 2)

lemma count_pair_le (w : ℕ → ℕ) (a0 : ℕ) {m l : ℕ} (hm : 0 < m) (hl : 0 < l)
    (hwm : w m ≤ m ^ 2) (hwl : w l ≤ l ^ 2) (X : ℕ) :
    (((Icc 1 X).filter (fun n => Hit w a0 n m ∧ Hit w a0 n l)).card : ℝ) ≤
      X * (dens w m * dens w l + pairErr w m l) + (w m + 1) * (w l + 1) := by
  have hmr : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hlr : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  have hwm0 : (0 : ℝ) ≤ w m := by positivity
  have hwl0 : (0 : ℝ) ≤ w l := by positivity
  rcases le_total (w m) (w l) with h | h
  · have h1 := count_pair_le_aux w a0 hm hl hwm hwl X
    have e : X * (dens w m * dens w l + pairErr w m l) =
        X * ((w m : ℝ) * w l + w m * ((Nat.gcd m l : ℕ) : ℝ) ^ 2) / ((m : ℝ) ^ 2 * (l : ℝ) ^ 2) := by
      unfold dens pairErr; rw [min_eq_left h]; field_simp
    rw [e]
    nlinarith
  · have h1 := count_pair_le_aux w a0 hl hm hwl hwm X
    have hf : (Icc 1 X).filter (fun n => Hit w a0 n m ∧ Hit w a0 n l) =
        (Icc 1 X).filter (fun n => Hit w a0 n l ∧ Hit w a0 n m) :=
      Finset.filter_congr (fun n _ => and_comm)
    rw [hf]
    have e : X * (dens w m * dens w l + pairErr w m l) =
        X * ((w l : ℝ) * w m + w l * ((Nat.gcd l m : ℕ) : ℝ) ^ 2) / ((l : ℝ) ^ 2 * (m : ℝ) ^ 2) := by
      unfold dens pairErr; rw [min_eq_right h, Nat.gcd_comm]; field_simp
    rw [e]
    nlinarith

/-- Two truncated hits forced to use the same offset have small reduced bases. -/
lemma hitR_pair_small {w : ℕ → ℕ} {a0 R n m l : ℕ} (hm : 0 < m)
    (hwm : w m ≤ (Nat.gcd m l) ^ 2) (hwl : w l ≤ (Nat.gcd m l) ^ 2)
    (h1 : HitR w a0 R n m) (h2 : HitR w a0 R n l) :
    m / Nat.gcd m l ≤ R ∧ l / Nat.gcd m l ≤ R := by
  set g := Nat.gcd m l with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  set u := m / g with hu
  set v := l / g with hv
  have hmu : m = g * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m l)).symm
  have hlv : l = g * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m l)).symm
  have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hgpos
  obtain ⟨a, b, hn, -, hb, ha⟩ := h1
  obtain ⟨a', b', hn', -, hb', ha'⟩ := h2
  have hbG : b < g ^ 2 := lt_of_lt_of_le hb hwm
  have hbG' : b' < g ^ 2 := lt_of_lt_of_le hb' hwl
  have e1 : n % g ^ 2 = b := by
    rw [hn, hmu, mul_pow, show a * (g ^ 2 * u ^ 2) = g ^ 2 * (a * u ^ 2) by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hbG]
  have e2 : n % g ^ 2 = b' := by
    rw [hn', hlv, mul_pow, show a' * (g ^ 2 * v ^ 2) = g ^ 2 * (a' * v ^ 2) by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hbG']
  have hbb : b = b' := e1.symm.trans e2
  subst hbb
  have e3 : a * m ^ 2 = a' * l ^ 2 := by omega
  rw [hmu, hlv, mul_pow, mul_pow] at e3
  have e4 : g ^ 2 * (a * u ^ 2) = g ^ 2 * (a' * v ^ 2) := by linarith [e3]
  have e5 : a * u ^ 2 = a' * v ^ 2 := Nat.eq_of_mul_eq_mul_left (by positivity) e4
  have hcop2 : Nat.Coprime (u ^ 2) (v ^ 2) := Nat.Coprime.pow 2 2 hcop
  constructor
  · by_contra hc
    push Not at hc
    apply ha' u hc
    have : u ^ 2 ∣ a' * v ^ 2 := ⟨a, by rw [← e5]; ring⟩
    exact hcop2.dvd_of_dvd_mul_right this
  · by_contra hc
    push Not at hc
    apply ha v hc
    have : v ^ 2 ∣ a * u ^ 2 := ⟨a', by rw [e5]; ring⟩
    exact hcop2.symm.dvd_of_dvd_mul_right this


/-- Error weight for pairs whose reduced bases are both at most `R`. -/
def c2 (w : ℕ → ℕ) (R m l : ℕ) : ℝ :=
  if m / Nat.gcd m l ≤ R ∧ l / Nat.gcd m l ≤ R then dens w m else 0

/-- Weight of pairs with `gcd(m,l)^2 ≥ t * max(w m, w l)`. -/
def c4 (w : ℕ → ℕ) (t : ℝ) (m l : ℕ) : ℝ :=
  if t * ((max (w m) (w l) : ℕ) : ℝ) ≤ ((Nat.gcd m l : ℕ) : ℝ) ^ 2 then dens w m * dens w l else 0

lemma c2_nonneg (w : ℕ → ℕ) (R m l : ℕ) : 0 ≤ c2 w R m l := by
  unfold c2; split_ifs <;> simp [dens_nonneg]

lemma c4_nonneg (w : ℕ → ℕ) (t : ℝ) (m l : ℕ) : 0 ≤ c4 w t m l := by
  unfold c4; split_ifs
  · exact mul_nonneg (dens_nonneg _ _) (dens_nonneg _ _)
  · exact le_rfl

lemma pair_bound (w : ℕ → ℕ) (a0 R : ℕ) {m l : ℕ} {t : ℝ} (hm : 0 < m) (hl : 0 < l)
    (hwm : w m ≤ m ^ 2) (hwl : w l ≤ l ^ 2) (ht : 0 < t) (X : ℕ) :
    (((Icc 1 X).filter (fun n => HitR w a0 R n m ∧ HitR w a0 R n l)).card : ℝ) ≤
      X * (dens w m * dens w l + c2 w R m l + t * (dens w m * dens w l) + c4 w t m l) +
        (w m + 1) * (w l + 1) := by
  have hdd : 0 ≤ dens w m * dens w l := mul_nonneg (dens_nonneg _ _) (dens_nonneg _ _)
  have hc2 := c2_nonneg w R m l
  have hc4 := c4_nonneg w t m l
  have hX : (0 : ℝ) ≤ X := by positivity
  have hC : (0 : ℝ) ≤ (w m + 1) * (w l + 1) := by positivity
  have hsubR : (Icc 1 X).filter (fun n => HitR w a0 R n m ∧ HitR w a0 R n l) ⊆
      (Icc 1 X).filter (fun n => Hit w a0 n m ∧ Hit w a0 n l) :=
    by
      intro n hn
      simp only [mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.1.hit, hn.2.2.hit⟩
  have base : (((Icc 1 X).filter (fun n => HitR w a0 R n m ∧ HitR w a0 R n l)).card : ℝ) ≤
      X * (dens w m * dens w l + pairErr w m l) + (w m + 1) * (w l + 1) := by
    have := count_pair_le w a0 hm hl hwm hwl X
    have h2 : (((Icc 1 X).filter (fun n => HitR w a0 R n m ∧ HitR w a0 R n l)).card : ℝ) ≤
        (((Icc 1 X).filter (fun n => Hit w a0 n m ∧ Hit w a0 n l)).card : ℝ) := by
      exact_mod_cast card_le_card hsubR
    linarith
  set g := Nat.gcd m l with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hgr : (0 : ℝ) < g := by exact_mod_cast hgpos
  have hmr : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hlr : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  have hmm : (min (w m) (w l) : ℕ) * (max (w m) (w l) : ℕ) = w m * w l := by
    rcases le_total (w m) (w l) with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, Nat.mul_comm]
  have hmmr : ((min (w m) (w l) : ℕ) : ℝ) * ((max (w m) (w l) : ℕ) : ℝ) = (w m : ℝ) * w l := by
    exact_mod_cast hmm
  have hmin0 : (0 : ℝ) ≤ ((min (w m) (w l) : ℕ) : ℝ) := by positivity
  have hdd_eq : dens w m * dens w l =
      ((min (w m) (w l) : ℕ) : ℝ) * ((max (w m) (w l) : ℕ) : ℝ) / ((m : ℝ) ^ 2 * (l : ℝ) ^ 2) := by
    unfold dens; rw [hmmr]; field_simp
  by_cases hA : m / g ≤ R ∧ l / g ≤ R
  · -- both reduced bases small
    have hc2v : c2 w R m l = dens w m := by unfold c2; simp only [← hg, hA, and_self, ite_true]
    have he : pairErr w m l ≤ dens w m := by
      unfold pairErr dens
      have hgl : (g : ℝ) ^ 2 ≤ (l : ℝ) ^ 2 := by
        have : g ≤ l := Nat.gcd_le_right (m := m) (n := l) hl
        have : (g : ℝ) ≤ l := by exact_mod_cast this
        nlinarith
      have hminw : ((min (w m) (w l) : ℕ) : ℝ) ≤ w m := by exact_mod_cast min_le_left _ _
      rw [div_le_div_iff₀ (by positivity) hmr]
      have : ((min (w m) (w l) : ℕ) : ℝ) * (g : ℝ) ^ 2 ≤ (w m : ℝ) * (l : ℝ) ^ 2 := by
        apply mul_le_mul hminw hgl (by positivity) (by positivity)
      nlinarith
    have htdd : 0 ≤ t * (dens w m * dens w l) := mul_nonneg ht.le hdd
    nlinarith
  · by_cases hB : w m ≤ g ^ 2 ∧ w l ≤ g ^ 2
    · -- forced common offset: no pair survives the truncation
      have hempty : (Icc 1 X).filter (fun n => HitR w a0 R n m ∧ HitR w a0 R n l) = ∅ := by
        apply Finset.filter_false_of_mem
        intro n _ hn
        exact hA (hitR_pair_small hm hB.1 hB.2 hn.1 hn.2)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      have htdd : 0 ≤ t * (dens w m * dens w l) := mul_nonneg ht.le hdd
      positivity
    · -- room for different offsets
      have hmax : (g : ℝ) ^ 2 < ((max (w m) (w l) : ℕ) : ℝ) := by
        have : g ^ 2 < max (w m) (w l) := by
          rcases le_total (w m) (w l) with h | h
          · rw [max_eq_right h]; by_contra hc; push Not at hc; exact hB ⟨h.trans hc, hc⟩
          · rw [max_eq_left h]; by_contra hc; push Not at hc; exact hB ⟨hc, h.trans hc⟩
        exact_mod_cast this
      have he : pairErr w m l ≤ t * (dens w m * dens w l) + c4 w t m l := by
        unfold c4
        split_ifs with hC4
        · -- `e ≤ d_m d_l`
          have : pairErr w m l ≤ dens w m * dens w l := by
            rw [hdd_eq]; unfold pairErr
            gcongr
          have htdd : 0 ≤ t * (dens w m * dens w l) := mul_nonneg ht.le hdd
          linarith
        · push Not at hC4
          have : pairErr w m l ≤ t * (dens w m * dens w l) := by
            rw [hdd_eq]; unfold pairErr
            rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
            nlinarith
          linarith
      nlinarith

lemma sum_c2_le (w : ℕ → ℕ) (I : Finset ℕ) (hI : ∀ m ∈ I, 2 ≤ m) (R : ℕ) :
    ∑ m ∈ I, ∑ l ∈ I, c2 w R m l ≤ (R : ℝ) ^ 2 * ∑ m ∈ I, dens w m := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hmI
  have hm : 0 < m := by have := hI m hmI; omega
  unfold c2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (I.filter (fun l => m / Nat.gcd m l ≤ R ∧ l / Nat.gcd m l ≤ R)).card ≤ R ^ 2 := by
    have := card_le_card_of_injOn (s := I.filter (fun l => m / Nat.gcd m l ≤ R ∧ l / Nat.gcd m l ≤ R))
      (t := Icc 1 R ×ˢ Icc 1 R) (fun l => (m / Nat.gcd m l, l / Nat.gcd m l)) ?_ ?_
    · simpa [sq] using this
    · intro l hl
      simp only [coe_filter, Set.mem_ofPred_eq] at hl
      have hl0 : 0 < l := by have := hI l hl.1; omega
      simp only [coe_product, coe_Icc, Set.mem_prod, Set.mem_Icc]
      refine ⟨⟨?_, hl.2.1⟩, ⟨?_, hl.2.2⟩⟩
      · exact Nat.div_pos (Nat.gcd_le_left l hm) (Nat.gcd_pos_of_pos_left _ hm)
      · exact Nat.div_pos ((Nat.gcd_le_right (m := m) (n := l) hl0)) (Nat.gcd_pos_of_pos_left _ hm)
    · intro l _ l' _ h
      simp only [Prod.mk.injEq] at h
      have hg : Nat.gcd m l = Nat.gcd m l' := by
        rw [← Nat.div_div_self (Nat.gcd_dvd_left m l) hm.ne',
          ← Nat.div_div_self (Nat.gcd_dvd_left m l') hm.ne', h.1]
      calc l = Nat.gcd m l * (l / Nat.gcd m l) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m l)).symm
        _ = Nat.gcd m l' * (l' / Nat.gcd m l') := by rw [h.2, hg]
        _ = l' := Nat.mul_div_cancel' (Nat.gcd_dvd_right m l')
  have : ((I.filter (fun l => m / Nat.gcd m l ≤ R ∧ l / Nat.gcd m l ≤ R)).card : ℝ) ≤ (R : ℝ) ^ 2 := by
    exact_mod_cast hcard
  have := dens_nonneg w m
  nlinarith


/-- Reduced-base facts used by the weight estimate. -/
lemma reduced_bound {w : ℕ → ℕ} {t : ℝ} {m l : ℕ} (hm : 0 < m) (hl : 0 < l)
    (hc : t * ((max (w m) (w l) : ℕ) : ℝ) ≤ ((Nat.gcd m l : ℕ) : ℝ) ^ 2) :
    dens w m * t * ((m / Nat.gcd m l : ℕ) : ℝ) ^ 2 ≤ 1 ∧
      dens w l * t * ((l / Nat.gcd m l : ℕ) : ℝ) ^ 2 ≤ 1 := by
  set g := Nat.gcd m l with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hgr : (0 : ℝ) < g := by exact_mod_cast hgpos
  have hmu : ((m / g : ℕ) : ℝ) * g = m := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left m l)
  have hlv : ((l / g : ℕ) : ℝ) * g = l := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right m l)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl
  have hwm : t * (w m : ℝ) ≤ (g : ℝ) ^ 2 := by
    have : (w m : ℝ) ≤ ((max (w m) (w l) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    rcases le_or_gt 0 t with ht | ht
    · nlinarith
    · have : (0 : ℝ) ≤ w m := by positivity
      nlinarith [sq_nonneg (g : ℝ)]
  have hwl : t * (w l : ℝ) ≤ (g : ℝ) ^ 2 := by
    have : (w l : ℝ) ≤ ((max (w m) (w l) : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    rcases le_or_gt 0 t with ht | ht
    · nlinarith
    · have : (0 : ℝ) ≤ w l := by positivity
      nlinarith [sq_nonneg (g : ℝ)]
  constructor
  · unfold dens
    rw [← hmu]
    have hu : (0 : ℝ) < ((m / g : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos (m / g) with h | h
      · rw [h] at hmu; simp at hmu; linarith
      · exact_mod_cast h
    rw [show (w m : ℝ) / (((m / g : ℕ) : ℝ) * g) ^ 2 * t * ((m / g : ℕ) : ℝ) ^ 2 =
      t * (w m : ℝ) / (g : ℝ) ^ 2 by field_simp]
    rw [div_le_one (by positivity)]
    exact hwm
  · unfold dens
    rw [← hlv]
    have hv : (0 : ℝ) < ((l / g : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos (l / g) with h | h
      · rw [h] at hlv; simp at hlv; linarith
      · exact_mod_cast h
    rw [show (w l : ℝ) / (((l / g : ℕ) : ℝ) * g) ^ 2 * t * ((l / g : ℕ) : ℝ) ^ 2 =
      t * (w l : ℝ) / (g : ℝ) ^ 2 by field_simp]
    rw [div_le_one (by positivity)]
    exact hwl

lemma weight_inner (w : ℕ → ℕ) (I : Finset ℕ) (hI : ∀ m ∈ I, 2 ≤ m) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (hm : 0 < m) :
    ∑ l ∈ I, (if t * ((max (w m) (w l) : ℕ) : ℝ) ≤ ((Nat.gcd m l : ℕ) : ℝ) ^ 2 ∧
      dens w l ≤ dens w m then dens w l else 0) ≤ 3 / t := by
  rw [← Finset.sum_filter]
  set T := I.filter (fun l => t * ((max (w m) (w l) : ℕ) : ℝ) ≤ ((Nat.gcd m l : ℕ) : ℝ) ^ 2 ∧
      dens w l ≤ dens w m) with hT
  set φ : ℕ → ℕ × ℕ := fun l => (m / Nat.gcd m l, l / Nat.gcd m l) with hφ
  set V := I.sup id with hV
  set K := T.sup (fun l => m / Nat.gcd m l) with hK
  set h : ℕ × ℕ → ℝ := fun p => min (dens w m) ((1 / t) / ((p.2 : ℕ) : ℝ) ^ 2) with hh
  have hmemT : ∀ l ∈ T, l ∈ I ∧ t * ((max (w m) (w l) : ℕ) : ℝ) ≤ ((Nat.gcd m l : ℕ) : ℝ) ^ 2 ∧
      dens w l ≤ dens w m := fun l hl => by simpa [hT] using hl
  have hpt : ∀ l ∈ T, dens w l ≤ h (φ l) := by
    intro l hl
    obtain ⟨hlI, hc, hd⟩ := hmemT l hl
    have hl0 : 0 < l := by have := hI l hlI; omega
    have hb := (reduced_bound hm hl0 hc).2
    simp only [hh, hφ]
    apply le_min hd
    have hv : (0 : ℝ) < ((l / Nat.gcd m l : ℕ) : ℝ) := by
      have : 0 < l / Nat.gcd m l :=
        Nat.div_pos (Nat.gcd_le_right (m := m) (n := l) hl0) (Nat.gcd_pos_of_pos_left _ hm)
      exact_mod_cast this
    rw [div_div, le_div_iff₀ (by positivity)]
    linarith
  have hinj : Set.InjOn φ (T : Set ℕ) := by
    intro l _ l' _ hll
    simp only [hφ, Prod.mk.injEq] at hll
    have hg : Nat.gcd m l = Nat.gcd m l' := by
      rw [← Nat.div_div_self (Nat.gcd_dvd_left m l) hm.ne',
        ← Nat.div_div_self (Nat.gcd_dvd_left m l') hm.ne', hll.1]
    calc l = Nat.gcd m l * (l / Nat.gcd m l) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m l)).symm
      _ = Nat.gcd m l' * (l' / Nat.gcd m l') := by rw [hll.2, hg]
      _ = l' := Nat.mul_div_cancel' (Nat.gcd_dvd_right m l')
  have himage : T.image φ ⊆ Icc 1 K ×ˢ Icc 1 V := by
    intro p hp
    simp only [mem_image] at hp
    obtain ⟨l, hl, rfl⟩ := hp
    obtain ⟨hlI, -, -⟩ := hmemT l hl
    have hl0 : 0 < l := by have := hI l hlI; omega
    simp only [hφ, mem_product, mem_Icc]
    refine ⟨⟨Nat.div_pos (Nat.gcd_le_left l hm) (Nat.gcd_pos_of_pos_left _ hm), ?_⟩,
      ⟨Nat.div_pos (Nat.gcd_le_right (m := m) (n := l) hl0) (Nat.gcd_pos_of_pos_left _ hm), ?_⟩⟩
    · exact Finset.le_sup (f := fun l => m / Nat.gcd m l) hl
    · exact (Nat.div_le_self _ _).trans (Finset.le_sup (f := id) hlI)
  have hh0 : ∀ p, 0 ≤ h p := fun p => le_min (dens_nonneg _ _) (by positivity)
  have hK2 : (K : ℝ) ^ 2 * dens w m ≤ 1 / t := by
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · have : K = 0 := by rw [hK, hTe, Finset.sup_empty]; rfl
      rw [this]
      have h1t : (0 : ℝ) < 1 / t := by positivity
      simpa using h1t.le
    · obtain ⟨l, hl, hKl⟩ := Finset.exists_mem_eq_sup T hTne (fun l => m / Nat.gcd m l)
      obtain ⟨hlI, hc, -⟩ := hmemT l hl
      have hl0 : 0 < l := by have := hI l hlI; omega
      have hb := (reduced_bound hm hl0 hc).1
      rw [← hK] at hKl
      rw [hKl, le_div_iff₀ ht]
      linarith
  calc ∑ l ∈ T, dens w l ≤ ∑ l ∈ T, h (φ l) := Finset.sum_le_sum hpt
    _ = ∑ p ∈ T.image φ, h p := (Finset.sum_image hinj).symm
    _ ≤ ∑ p ∈ Icc 1 K ×ˢ Icc 1 V, h p :=
        Finset.sum_le_sum_of_subset_of_nonneg himage (fun p _ _ => hh0 p)
    _ = ∑ _u ∈ Icc 1 K, ∑ v ∈ Icc 1 V, min (dens w m) ((1 / t) / (v : ℝ) ^ 2) := by
        rw [Finset.sum_product]
    _ = K * ∑ v ∈ Icc 1 V, min (dens w m) ((1 / t) / (v : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, add_tsub_cancel_right]
    _ ≤ K * (K * dens w m + 2 * (1 / t) / ((K : ℝ) + 1)) := by
        gcongr
        exact sum_min_le _ _ (dens_nonneg _ _) (by positivity) K V
    _ = (K : ℝ) ^ 2 * dens w m + (2 / t) * ((K : ℝ) / ((K : ℝ) + 1)) := by
        field_simp
    _ ≤ 1 / t + (2 / t) * 1 := by
        gcongr
        rw [div_le_one (by positivity)]
        linarith
    _ = 3 / t := by ring

lemma sum_c4_le (w : ℕ → ℕ) (I : Finset ℕ) (hI : ∀ m ∈ I, 2 ≤ m) {t : ℝ} (ht : 0 < t) :
    ∑ m ∈ I, ∑ l ∈ I, c4 w t m l ≤ 6 * (∑ m ∈ I, dens w m) / t := by
  set c4' : ℕ → ℕ → ℝ := fun m l =>
    if t * ((max (w m) (w l) : ℕ) : ℝ) ≤ ((Nat.gcd m l : ℕ) : ℝ) ^ 2 ∧ dens w l ≤ dens w m then
      dens w m * dens w l else 0 with hc4'
  have hpt : ∀ m l, c4 w t m l ≤ c4' m l + c4' l m := by
    intro m l
    simp only [c4, hc4', max_comm (w l) (w m), Nat.gcd_comm l m]
    have h0 := mul_nonneg (dens_nonneg w m) (dens_nonneg w l)
    split_ifs with h1 h2 h3 h3 h2 h3 h3
    all_goals first
      | linarith [mul_comm (dens w m) (dens w l)]
      | (exfalso; rcases le_total (dens w l) (dens w m) with hd | hd
         · exact h2 ⟨h1, hd⟩
         · exact h3 ⟨h1, hd⟩)
  have hswap : ∑ m ∈ I, ∑ l ∈ I, c4' l m = ∑ m ∈ I, ∑ l ∈ I, c4' m l := Finset.sum_comm
  have hinner : ∀ m ∈ I, ∑ l ∈ I, c4' m l ≤ dens w m * (3 / t) := by
    intro m hmI
    have hm : 0 < m := by have := hI m hmI; omega
    have := weight_inner w I hI ht hm
    have e : ∑ l ∈ I, c4' m l = dens w m * ∑ l ∈ I, (if t * ((max (w m) (w l) : ℕ) : ℝ) ≤
        ((Nat.gcd m l : ℕ) : ℝ) ^ 2 ∧ dens w l ≤ dens w m then dens w l else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      simp only [hc4']
      split_ifs <;> simp
    rw [e]
    exact mul_le_mul_of_nonneg_left this (dens_nonneg _ _)
  calc ∑ m ∈ I, ∑ l ∈ I, c4 w t m l ≤ ∑ m ∈ I, ∑ l ∈ I, (c4' m l + c4' l m) :=
        Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun l _ => hpt m l))
    _ = 2 * ∑ m ∈ I, ∑ l ∈ I, c4' m l := by
        simp only [Finset.sum_add_distrib]; rw [hswap]; ring
    _ ≤ 2 * ∑ m ∈ I, dens w m * (3 / t) := by
        gcongr with m hm
        exact hinner m hm
    _ = 6 * (∑ m ∈ I, dens w m) / t := by
        rw [← Finset.sum_mul]; ring


/-! ### The second-moment estimate -/

/-- Indicator of a truncated hit at base `m`. -/
def zI (w : ℕ → ℕ) (a0 R m n : ℕ) : ℝ := if HitR w a0 R n m then 1 else 0

lemma sum_zI (w : ℕ → ℕ) (a0 R m X : ℕ) :
    ∑ n ∈ Icc 1 X, zI w a0 R m n = (((Icc 1 X).filter (fun n => HitR w a0 R n m)).card : ℝ) := by
  unfold zI; rw [Finset.sum_boole]

lemma sum_zI_mul (w : ℕ → ℕ) (a0 R m l X : ℕ) :
    ∑ n ∈ Icc 1 X, zI w a0 R m n * zI w a0 R l n =
      (((Icc 1 X).filter (fun n => HitR w a0 R n m ∧ HitR w a0 R n l)).card : ℝ) := by
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro n _
  unfold zI
  split_ifs <;> simp_all

theorem second_moment (w : ℕ → ℕ) {a0 : ℕ} (ha0 : 1 ≤ a0) (I : Finset ℕ)
    (hI : ∀ m ∈ I, 2 ≤ m) (hw : ∀ m ∈ I, w m ≤ m ^ 2) {R : ℕ} (hR : 1 ≤ R) {t : ℝ}
    (ht : 0 < t) :
    ∃ C : ℝ, ∀ X : ℕ,
      ∑ n ∈ Icc 1 X, (∑ m ∈ I, zI w a0 R m n - ∑ m ∈ I, dens w m) ^ 2 ≤
        X * ((∑ m ∈ I, dens w m) + (R : ℝ) ^ 2 * (∑ m ∈ I, dens w m) +
          t * (∑ m ∈ I, dens w m) ^ 2 + 6 * (∑ m ∈ I, dens w m) / t +
          4 * (∑ m ∈ I, dens w m) ^ 2 / R) + C := by
  set M := ∑ m ∈ I, dens w m with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun m _ => dens_nonneg w m)
  set W : ℝ := ∑ m ∈ I, (w m : ℝ) with hW
  set C1 : ℝ := ∑ m ∈ I, ∑ l ∈ I, ((w m : ℝ) + 1) * ((w l : ℝ) + 1) with hC1
  refine ⟨C1 + 2 * M * ((a0 + 2) * W), fun X => ?_⟩
  have hXr : (0 : ℝ) ≤ X := by positivity
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  set z := zI w a0 R with hz
  -- first moments
  have h1 : ∀ m ∈ I, ∑ n ∈ Icc 1 X, z m n ≤ dens w m * X := by
    intro m hmI
    have hm : 0 < m := by have := hI m hmI; omega
    rw [hz, sum_zI]
    have hsub : (Icc 1 X).filter (fun n => HitR w a0 R n m) ⊆
        (Icc 1 X).filter (fun n => Hit w a0 n m) := by
      intro n hn; simp only [mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.hit⟩
    have a := count_hit_le w ha0 hm X
    have b : (((Icc 1 X).filter (fun n => HitR w a0 R n m)).card : ℝ) ≤
        (((Icc 1 X).filter (fun n => Hit w a0 n m)).card : ℝ) := by exact_mod_cast card_le_card hsub
    have e : (w m : ℝ) * X / (m : ℝ) ^ 2 = dens w m * X := by unfold dens; ring
    linarith
  have h2 : ∀ m ∈ I, dens w m * X - (a0 + 2) * w m - 2 * dens w m * X / R ≤
      ∑ n ∈ Icc 1 X, z m n := by
    intro m hmI
    have hm : 0 < m := by have := hI m hmI; omega
    rw [hz, sum_zI]
    have hsub : (Icc 1 X).filter (fun n => Hit w a0 n m) ⊆
        (Icc 1 X).filter (fun n => HitR w a0 R n m) ∪
          (Icc 1 X).filter (fun n => Hit w a0 n m ∧ ¬ HitR w a0 R n m) := by
      intro n hn
      simp only [mem_filter, mem_union] at hn ⊢
      by_cases hr : HitR w a0 R n m
      · exact Or.inl ⟨hn.1, hr⟩
      · exact Or.inr ⟨hn.1, hn.2, hr⟩
    have a := count_hit_ge w ha0 hm (hw m hmI) X
    have b := count_loss_le w ha0 hm hR X (a0 := a0)
    have c : (((Icc 1 X).filter (fun n => Hit w a0 n m)).card : ℝ) ≤
        (((Icc 1 X).filter (fun n => HitR w a0 R n m)).card : ℝ) +
        (((Icc 1 X).filter (fun n => Hit w a0 n m ∧ ¬ HitR w a0 R n m)).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    linarith
  -- pair moments
  have h3 : ∀ m ∈ I, ∀ l ∈ I, ∑ n ∈ Icc 1 X, z m n * z l n ≤
      (if m = l then dens w m * X else 0) +
        X * (dens w m * dens w l + c2 w R m l + t * (dens w m * dens w l) + c4 w t m l) +
          ((w m : ℝ) + 1) * ((w l : ℝ) + 1) := by
    intro m hmI l hlI
    have hm : 0 < m := by have := hI m hmI; omega
    have hl : 0 < l := by have := hI l hlI; omega
    have hnn : 0 ≤ X * (dens w m * dens w l + c2 w R m l + t * (dens w m * dens w l) +
        c4 w t m l) := by
      have := c2_nonneg w R m l
      have := c4_nonneg w t m l
      have := mul_nonneg (dens_nonneg w m) (dens_nonneg w l)
      have := mul_nonneg ht.le (mul_nonneg (dens_nonneg w m) (dens_nonneg w l))
      positivity
    have hC : (0 : ℝ) ≤ ((w m : ℝ) + 1) * ((w l : ℝ) + 1) := by positivity
    by_cases hml : m = l
    · subst hml
      simp only [ite_true]
      have : ∑ n ∈ Icc 1 X, z m n * z m n = ∑ n ∈ Icc 1 X, z m n := by
        apply Finset.sum_congr rfl; intro n _; rw [hz]; unfold zI; split_ifs <;> simp
      rw [this]
      have := h1 m hmI
      linarith
    · simp only [hml, ite_false, zero_add]
      rw [hz, sum_zI_mul]
      exact pair_bound w a0 R hm hl (hw m hmI) (hw l hlI) ht X
  have hsq : ∑ n ∈ Icc 1 X, (∑ m ∈ I, z m n) ^ 2 =
      ∑ m ∈ I, ∑ l ∈ I, ∑ n ∈ Icc 1 X, z m n * z l n := by
    simp only [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m _
    rw [Finset.sum_comm]
  have hsqle : ∑ n ∈ Icc 1 X, (∑ m ∈ I, z m n) ^ 2 ≤
      X * M + X * (M ^ 2 + (R : ℝ) ^ 2 * M + t * M ^ 2 + 6 * M / t) + C1 := by
    rw [hsq]
    have hc2 := sum_c2_le w I hI R
    have hc4 := sum_c4_le w I hI ht
    have hdd : ∑ m ∈ I, ∑ l ∈ I, dens w m * dens w l = M ^ 2 := by
      rw [hM, sq, Finset.sum_mul_sum]
    calc ∑ m ∈ I, ∑ l ∈ I, ∑ n ∈ Icc 1 X, z m n * z l n
        ≤ ∑ m ∈ I, ∑ l ∈ I, ((if m = l then dens w m * X else 0) +
          X * (dens w m * dens w l + c2 w R m l + t * (dens w m * dens w l) + c4 w t m l) +
          ((w m : ℝ) + 1) * ((w l : ℝ) + 1)) :=
          Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun l hl => h3 m hm l hl))
      _ = X * M + X * (M ^ 2 + ∑ m ∈ I, ∑ l ∈ I, c2 w R m l + t * M ^ 2 +
            ∑ m ∈ I, ∑ l ∈ I, c4 w t m l) + C1 := by
          have e1 : ∑ m ∈ I, ∑ l ∈ I, (if m = l then dens w m * X else 0) = X * M := by
            rw [hM, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro m hm
            rw [Finset.sum_ite_eq]
            simp only [hm, ite_true]
            ring
          have ht' : ∑ m ∈ I, ∑ l ∈ I, t * (dens w m * dens w l) = t * M ^ 2 := by
            rw [← hdd, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m _; rw [Finset.mul_sum]
          have hB : (∑ m ∈ I, ∑ l ∈ I, (X : ℝ) * (dens w m * dens w l + c2 w R m l +
              t * (dens w m * dens w l) + c4 w t m l)) = X * (M ^ 2 +
              ∑ m ∈ I, ∑ l ∈ I, c2 w R m l + t * M ^ 2 + ∑ m ∈ I, ∑ l ∈ I, c4 w t m l) := by
            rw [← ht', ← hdd]
            simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
          have hsplit : ∑ m ∈ I, ∑ l ∈ I, ((if m = l then dens w m * X else 0) +
              X * (dens w m * dens w l + c2 w R m l + t * (dens w m * dens w l) + c4 w t m l) +
              ((w m : ℝ) + 1) * ((w l : ℝ) + 1)) =
              (∑ m ∈ I, ∑ l ∈ I, (if m = l then dens w m * X else 0)) +
              (∑ m ∈ I, ∑ l ∈ I, (X : ℝ) * (dens w m * dens w l + c2 w R m l +
                t * (dens w m * dens w l) + c4 w t m l)) + C1 := by
            rw [hC1]; simp only [Finset.sum_add_distrib]
          rw [hsplit, e1, hB]
      _ ≤ X * M + X * (M ^ 2 + (R : ℝ) ^ 2 * M + t * M ^ 2 + 6 * M / t) + C1 := by
          gcongr
  have hsum : X * M - (a0 + 2) * W - 2 * M * X / R ≤ ∑ n ∈ Icc 1 X, ∑ m ∈ I, z m n := by
    rw [Finset.sum_comm]
    calc X * M - (a0 + 2) * W - 2 * M * X / R =
        ∑ m ∈ I, (dens w m * X - (a0 + 2) * w m - 2 * dens w m * X / R) := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
          have p1 : ∑ m ∈ I, dens w m * X = X * M := by
            rw [hM, Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
          have p2 : ∑ m ∈ I, ((a0 : ℝ) + 2) * w m = (a0 + 2) * W := by
            rw [hW, Finset.mul_sum]
          have p3 : ∑ m ∈ I, 2 * dens w m * X / R = 2 * M * X / R := by
            rw [hM, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
          rw [p1, p2, p3]
      _ ≤ _ := Finset.sum_le_sum h2
  have hexp : ∑ n ∈ Icc 1 X, (∑ m ∈ I, z m n - M) ^ 2 =
      ∑ n ∈ Icc 1 X, (∑ m ∈ I, z m n) ^ 2 - 2 * M * ∑ n ∈ Icc 1 X, ∑ m ∈ I, z m n +
        X * M ^ 2 := by
    have e : ∀ n, (∑ m ∈ I, z m n - M) ^ 2 =
        (∑ m ∈ I, z m n) ^ 2 - 2 * M * (∑ m ∈ I, z m n) + M ^ 2 := fun n => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hexp]
  have hprod := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * M)
  have e4 : 2 * M * (2 * M * X / R) = X * (4 * M ^ 2 / R) := by ring
  nlinarith


/-! ### The divergent case -/

lemma hasNatDensity_zero_of_le {S : Set ℕ}
    (h : ∀ ε > 0, ∀ᶠ X in atTop, (countUpTo S X : ℝ) / X ≤ ε) : HasNatDensity S 0 := by
  unfold HasNatDensity
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Eventually.of_forall (fun X => lt_of_lt_of_le ha (by positivity))
  · intro a ha
    filter_upwards [h (a / 2) (by positivity)] with X hX
    linarith

lemma hasNatDensity_zero_mono {S T : Set ℕ} (hST : S ⊆ T) (hT : HasNatDensity T 0) :
    HasNatDensity S 0 := by
  unfold HasNatDensity at *
  apply squeeze_zero (fun X => by positivity) _ hT
  intro X
  gcongr
  exact_mod_cast countUpTo_mono hST X

/-- Positive integers with fewer than `k` distinct hitting bases. -/
def FewHits (w : ℕ → ℕ) (a0 k : ℕ) : Set ℕ :=
  {n | 1 ≤ n ∧ ¬ ∃ T : Finset ℕ, T.card = k ∧ ∀ m ∈ T, 2 ≤ m ∧ Hit w a0 n m}

theorem fewHits_density_zero {w : ℕ → ℕ} {a0 : ℕ} (hw : ∀ m, 2 ≤ m → w m ≤ m ^ 2)
    (ha0 : 1 ≤ a0) (hdiv : ¬ Summable (dens w)) (k : ℕ) :
    HasNatDensity (FewHits w a0 k) 0 := by
  apply hasNatDensity_zero_of_le
  intro ε hε
  set t : ℝ := ε / 40 with htdef
  have ht : 0 < t := by positivity
  set R : ℕ := ⌈160 / ε⌉₊ + 1 with hRdef
  have hR : 1 ≤ R := by omega
  have hRr : (160 / ε : ℝ) ≤ R := by
    have := Nat.le_ceil (160 / ε)
    rw [hRdef]; push_cast; linarith
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  set M0 : ℝ := 2 * k + 40 / ε + 40 * (R : ℝ) ^ 2 / ε + 240 / (t * ε) + 1 with hM0
  have hdiv' : ¬ Summable (fun j => dens w (j + 2)) := fun h => hdiv ((summable_nat_add_iff 2).1 h)
  have htend := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j => dens_nonneg w (j + 2))).1
    hdiv'
  obtain ⟨N, hN⟩ := (tendsto_atTop.1 htend M0).exists
  set I := Finset.Ico 2 (N + 2) with hIdef
  have hI : ∀ m ∈ I, 2 ≤ m := fun m hm => (Finset.mem_Ico.1 hm).1
  have hwI : ∀ m ∈ I, w m ≤ m ^ 2 := fun m hm => hw m (hI m hm)
  set M := ∑ m ∈ I, dens w m with hMdef
  have hMge : M0 ≤ M := by
    rw [hMdef, hIdef, Finset.sum_Ico_eq_sum_range, show N + 2 - 2 = N by omega]
    calc M0 ≤ ∑ j ∈ range N, dens w (j + 2) := hN
      _ = _ := by apply Finset.sum_congr rfl; intro j _; rw [add_comm]
  have hk : (2 * k : ℝ) ≤ M := by
    have : (0 : ℝ) ≤ 40 / ε := by positivity
    have : (0 : ℝ) ≤ 40 * (R : ℝ) ^ 2 / ε := by positivity
    have : (0 : ℝ) ≤ 240 / (t * ε) := by positivity
    linarith
  have hMpos : 0 < M := by
    have : (0 : ℝ) ≤ 40 / ε := by positivity
    have : (0 : ℝ) ≤ 40 * (R : ℝ) ^ 2 / ε := by positivity
    have : (0 : ℝ) ≤ 240 / (t * ε) := by positivity
    have : (0 : ℝ) ≤ 2 * k := by positivity
    linarith
  -- `Φ ≤ (ε / 8) M ^ 2`
  set Φ : ℝ := M + (R : ℝ) ^ 2 * M + t * M ^ 2 + 6 * M / t + 4 * M ^ 2 / R with hΦ
  have hΦle : Φ ≤ ε / 8 * M ^ 2 := by
    have a1 : M ≤ ε / 40 * M ^ 2 := by
      have : 40 / ε ≤ M := by
        have : (0 : ℝ) ≤ 40 * (R : ℝ) ^ 2 / ε := by positivity
        have : (0 : ℝ) ≤ 240 / (t * ε) := by positivity
        have : (0 : ℝ) ≤ 2 * k := by positivity
        linarith
      have h' : 40 ≤ M * ε := by rwa [div_le_iff₀ hε] at this
      nlinarith
    have a2 : (R : ℝ) ^ 2 * M ≤ ε / 40 * M ^ 2 := by
      have : 40 * (R : ℝ) ^ 2 / ε ≤ M := by
        have : (0 : ℝ) ≤ 40 / ε := by positivity
        have : (0 : ℝ) ≤ 240 / (t * ε) := by positivity
        have : (0 : ℝ) ≤ 2 * k := by positivity
        linarith
      have h' : 40 * (R : ℝ) ^ 2 ≤ M * ε := by rwa [div_le_iff₀ hε] at this
      nlinarith
    have a3 : t * M ^ 2 = ε / 40 * M ^ 2 := by rw [htdef]
    have a4 : 6 * M / t ≤ ε / 40 * M ^ 2 := by
      have : 240 / (t * ε) ≤ M := by
        have : (0 : ℝ) ≤ 40 / ε := by positivity
        have : (0 : ℝ) ≤ 40 * (R : ℝ) ^ 2 / ε := by positivity
        have : (0 : ℝ) ≤ 2 * k := by positivity
        linarith
      have h' : 240 ≤ M * (t * ε) := by rwa [div_le_iff₀ (by positivity)] at this
      rw [div_le_iff₀ ht]
      have e : ε / 40 * M ^ 2 * t = M * (M * (t * ε)) / 40 := by ring
      rw [e]
      nlinarith
    have a5 : 4 * M ^ 2 / R ≤ ε / 40 * M ^ 2 := by
      rw [div_le_iff₀ hRpos]
      have h' : 160 ≤ ε * R := by rwa [div_le_iff₀ hε, mul_comm] at hRr
      nlinarith [sq_nonneg M]
    rw [hΦ]
    linarith
  obtain ⟨C, hC⟩ := second_moment w ha0 I hI hwI hR ht
  have hlimC : Tendsto (fun X : ℕ => 4 * |C| / M ^ 2 / X) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hev := (tendsto_order.1 hlimC).2 (ε / 2) (by positivity)
  filter_upwards [hev, eventually_ge_atTop 1] with X hX hX1
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
  set F : ℕ → ℝ := fun n => ∑ m ∈ I, zI w a0 R m n with hF
  have hsubF : (Icc 1 X).filter (· ∈ FewHits w a0 k) ⊆ (Icc 1 X).filter (fun n => F n < k) := by
    intro n hn
    simp only [mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    by_contra hcon
    push Not at hcon
    have hFn : F n = ((I.filter (fun m => HitR w a0 R n m)).card : ℝ) := by
      simp only [hF, zI]; rw [Finset.sum_boole]
    rw [hFn] at hcon
    have hcard : k ≤ (I.filter (fun m => HitR w a0 R n m)).card := by exact_mod_cast hcon
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
    apply hn.2.2
    refine ⟨T, hTcard, fun m hm => ?_⟩
    have := hTsub hm
    simp only [mem_filter] at this
    exact ⟨hI m this.1, this.2.hit⟩
  have hcheb : (((Icc 1 X).filter (fun n => F n < k)).card : ℝ) * (M ^ 2 / 4) ≤ X * Φ + C := by
    calc (((Icc 1 X).filter (fun n => F n < k)).card : ℝ) * (M ^ 2 / 4)
        = ∑ n ∈ (Icc 1 X).filter (fun n => F n < k), M ^ 2 / 4 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ (Icc 1 X).filter (fun n => F n < k), (F n - M) ^ 2 := by
          apply Finset.sum_le_sum
          intro n hn
          simp only [mem_filter] at hn
          have h1 : M / 2 ≤ M - F n := by linarith [hn.2]
          have h2 : 0 ≤ M / 2 := by positivity
          nlinarith
      _ ≤ ∑ n ∈ Icc 1 X, (F n - M) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => sq_nonneg _)
      _ ≤ X * Φ + C := hC X
  have hcount : (countUpTo (FewHits w a0 k) X : ℝ) ≤
      (((Icc 1 X).filter (fun n => F n < k)).card : ℝ) := by
    unfold countUpTo; exact_mod_cast card_le_card hsubF
  have hM2 : 0 < M ^ 2 / 4 := by positivity
  have hcnt : (countUpTo (FewHits w a0 k) X : ℝ) ≤ (X * Φ + C) / (M ^ 2 / 4) := by
    rw [le_div_iff₀ hM2]; nlinarith
  rw [div_le_iff₀ hXpos]
  have hCabs : C ≤ |C| := le_abs_self C
  have hX' : 4 * |C| / M ^ 2 ≤ ε / 2 * X := by
    have := hX
    rw [div_lt_iff₀ hXpos] at this
    linarith
  calc (countUpTo (FewHits w a0 k) X : ℝ) ≤ (X * Φ + C) / (M ^ 2 / 4) := hcnt
    _ = 4 * Φ / M ^ 2 * X + 4 * C / M ^ 2 := by field_simp
    _ ≤ 4 * (ε / 8 * M ^ 2) / M ^ 2 * X + 4 * |C| / M ^ 2 := by gcongr
    _ = ε / 2 * X + 4 * |C| / M ^ 2 := by field_simp; ring
    _ ≤ ε * X := by linarith


/-! ### Main theorems -/

lemma hasNatDensity_nonneg {S : Set ℕ} {δ : ℝ} (h : HasNatDensity S δ) : 0 ≤ δ :=
  ge_of_tendsto' h (fun X => by positivity)

lemma exceptions_subset_fewHits (w : ℕ → ℕ) (a0 : ℕ) : Exceptions w a0 ⊆ FewHits w a0 1 := by
  intro n hn
  refine ⟨hn.1, ?_⟩
  rintro ⟨T, hT, hTm⟩
  obtain ⟨m, hm⟩ := Finset.card_pos.1 (by omega : 0 < T.card)
  exact hn.2 m (hTm m hm).1 (hTm m hm).2

/-- **Theorem 1.** For widths `0 ≤ w m ≤ m ^ 2` (`m ≥ 2`) and `a0 ≥ 1`, the positive integers
`n` with no representation `n = a * m ^ 2 + b`, `m ≥ 2`, `a ≥ a0`, `0 ≤ b < w m`, have a
natural density `δ`, and `δ > 0` if and only if every `w m < m ^ 2` and
`∑_{m ≥ 2} w m / m ^ 2 < ∞`. -/
theorem erdos676_density_criterion (w : ℕ → ℕ) (a0 : ℕ) (ha0 : 1 ≤ a0)
    (hw : ∀ m, 2 ≤ m → w m ≤ m ^ 2) :
    ∃ δ : ℝ, HasNatDensity (Exceptions w a0) δ ∧
      (0 < δ ↔ (∀ m, 2 ≤ m → w m < m ^ 2) ∧
        Summable (fun m : ℕ => (w (m + 2) : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2)) := by
  have hsum_iff : Summable (fun m : ℕ => (w (m + 2) : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2) ↔
      Summable (dens w) := summable_nat_add_iff (f := dens w) 2
  by_cases hs : Summable (dens w)
  · obtain ⟨δ, hδ⟩ := exists_density_of_summable hw ha0 hs
    refine ⟨δ, hδ, fun hpos => ⟨?_, hsum_iff.2 hs⟩,
      fun h => density_pos_of_summable hw ha0 hs h.1 hδ⟩
    intro m hm
    by_contra hc
    have hfull : w m = m ^ 2 := le_antisymm (hw m hm) (not_lt.1 hc)
    have h0 := hasNatDensity_unique hδ (density_zero_of_full (a0 := a0) hm hfull)
    linarith
  · refine ⟨0, hasNatDensity_zero_mono (exceptions_subset_fewHits w a0)
      (fewHits_density_zero hw ha0 hs 1), ?_⟩
    simp only [lt_irrefl, false_iff, not_and]
    intro _ h
    exact hs (hsum_iff.1 h)

/-- **Theorem 1, divergent case.** If `∑_{m ≥ 2} w m / m ^ 2 = ∞`, then for every fixed `k`
the positive integers with fewer than `k` distinct hitting bases have natural density `0`. -/
theorem erdos676_almost_all_k_hits (w : ℕ → ℕ) (a0 : ℕ) (ha0 : 1 ≤ a0)
    (hw : ∀ m, 2 ≤ m → w m ≤ m ^ 2)
    (hdiv : ¬ Summable (fun m : ℕ => (w (m + 2) : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2)) (k : ℕ) :
    HasNatDensity
      {n | 1 ≤ n ∧ ¬ ∃ T : Finset ℕ, T.card = k ∧ ∀ m ∈ T, 2 ≤ m ∧ Hit w a0 n m} 0 :=
  fewHits_density_zero hw ha0 (fun h => hdiv ((summable_nat_add_iff (f := dens w) 2).2 h)) k

lemma countUpTo_add_compl (P : ℕ → Prop) (X : ℕ) :
    countUpTo {n | P n} X + countUpTo {n | 1 ≤ n ∧ ¬ P n} X = X := by
  unfold countUpTo
  rw [← Finset.card_union_of_disjoint]
  · have key : ∀ s : Finset ℕ, s = Icc 1 X → s.card = X := by rintro s rfl; simp
    apply key
    ext n
    simp only [mem_union, mem_filter, mem_Icc, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      by_cases hp : P n
      · exact Or.inl ⟨h, hp⟩
      · exact Or.inr ⟨h, h.1, hp⟩
  · rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [mem_filter, Set.mem_ofPred_eq] at h1 h2
    exact h2.2.2 h1.2

/-- Equivalent form: in the divergent case the positive integers with at least `k` distinct
hitting bases have natural density `1`. -/
theorem erdos676_density_one_k_hits (w : ℕ → ℕ) (a0 : ℕ) (ha0 : 1 ≤ a0)
    (hw : ∀ m, 2 ≤ m → w m ≤ m ^ 2)
    (hdiv : ¬ Summable (fun m : ℕ => (w (m + 2) : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2)) (k : ℕ) :
    HasNatDensity {n | ∃ T : Finset ℕ, T.card = k ∧ ∀ m ∈ T, 2 ≤ m ∧ Hit w a0 n m} 1 := by
  have h0 := erdos676_almost_all_k_hits w a0 ha0 hw hdiv k
  unfold HasNatDensity at *
  have h1 : Tendsto (fun X : ℕ => (1 : ℝ) - (countUpTo {n | 1 ≤ n ∧
      ¬ ∃ T : Finset ℕ, T.card = k ∧ ∀ m ∈ T, 2 ≤ m ∧ Hit w a0 n m} X : ℝ) / X)
      atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub h0
  rw [sub_zero] at h1
  apply h1.congr'
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
  have := countUpTo_add_compl (fun n => ∃ T : Finset ℕ, T.card = k ∧ ∀ m ∈ T, 2 ≤ m ∧ Hit w a0 n m) X
  have e : (countUpTo {n | ∃ T : Finset ℕ, T.card = k ∧ ∀ m ∈ T, 2 ≤ m ∧ Hit w a0 n m} X : ℝ) +
      (countUpTo {n | 1 ≤ n ∧ ¬ ∃ T : Finset ℕ, T.card = k ∧ ∀ m ∈ T, 2 ≤ m ∧ Hit w a0 n m} X : ℝ)
      = X := by exact_mod_cast this
  field_simp
  linarith

/-- **Erdős's reciprocal-sum criterion** (width `u` at each allowed base `u`). For any set `U`
of allowed bases, with width `u` at each `u ∈ U` and width `0` elsewhere, the exceptional set
has a natural density, which is positive exactly when `∑_{u ∈ U} 1/u < ∞` and zero exactly when
the reciprocal sum diverges. Bases are always `m ≥ 2` (see `Exceptions`), so elements of `U`
below `2` play no role; they do not affect summability either. -/
theorem erdos676_reciprocal_criterion (U : Set ℕ) (a0 : ℕ)
    (ha0 : 1 ≤ a0) :
    ∃ δ : ℝ, HasNatDensity (Exceptions (fun m => if m ∈ U then m else 0) a0) δ ∧
      (0 < δ ↔ Summable (fun m : ℕ => if m ∈ U then (1 : ℝ) / m else 0)) ∧
      (δ = 0 ↔ ¬ Summable (fun m : ℕ => if m ∈ U then (1 : ℝ) / m else 0)) := by
  set w : ℕ → ℕ := fun m => if m ∈ U then m else 0 with hwdef
  have hw : ∀ m, 2 ≤ m → w m ≤ m ^ 2 := by
    intro m hm
    simp only [hwdef]
    split_ifs
    · nlinarith
    · exact Nat.zero_le _
  have hprop : ∀ m, 2 ≤ m → w m < m ^ 2 := by
    intro m hm
    simp only [hwdef]
    split_ifs
    · nlinarith
    · positivity
  obtain ⟨δ, hδ, hiff⟩ := erdos676_density_criterion w a0 ha0 hw
  have hshift : (fun m : ℕ => (w (m + 2) : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2) =
      (fun m : ℕ => (fun m : ℕ => if m ∈ U then (1 : ℝ) / m else 0) (m + 2)) := by
    funext m
    simp only [hwdef]
    split_ifs
    · have : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    · simp
  have hS : Summable (fun m : ℕ => (w (m + 2) : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2) ↔
      Summable (fun m : ℕ => if m ∈ U then (1 : ℝ) / m else 0) := by
    rw [hshift]; exact summable_nat_add_iff (f := fun m : ℕ => if m ∈ U then (1 : ℝ) / m else 0) 2
  have hpos : 0 < δ ↔ Summable (fun m : ℕ => if m ∈ U then (1 : ℝ) / m else 0) := by
    rw [hiff, ← hS]
    exact ⟨fun h => h.2, fun h => ⟨hprop, h⟩⟩
  refine ⟨δ, hδ, hpos, ?_⟩
  have hnn := hasNatDensity_nonneg hδ
  constructor
  · intro h0 hs; have := hpos.2 hs; linarith
  · intro hns; by_contra hne
    exact hns (hpos.1 (lt_of_le_of_ne hnn (Ne.symm hne)))

/-! ### Erdős's printed endpoints: `a > 1` and `0 < b < v m` -/

lemma hasNatDensity_of_shift {S T : Set ℕ} {δ : ℝ} (h1 : ∀ n ∈ T, 2 ≤ n → n - 1 ∈ S)
    (h2 : ∀ n ∈ S, 1 ≤ n → n + 1 ∈ T) (hS : HasNatDensity S δ) : HasNatDensity T δ := by
  have hle1 : ∀ X, countUpTo T X ≤ countUpTo S X + 1 := by
    intro X
    unfold countUpTo
    refine (card_le_card_of_injOn (t := insert 0 _) (fun n => n - 1) ?_ ?_).trans
      (card_insert_le 0 _)
    · intro n hn
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hn
      simp only [coe_insert, coe_filter, mem_Icc, Set.mem_insert_iff, Set.mem_ofPred_eq]
      by_cases hn1 : n = 1
      · left; omega
      · right; exact ⟨⟨by omega, by omega⟩, h1 n hn.2 (by omega)⟩
    · intro n hn n' hn' h
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hn hn'
      simp only at h
      omega
  have hle2 : ∀ X, countUpTo S X ≤ countUpTo T X + 1 := by
    intro X
    unfold countUpTo
    refine (card_le_card_of_injOn (t := insert (X + 1) _) (fun n => n + 1) ?_ ?_).trans
      (card_insert_le _ _)
    · intro n hn
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hn
      simp only [coe_insert, coe_filter, mem_Icc, Set.mem_insert_iff, Set.mem_ofPred_eq]
      by_cases hnX : n = X
      · left; omega
      · right; exact ⟨⟨by omega, by omega⟩, h2 n hn.2 hn.1.1⟩
    · intro n _ n' _ h
      simp only at h
      omega
  unfold HasNatDensity at *
  have hdiff : Tendsto (fun X : ℕ => ((countUpTo T X : ℝ) - countUpTo S X) / X) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq, sub_zero]
    apply squeeze_zero' (g := fun X : ℕ => (1 : ℝ) / X) (Eventually.of_forall fun _ => abs_nonneg _)
    · filter_upwards [eventually_ge_atTop 1] with X hX
      have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
      rw [abs_div, abs_of_pos hXpos]
      gcongr
      have a := hle1 X
      have b := hle2 X
      rw [abs_le]
      constructor
      · have : (countUpTo S X : ℝ) ≤ countUpTo T X + 1 := by exact_mod_cast b
        linarith
      · have : (countUpTo T X : ℝ) ≤ countUpTo S X + 1 := by exact_mod_cast a
        linarith
    · exact tendsto_const_div_atTop_nhds_zero_nat 1
  have := hS.add hdiff
  rw [add_zero] at this
  apply this.congr'
  filter_upwards with X
  ring

/-- Erdős's printed form: no representation `n = a * m ^ 2 + b` with `m ≥ 2`, `a > 1` and
`0 < b < v m`. -/
def ExceptionsPrinted (v : ℕ → ℕ) : Set ℕ :=
  {n | 1 ≤ n ∧ ∀ m, 2 ≤ m → ¬ ∃ a b, n = a * m ^ 2 + b ∧ 1 < a ∧ 0 < b ∧ b < v m}

lemma exceptionsPrinted_shift (v : ℕ → ℕ) :
    (∀ n ∈ ExceptionsPrinted v, 2 ≤ n → n - 1 ∈ Exceptions (fun m => v m - 1) 2) ∧
    (∀ n ∈ Exceptions (fun m => v m - 1) 2, 1 ≤ n → n + 1 ∈ ExceptionsPrinted v) := by
  constructor
  · intro n hn hn2
    refine ⟨by omega, fun m hm hhit => ?_⟩
    obtain ⟨a, b, hab, ha, hb⟩ := hhit
    simp only at hb
    exact hn.2 m hm ⟨a, b + 1, by omega, by omega, by omega, by omega⟩
  · intro n hn _
    refine ⟨by omega, fun m hm hhit => ?_⟩
    obtain ⟨a, b, hab, ha, hb0, hb⟩ := hhit
    apply hn.2 m hm
    refine ⟨a, b - 1, by omega, by omega, ?_⟩
    simp only
    omega

/-- **Theorem 1 with Erdős's printed endpoints.** For widths `v m ≤ m ^ 2 + 1` (`m ≥ 2`), the
positive integers with no representation `n = a * m ^ 2 + b`, `a > 1`, `0 < b < v m`, have a
natural density, positive exactly when every `v m ≤ m ^ 2` and `∑ v m / m ^ 2 < ∞`. -/
theorem erdos676_printed_criterion (v : ℕ → ℕ) (hv : ∀ m, 2 ≤ m → v m ≤ m ^ 2 + 1) :
    ∃ δ : ℝ, HasNatDensity (ExceptionsPrinted v) δ ∧
      (0 < δ ↔ (∀ m, 2 ≤ m → v m ≤ m ^ 2) ∧
        Summable (fun m : ℕ => (v (m + 2) : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2)) := by
  set w : ℕ → ℕ := fun m => v m - 1 with hwdef
  have hw : ∀ m, 2 ≤ m → w m ≤ m ^ 2 := fun m hm => by simp only [hwdef]; have := hv m hm; omega
  obtain ⟨δ, hδ, hiff⟩ := erdos676_density_criterion w 2 (by norm_num) hw
  have hT := hasNatDensity_of_shift (exceptionsPrinted_shift v).1 (exceptionsPrinted_shift v).2 hδ
  refine ⟨δ, hT, ?_⟩
  rw [hiff]
  have hprop : (∀ m, 2 ≤ m → w m < m ^ 2) ↔ (∀ m, 2 ≤ m → v m ≤ m ^ 2) := by
    constructor
    · intro h m hm; have := h m hm; have := hv m hm; simp only [hwdef] at *; omega
    · intro h m hm
      have := h m hm
      have : 0 < m ^ 2 := by positivity
      simp only [hwdef]; omega
  have hinv : Summable (fun m : ℕ => (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2) := by
    have := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 2).2
      (Real.summable_one_div_nat_pow.2 (by norm_num))
    simpa using this
  have hsum : Summable (fun m : ℕ => (w (m + 2) : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2) ↔
      Summable (fun m : ℕ => (v (m + 2) : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2) := by
    constructor
    · intro h
      refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (h.add hinv)
      simp only [hwdef]
      have : (v (m + 2) : ℝ) ≤ ((v (m + 2) - 1 : ℕ) : ℝ) + 1 := by
        have := cast_sub_ge (v (m + 2)) 1; push_cast at this; linarith
      rw [← add_div]
      gcongr
    · intro h
      refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) h
      simp only [hwdef]
      gcongr
      exact Nat.sub_le _ _
  rw [hprop, hsum]

/-- **Erdős's printed reciprocal-sum question.** Width `u` at each allowed base `u ∈ U`
(interval `0 < b < u`, quotient `a > 1`): the exceptional set has a natural density, positive
exactly when `∑_{u ∈ U} 1/u < ∞` and zero exactly when it diverges. -/
theorem erdos676_printed_reciprocal_criterion (U : Set ℕ) :
    ∃ δ : ℝ, HasNatDensity (ExceptionsPrinted (fun m => if m ∈ U then m else 0)) δ ∧
      (0 < δ ↔ Summable (fun m : ℕ => if m ∈ U then (1 : ℝ) / m else 0)) ∧
      (δ = 0 ↔ ¬ Summable (fun m : ℕ => if m ∈ U then (1 : ℝ) / m else 0)) := by
  set v : ℕ → ℕ := fun m => if m ∈ U then m else 0 with hvdef
  have hv : ∀ m, 2 ≤ m → v m ≤ m ^ 2 := by
    intro m hm; simp only [hvdef]; split_ifs
    · nlinarith
    · exact Nat.zero_le _
  obtain ⟨δ, hδ, hiff⟩ := erdos676_printed_criterion v (fun m hm => (hv m hm).trans (by omega))
  have hshift : (fun m : ℕ => (v (m + 2) : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2) =
      (fun m : ℕ => (fun m : ℕ => if m ∈ U then (1 : ℝ) / m else 0) (m + 2)) := by
    funext m
    simp only [hvdef]
    split_ifs
    · have : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    · simp
  have hS : Summable (fun m : ℕ => (v (m + 2) : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2) ↔
      Summable (fun m : ℕ => if m ∈ U then (1 : ℝ) / m else 0) := by
    rw [hshift]
    exact summable_nat_add_iff (f := fun m : ℕ => if m ∈ U then (1 : ℝ) / m else 0) 2
  have hpos : 0 < δ ↔ Summable (fun m : ℕ => if m ∈ U then (1 : ℝ) / m else 0) := by
    rw [hiff, ← hS]
    exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
  refine ⟨δ, hδ, hpos, ?_⟩
  have hnn := hasNatDensity_nonneg hδ
  constructor
  · intro h0 hs; have := hpos.2 hs; linarith
  · intro hns; by_contra hne
    exact hns (hpos.1 (lt_of_le_of_ne hnn (Ne.symm hne)))

/-- Widths above `m ^ 2 + 1` do not change the printed exceptional set: capping each width at
`m ^ 2 + 1` gives the same set. -/
lemma exceptionsPrinted_cap (v : ℕ → ℕ) :
    ExceptionsPrinted v = ExceptionsPrinted (fun m => min (v m) (m ^ 2 + 1)) := by
  ext n
  simp only [ExceptionsPrinted, Set.mem_ofPred_eq]
  refine and_congr Iff.rfl (forall_congr' fun m => imp_congr_right fun hm => not_congr ?_)
  have hm2 : 0 < m ^ 2 := by positivity
  constructor
  · rintro ⟨a, b, hn, ha, hb0, hb⟩
    by_cases hbs : b < m ^ 2 + 1
    · exact ⟨a, b, hn, ha, hb0, lt_min hb hbs⟩
    · have h1 := Nat.div_add_mod (b - 1) (m ^ 2)
      have h2 := Nat.mod_lt (b - 1) hm2
      generalize (b - 1) / m ^ 2 = q at h1 h2 ⊢
      generalize (b - 1) % m ^ 2 = r at h1 h2 ⊢
      generalize m ^ 2 = M at h1 h2 hm2 hn hbs ⊢
      refine ⟨a + q, r + 1, ?_, by omega, by omega, lt_min (by nlinarith) (by omega)⟩
      rw [hn, add_mul, Nat.mul_comm q]
      omega
  · rintro ⟨a, b, hn, ha, hb0, hb⟩
    exact ⟨a, b, hn, ha, hb0, lt_of_lt_of_le hb (min_le_left _ _)⟩

/-- **Theorem 1 with Erdős's printed endpoints, arbitrary widths.** For any widths `v`, the
positive integers with no representation `n = a * m ^ 2 + b`, `m ≥ 2`, `a > 1`, `0 < b < v m`,
have a natural density, positive exactly when every `v m ≤ m ^ 2` and `∑ v m / m ^ 2 < ∞`. -/
theorem erdos676_printed_criterion_all_widths (v : ℕ → ℕ) :
    ∃ δ : ℝ, HasNatDensity (ExceptionsPrinted v) δ ∧
      (0 < δ ↔ (∀ m, 2 ≤ m → v m ≤ m ^ 2) ∧
        Summable (fun m : ℕ => (v (m + 2) : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2)) := by
  set v' : ℕ → ℕ := fun m => min (v m) (m ^ 2 + 1) with hv'def
  obtain ⟨δ, hδ, hiff⟩ := erdos676_printed_criterion v' (fun m _ => min_le_right _ _)
  refine ⟨δ, (exceptionsPrinted_cap v) ▸ hδ, ?_⟩
  rw [hiff]
  by_cases hall : ∀ m, 2 ≤ m → v m ≤ m ^ 2
  · have heq : (fun m : ℕ => (v' (m + 2) : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2) =
        (fun m : ℕ => (v (m + 2) : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2) := by
      funext m
      have := hall (m + 2) (by omega)
      simp only [hv'def, min_eq_left (this.trans (Nat.le_succ _))]
    have hall' : ∀ m, 2 ≤ m → v' m ≤ m ^ 2 := fun m hm => by
      simp only [hv'def]; exact (min_le_left _ _).trans (hall m hm)
    rw [heq]
    exact ⟨fun h => ⟨hall, h.2⟩, fun h => ⟨hall', h.2⟩⟩
  · push Not at hall
    obtain ⟨m, hm, hvm⟩ := hall
    have hv'm : ¬ v' m ≤ m ^ 2 := by simp only [hv'def]; omega
    exact ⟨fun h => absurd (h.1 m hm) hv'm, fun h => absurd (h.1 m hm) (by omega)⟩

end Erdos676SquareDensity
