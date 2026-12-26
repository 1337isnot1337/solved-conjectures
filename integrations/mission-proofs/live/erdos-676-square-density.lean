import Mathlib
import Definitions.Def_Prove2MeSquareHitCounts

open Prove2MeSquareHitCounts

-- ==== BEGIN Erdos676SquareDensity ====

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

lemma dens_nonneg (w : ℕ → ℕ) (m : ℕ) : 0 ≤ Erdos676SquareDensity.dens w m := by
  unfold Erdos676SquareDensity.dens; positivity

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
def tail (w : ℕ → ℕ) (Y : ℕ) : ℝ := ∑' k, Erdos676SquareDensity.dens w (k + (Y + 1))

lemma tail_nonneg (w : ℕ → ℕ) (Y : ℕ) : 0 ≤ tail w Y :=
  tsum_nonneg (fun _ => dens_nonneg _ _)

lemma tendsto_tail (w : ℕ → ℕ) : Tendsto (tail w) atTop (𝓝 0) :=
  (tendsto_sum_nat_add (fun k => Erdos676SquareDensity.dens w k)).comp (tendsto_add_atTop_nat 1)

lemma sum_Ioc_le_tail {w : ℕ → ℕ} (hs : Summable (Erdos676SquareDensity.dens w)) (Y X : ℕ) :
    ∑ m ∈ Finset.Ioc Y X, Erdos676SquareDensity.dens w m ≤ tail w Y := by
  have hIoc : Finset.Ioc Y X = Finset.Ico (Y + 1) (X + 1) := by ext; simp only [mem_Ioc, mem_Ico]; omega
  rw [hIoc, Finset.sum_Ico_eq_sum_range]
  unfold tail
  have hs' : Summable (fun k => Erdos676SquareDensity.dens w (k + (Y + 1))) := (summable_nat_add_iff (Y + 1)).2 hs
  calc ∑ k ∈ range (X + 1 - (Y + 1)), Erdos676SquareDensity.dens w (Y + 1 + k)
      = ∑ k ∈ range (X + 1 - (Y + 1)), Erdos676SquareDensity.dens w (k + (Y + 1)) := by
        apply Finset.sum_congr rfl; intro k _; rw [add_comm]
    _ ≤ _ := hs'.sum_le_tsum _ (fun i _ => dens_nonneg _ _)

lemma countUpTo_cutoff_le {w : ℕ → ℕ} {a0 : ℕ} (ha0 : 1 ≤ a0) (hs : Summable (Erdos676SquareDensity.dens w))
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
    _ ≤ _ + ∑ m ∈ Ioc Y X, (X : ℝ) * Erdos676SquareDensity.dens w m := by
        gcongr with m hm
        have hm0 : 0 < m := by simp only [mem_Ioc] at hm; omega
        calc _ ≤ (w m : ℝ) * X / (m : ℝ) ^ 2 := count_hit_le w ha0 hm0 X
          _ = X * Erdos676SquareDensity.dens w m := by unfold Erdos676SquareDensity.dens; ring
    _ ≤ _ := by
        rw [← mul_sum]
        gcongr
        exact sum_Ioc_le_tail hs Y X

theorem exists_density_of_summable {w : ℕ → ℕ} {a0 : ℕ} (hw : ∀ m, 2 ≤ m → w m ≤ m ^ 2)
    (ha0 : 1 ≤ a0) (hs : Summable (Erdos676SquareDensity.dens w)) : ∃ δ, HasNatDensity (Exceptions w a0) δ := by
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
      Erdos676SquareDensity.dens w m * X / L + w m := by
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
    _ ≤ Erdos676SquareDensity.dens w m * X / L + w m := by
        rw [hDQr]
        unfold Erdos676SquareDensity.dens
        have : (w m : ℝ) / D ≤ w m := div_le_self (by positivity) hDr
        have e : (w m : ℝ) * X / ((m : ℝ) ^ 2 * L) = (w m : ℝ) / (m : ℝ) ^ 2 * X / L := by
          field_simp
        linarith


theorem density_pos_of_summable {w : ℕ → ℕ} {a0 : ℕ} (hw : ∀ m, 2 ≤ m → w m ≤ m ^ 2)
    (ha0 : 1 ≤ a0) (hs : Summable (Erdos676SquareDensity.dens w)) (hproper : ∀ m, 2 ≤ m → w m < m ^ 2) {δ : ℝ}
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
      calc _ ≤ ∑ m ∈ Ioc Y Y', (Erdos676SquareDensity.dens w m * X / L + w m) := by
            apply Finset.sum_le_sum
            intro m hm
            simp only [mem_Ioc] at hm
            exact count_dvd_hit_le w a0 X (by omega) (by omega) (hw m (by omega))
        _ = (X : ℝ) * (∑ m ∈ Ioc Y Y', Erdos676SquareDensity.dens w m) / L + C := by
            have e : ∀ m, Erdos676SquareDensity.dens w m * X / L = ((X : ℝ) / L) * Erdos676SquareDensity.dens w m := by intro m; ring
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
      2 * Erdos676SquareDensity.dens w m * X / R := by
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
    _ = 2 * Erdos676SquareDensity.dens w m * X / R := by unfold Erdos676SquareDensity.dens; ring

lemma count_hit_ge (w : ℕ → ℕ) {a0 m : ℕ} (ha0 : 1 ≤ a0) (hm : 0 < m) (hw : w m ≤ m ^ 2)
    (X : ℕ) :
    Erdos676SquareDensity.dens w m * X - (a0 + 2) * w m ≤ (((Icc 1 X).filter (fun n => Hit w a0 n m)).card : ℝ) := by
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
  have : Erdos676SquareDensity.dens w m * X - (a0 + 2) * w m ≤ ((q : ℝ) - 1 - a0) * w m := by
    unfold Erdos676SquareDensity.dens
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
      X * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l + pairErr w m l) + (w m + 1) * (w l + 1) := by
  have hmr : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hlr : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  have hwm0 : (0 : ℝ) ≤ w m := by positivity
  have hwl0 : (0 : ℝ) ≤ w l := by positivity
  rcases le_total (w m) (w l) with h | h
  · have h1 := count_pair_le_aux w a0 hm hl hwm hwl X
    have e : X * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l + pairErr w m l) =
        X * ((w m : ℝ) * w l + w m * ((Nat.gcd m l : ℕ) : ℝ) ^ 2) / ((m : ℝ) ^ 2 * (l : ℝ) ^ 2) := by
      unfold Erdos676SquareDensity.dens pairErr; rw [min_eq_left h]; field_simp
    rw [e]
    nlinarith
  · have h1 := count_pair_le_aux w a0 hl hm hwl hwm X
    have hf : (Icc 1 X).filter (fun n => Hit w a0 n m ∧ Hit w a0 n l) =
        (Icc 1 X).filter (fun n => Hit w a0 n l ∧ Hit w a0 n m) :=
      Finset.filter_congr (fun n _ => and_comm)
    rw [hf]
    have e : X * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l + pairErr w m l) =
        X * ((w l : ℝ) * w m + w l * ((Nat.gcd l m : ℕ) : ℝ) ^ 2) / ((l : ℝ) ^ 2 * (m : ℝ) ^ 2) := by
      unfold Erdos676SquareDensity.dens pairErr; rw [min_eq_right h, Nat.gcd_comm]; field_simp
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
  if m / Nat.gcd m l ≤ R ∧ l / Nat.gcd m l ≤ R then Erdos676SquareDensity.dens w m else 0

/-- Weight of pairs with `gcd(m,l)^2 ≥ t * max(w m, w l)`. -/
def c4 (w : ℕ → ℕ) (t : ℝ) (m l : ℕ) : ℝ :=
  if t * ((max (w m) (w l) : ℕ) : ℝ) ≤ ((Nat.gcd m l : ℕ) : ℝ) ^ 2 then Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l else 0

lemma c2_nonneg (w : ℕ → ℕ) (R m l : ℕ) : 0 ≤ c2 w R m l := by
  unfold c2; split_ifs <;> simp [dens_nonneg]

lemma c4_nonneg (w : ℕ → ℕ) (t : ℝ) (m l : ℕ) : 0 ≤ c4 w t m l := by
  unfold c4; split_ifs
  · exact mul_nonneg (dens_nonneg _ _) (dens_nonneg _ _)
  · exact le_rfl

lemma pair_bound (w : ℕ → ℕ) (a0 R : ℕ) {m l : ℕ} {t : ℝ} (hm : 0 < m) (hl : 0 < l)
    (hwm : w m ≤ m ^ 2) (hwl : w l ≤ l ^ 2) (ht : 0 < t) (X : ℕ) :
    (((Icc 1 X).filter (fun n => HitR w a0 R n m ∧ HitR w a0 R n l)).card : ℝ) ≤
      X * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l + c2 w R m l + t * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l) + c4 w t m l) +
        (w m + 1) * (w l + 1) := by
  have hdd : 0 ≤ Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l := mul_nonneg (dens_nonneg _ _) (dens_nonneg _ _)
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
      X * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l + pairErr w m l) + (w m + 1) * (w l + 1) := by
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
  have hdd_eq : Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l =
      ((min (w m) (w l) : ℕ) : ℝ) * ((max (w m) (w l) : ℕ) : ℝ) / ((m : ℝ) ^ 2 * (l : ℝ) ^ 2) := by
    unfold Erdos676SquareDensity.dens; rw [hmmr]; field_simp
  by_cases hA : m / g ≤ R ∧ l / g ≤ R
  · -- both reduced bases small
    have hc2v : c2 w R m l = Erdos676SquareDensity.dens w m := by unfold c2; simp only [← hg, hA, and_self, ite_true]
    have he : pairErr w m l ≤ Erdos676SquareDensity.dens w m := by
      unfold pairErr Erdos676SquareDensity.dens
      have hgl : (g : ℝ) ^ 2 ≤ (l : ℝ) ^ 2 := by
        have : g ≤ l := Nat.gcd_le_right (m := m) (n := l) hl
        have : (g : ℝ) ≤ l := by exact_mod_cast this
        nlinarith
      have hminw : ((min (w m) (w l) : ℕ) : ℝ) ≤ w m := by exact_mod_cast min_le_left _ _
      rw [div_le_div_iff₀ (by positivity) hmr]
      have : ((min (w m) (w l) : ℕ) : ℝ) * (g : ℝ) ^ 2 ≤ (w m : ℝ) * (l : ℝ) ^ 2 := by
        apply mul_le_mul hminw hgl (by positivity) (by positivity)
      nlinarith
    have htdd : 0 ≤ t * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l) := mul_nonneg ht.le hdd
    nlinarith
  · by_cases hB : w m ≤ g ^ 2 ∧ w l ≤ g ^ 2
    · -- forced common offset: no pair survives the truncation
      have hempty : (Icc 1 X).filter (fun n => HitR w a0 R n m ∧ HitR w a0 R n l) = ∅ := by
        apply Finset.filter_false_of_mem
        intro n _ hn
        exact hA (hitR_pair_small hm hB.1 hB.2 hn.1 hn.2)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      have htdd : 0 ≤ t * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l) := mul_nonneg ht.le hdd
      positivity
    · -- room for different offsets
      have hmax : (g : ℝ) ^ 2 < ((max (w m) (w l) : ℕ) : ℝ) := by
        have : g ^ 2 < max (w m) (w l) := by
          rcases le_total (w m) (w l) with h | h
          · rw [max_eq_right h]; by_contra hc; push Not at hc; exact hB ⟨h.trans hc, hc⟩
          · rw [max_eq_left h]; by_contra hc; push Not at hc; exact hB ⟨hc, h.trans hc⟩
        exact_mod_cast this
      have he : pairErr w m l ≤ t * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l) + c4 w t m l := by
        unfold c4
        split_ifs with hC4
        · -- `e ≤ d_m d_l`
          have : pairErr w m l ≤ Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l := by
            rw [hdd_eq]; unfold pairErr
            gcongr
          have htdd : 0 ≤ t * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l) := mul_nonneg ht.le hdd
          linarith
        · push Not at hC4
          have : pairErr w m l ≤ t * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l) := by
            rw [hdd_eq]; unfold pairErr
            rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
            nlinarith
          linarith
      nlinarith

lemma sum_c2_le (w : ℕ → ℕ) (I : Finset ℕ) (hI : ∀ m ∈ I, 2 ≤ m) (R : ℕ) :
    ∑ m ∈ I, ∑ l ∈ I, c2 w R m l ≤ (R : ℝ) ^ 2 * ∑ m ∈ I, Erdos676SquareDensity.dens w m := by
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
    Erdos676SquareDensity.dens w m * t * ((m / Nat.gcd m l : ℕ) : ℝ) ^ 2 ≤ 1 ∧
      Erdos676SquareDensity.dens w l * t * ((l / Nat.gcd m l : ℕ) : ℝ) ^ 2 ≤ 1 := by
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
  · unfold Erdos676SquareDensity.dens
    rw [← hmu]
    have hu : (0 : ℝ) < ((m / g : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos (m / g) with h | h
      · rw [h] at hmu; simp at hmu; linarith
      · exact_mod_cast h
    rw [show (w m : ℝ) / (((m / g : ℕ) : ℝ) * g) ^ 2 * t * ((m / g : ℕ) : ℝ) ^ 2 =
      t * (w m : ℝ) / (g : ℝ) ^ 2 by field_simp]
    rw [div_le_one (by positivity)]
    exact hwm
  · unfold Erdos676SquareDensity.dens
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
      Erdos676SquareDensity.dens w l ≤ Erdos676SquareDensity.dens w m then Erdos676SquareDensity.dens w l else 0) ≤ 3 / t := by
  rw [← Finset.sum_filter]
  set T := I.filter (fun l => t * ((max (w m) (w l) : ℕ) : ℝ) ≤ ((Nat.gcd m l : ℕ) : ℝ) ^ 2 ∧
      Erdos676SquareDensity.dens w l ≤ Erdos676SquareDensity.dens w m) with hT
  set φ : ℕ → ℕ × ℕ := fun l => (m / Nat.gcd m l, l / Nat.gcd m l) with hφ
  set V := I.sup id with hV
  set K := T.sup (fun l => m / Nat.gcd m l) with hK
  set h : ℕ × ℕ → ℝ := fun p => min (Erdos676SquareDensity.dens w m) ((1 / t) / ((p.2 : ℕ) : ℝ) ^ 2) with hh
  have hmemT : ∀ l ∈ T, l ∈ I ∧ t * ((max (w m) (w l) : ℕ) : ℝ) ≤ ((Nat.gcd m l : ℕ) : ℝ) ^ 2 ∧
      Erdos676SquareDensity.dens w l ≤ Erdos676SquareDensity.dens w m := fun l hl => by simpa [hT] using hl
  have hpt : ∀ l ∈ T, Erdos676SquareDensity.dens w l ≤ h (φ l) := by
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
  have hK2 : (K : ℝ) ^ 2 * Erdos676SquareDensity.dens w m ≤ 1 / t := by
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
  calc ∑ l ∈ T, Erdos676SquareDensity.dens w l ≤ ∑ l ∈ T, h (φ l) := Finset.sum_le_sum hpt
    _ = ∑ p ∈ T.image φ, h p := (Finset.sum_image hinj).symm
    _ ≤ ∑ p ∈ Icc 1 K ×ˢ Icc 1 V, h p :=
        Finset.sum_le_sum_of_subset_of_nonneg himage (fun p _ _ => hh0 p)
    _ = ∑ _u ∈ Icc 1 K, ∑ v ∈ Icc 1 V, min (Erdos676SquareDensity.dens w m) ((1 / t) / (v : ℝ) ^ 2) := by
        rw [Finset.sum_product]
    _ = K * ∑ v ∈ Icc 1 V, min (Erdos676SquareDensity.dens w m) ((1 / t) / (v : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, add_tsub_cancel_right]
    _ ≤ K * (K * Erdos676SquareDensity.dens w m + 2 * (1 / t) / ((K : ℝ) + 1)) := by
        gcongr
        exact sum_min_le _ _ (dens_nonneg _ _) (by positivity) K V
    _ = (K : ℝ) ^ 2 * Erdos676SquareDensity.dens w m + (2 / t) * ((K : ℝ) / ((K : ℝ) + 1)) := by
        field_simp
    _ ≤ 1 / t + (2 / t) * 1 := by
        gcongr
        rw [div_le_one (by positivity)]
        linarith
    _ = 3 / t := by ring

lemma sum_c4_le (w : ℕ → ℕ) (I : Finset ℕ) (hI : ∀ m ∈ I, 2 ≤ m) {t : ℝ} (ht : 0 < t) :
    ∑ m ∈ I, ∑ l ∈ I, c4 w t m l ≤ 6 * (∑ m ∈ I, Erdos676SquareDensity.dens w m) / t := by
  set c4' : ℕ → ℕ → ℝ := fun m l =>
    if t * ((max (w m) (w l) : ℕ) : ℝ) ≤ ((Nat.gcd m l : ℕ) : ℝ) ^ 2 ∧ Erdos676SquareDensity.dens w l ≤ Erdos676SquareDensity.dens w m then
      Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l else 0 with hc4'
  have hpt : ∀ m l, c4 w t m l ≤ c4' m l + c4' l m := by
    intro m l
    simp only [c4, hc4', max_comm (w l) (w m), Nat.gcd_comm l m]
    have h0 := mul_nonneg (dens_nonneg w m) (dens_nonneg w l)
    split_ifs with h1 h2 h3 h3 h2 h3 h3
    all_goals first
      | linarith [mul_comm (Erdos676SquareDensity.dens w m) (Erdos676SquareDensity.dens w l)]
      | (exfalso; rcases le_total (Erdos676SquareDensity.dens w l) (Erdos676SquareDensity.dens w m) with hd | hd
         · exact h2 ⟨h1, hd⟩
         · exact h3 ⟨h1, hd⟩)
  have hswap : ∑ m ∈ I, ∑ l ∈ I, c4' l m = ∑ m ∈ I, ∑ l ∈ I, c4' m l := Finset.sum_comm
  have hinner : ∀ m ∈ I, ∑ l ∈ I, c4' m l ≤ Erdos676SquareDensity.dens w m * (3 / t) := by
    intro m hmI
    have hm : 0 < m := by have := hI m hmI; omega
    have := weight_inner w I hI ht hm
    have e : ∑ l ∈ I, c4' m l = Erdos676SquareDensity.dens w m * ∑ l ∈ I, (if t * ((max (w m) (w l) : ℕ) : ℝ) ≤
        ((Nat.gcd m l : ℕ) : ℝ) ^ 2 ∧ Erdos676SquareDensity.dens w l ≤ Erdos676SquareDensity.dens w m then Erdos676SquareDensity.dens w l else 0) := by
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
    _ ≤ 2 * ∑ m ∈ I, Erdos676SquareDensity.dens w m * (3 / t) := by
        gcongr with m hm
        exact hinner m hm
    _ = 6 * (∑ m ∈ I, Erdos676SquareDensity.dens w m) / t := by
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
      ∑ n ∈ Icc 1 X, (∑ m ∈ I, zI w a0 R m n - ∑ m ∈ I, Erdos676SquareDensity.dens w m) ^ 2 ≤
        X * ((∑ m ∈ I, Erdos676SquareDensity.dens w m) + (R : ℝ) ^ 2 * (∑ m ∈ I, Erdos676SquareDensity.dens w m) +
          t * (∑ m ∈ I, Erdos676SquareDensity.dens w m) ^ 2 + 6 * (∑ m ∈ I, Erdos676SquareDensity.dens w m) / t +
          4 * (∑ m ∈ I, Erdos676SquareDensity.dens w m) ^ 2 / R) + C := by
  set M := ∑ m ∈ I, Erdos676SquareDensity.dens w m with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun m _ => dens_nonneg w m)
  set W : ℝ := ∑ m ∈ I, (w m : ℝ) with hW
  set C1 : ℝ := ∑ m ∈ I, ∑ l ∈ I, ((w m : ℝ) + 1) * ((w l : ℝ) + 1) with hC1
  refine ⟨C1 + 2 * M * ((a0 + 2) * W), fun X => ?_⟩
  have hXr : (0 : ℝ) ≤ X := by positivity
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  set z := zI w a0 R with hz
  -- first moments
  have h1 : ∀ m ∈ I, ∑ n ∈ Icc 1 X, z m n ≤ Erdos676SquareDensity.dens w m * X := by
    intro m hmI
    have hm : 0 < m := by have := hI m hmI; omega
    rw [hz, sum_zI]
    have hsub : (Icc 1 X).filter (fun n => HitR w a0 R n m) ⊆
        (Icc 1 X).filter (fun n => Hit w a0 n m) := by
      intro n hn; simp only [mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.hit⟩
    have a := count_hit_le w ha0 hm X
    have b : (((Icc 1 X).filter (fun n => HitR w a0 R n m)).card : ℝ) ≤
        (((Icc 1 X).filter (fun n => Hit w a0 n m)).card : ℝ) := by exact_mod_cast card_le_card hsub
    have e : (w m : ℝ) * X / (m : ℝ) ^ 2 = Erdos676SquareDensity.dens w m * X := by unfold Erdos676SquareDensity.dens; ring
    linarith
  have h2 : ∀ m ∈ I, Erdos676SquareDensity.dens w m * X - (a0 + 2) * w m - 2 * Erdos676SquareDensity.dens w m * X / R ≤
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
      (if m = l then Erdos676SquareDensity.dens w m * X else 0) +
        X * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l + c2 w R m l + t * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l) + c4 w t m l) +
          ((w m : ℝ) + 1) * ((w l : ℝ) + 1) := by
    intro m hmI l hlI
    have hm : 0 < m := by have := hI m hmI; omega
    have hl : 0 < l := by have := hI l hlI; omega
    have hnn : 0 ≤ X * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l + c2 w R m l + t * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l) +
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
    have hdd : ∑ m ∈ I, ∑ l ∈ I, Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l = M ^ 2 := by
      rw [hM, sq, Finset.sum_mul_sum]
    calc ∑ m ∈ I, ∑ l ∈ I, ∑ n ∈ Icc 1 X, z m n * z l n
        ≤ ∑ m ∈ I, ∑ l ∈ I, ((if m = l then Erdos676SquareDensity.dens w m * X else 0) +
          X * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l + c2 w R m l + t * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l) + c4 w t m l) +
          ((w m : ℝ) + 1) * ((w l : ℝ) + 1)) :=
          Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun l hl => h3 m hm l hl))
      _ = X * M + X * (M ^ 2 + ∑ m ∈ I, ∑ l ∈ I, c2 w R m l + t * M ^ 2 +
            ∑ m ∈ I, ∑ l ∈ I, c4 w t m l) + C1 := by
          have e1 : ∑ m ∈ I, ∑ l ∈ I, (if m = l then Erdos676SquareDensity.dens w m * X else 0) = X * M := by
            rw [hM, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro m hm
            rw [Finset.sum_ite_eq]
            simp only [hm, ite_true]
            ring
          have ht' : ∑ m ∈ I, ∑ l ∈ I, t * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l) = t * M ^ 2 := by
            rw [← hdd, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m _; rw [Finset.mul_sum]
          have hB : (∑ m ∈ I, ∑ l ∈ I, (X : ℝ) * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l + c2 w R m l +
              t * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l) + c4 w t m l)) = X * (M ^ 2 +
              ∑ m ∈ I, ∑ l ∈ I, c2 w R m l + t * M ^ 2 + ∑ m ∈ I, ∑ l ∈ I, c4 w t m l) := by
            rw [← ht', ← hdd]
            simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
          have hsplit : ∑ m ∈ I, ∑ l ∈ I, ((if m = l then Erdos676SquareDensity.dens w m * X else 0) +
              X * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l + c2 w R m l + t * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l) + c4 w t m l) +
              ((w m : ℝ) + 1) * ((w l : ℝ) + 1)) =
              (∑ m ∈ I, ∑ l ∈ I, (if m = l then Erdos676SquareDensity.dens w m * X else 0)) +
              (∑ m ∈ I, ∑ l ∈ I, (X : ℝ) * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l + c2 w R m l +
                t * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l) + c4 w t m l)) + C1 := by
            rw [hC1]; simp only [Finset.sum_add_distrib]
          rw [hsplit, e1, hB]
      _ ≤ X * M + X * (M ^ 2 + (R : ℝ) ^ 2 * M + t * M ^ 2 + 6 * M / t) + C1 := by
          gcongr
  have hsum : X * M - (a0 + 2) * W - 2 * M * X / R ≤ ∑ n ∈ Icc 1 X, ∑ m ∈ I, z m n := by
    rw [Finset.sum_comm]
    calc X * M - (a0 + 2) * W - 2 * M * X / R =
        ∑ m ∈ I, (Erdos676SquareDensity.dens w m * X - (a0 + 2) * w m - 2 * Erdos676SquareDensity.dens w m * X / R) := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
          have p1 : ∑ m ∈ I, Erdos676SquareDensity.dens w m * X = X * M := by
            rw [hM, Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
          have p2 : ∑ m ∈ I, ((a0 : ℝ) + 2) * w m = (a0 + 2) * W := by
            rw [hW, Finset.mul_sum]
          have p3 : ∑ m ∈ I, 2 * Erdos676SquareDensity.dens w m * X / R = 2 * M * X / R := by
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
    (ha0 : 1 ≤ a0) (hdiv : ¬ Summable (Erdos676SquareDensity.dens w)) (k : ℕ) :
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
  have hdiv' : ¬ Summable (fun j => Erdos676SquareDensity.dens w (j + 2)) := fun h => hdiv ((summable_nat_add_iff 2).1 h)
  have htend := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j => dens_nonneg w (j + 2))).1
    hdiv'
  obtain ⟨N, hN⟩ := (tendsto_atTop.1 htend M0).exists
  set I := Finset.Ico 2 (N + 2) with hIdef
  have hI : ∀ m ∈ I, 2 ≤ m := fun m hm => (Finset.mem_Ico.1 hm).1
  have hwI : ∀ m ∈ I, w m ≤ m ^ 2 := fun m hm => hw m (hI m hm)
  set M := ∑ m ∈ I, Erdos676SquareDensity.dens w m with hMdef
  have hMge : M0 ≤ M := by
    rw [hMdef, hIdef, Finset.sum_Ico_eq_sum_range, show N + 2 - 2 = N by omega]
    calc M0 ≤ ∑ j ∈ range N, Erdos676SquareDensity.dens w (j + 2) := hN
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
      Summable (Erdos676SquareDensity.dens w) := summable_nat_add_iff (f := Erdos676SquareDensity.dens w) 2
  by_cases hs : Summable (Erdos676SquareDensity.dens w)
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
  fewHits_density_zero hw ha0 (fun h => hdiv ((summable_nat_add_iff (f := Erdos676SquareDensity.dens w) 2).2 h)) k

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
-- ==== END Erdos676SquareDensity ====

-- ==== BEGIN Erdos676Concentration ====

/-!
# Concentration and strong laws for hits at square moduli

Formalization of Theorem 2, Corollary 3 and Corollary 4 of
`results/erdos-676-square-density/proof.md`. The definitions `Hit`, `HitR` and `Erdos676SquareDensity.dens`, and the
counting lemmas for one base and for a pair of bases, come from `Conjectures.Erdos676SquareDensity`,
which proves Theorem 1.

* `erdos676_concentration` is Theorem 2: the estimate (2), with a constant that depends only on
  `a0`. `erdos676_concentration_cutoff` replaces the last error term by `Y ^ 4 / X`.
* `strong_law_uniformResidues` is Corollary 3 for every measure space with measurable, consistent
  and uniform residues modulo all `h ≥ 1` (`UniformResidues`).
* `ProfiniteInt` is the compact group of consistent residue families and `ProfiniteInt.haar` its
  normalized Haar measure. `ProfiniteInt.uniformResidues` shows that its reductions are uniform,
  and `erdos676_strong_law_profinite` is Corollary 3 for this model.
* `erdos676_metric` is Corollary 4, for Lebesgue almost every real number.

The second moment (`second_moment_uniform`) is the written estimate (7) with explicit constants.
The maximal inequality (`maximal_inequality`) uses dyadic blocks of bins (`dyadic_chain`). It is
applied to integers `1 ≤ n ≤ X`. Letting `X → ∞` gives the finite estimate for the residue tests
modulo a common multiple of the squares (`residue_maximal`), so no truncation is needed for the
residues themselves. Both corollaries follow from it by `strong_law_of_maximal`.
-/

open Filter Topology MeasureTheory
open Finset hiding dens
open Erdos676SquareDensity

noncomputable section
open scoped Classical

namespace Erdos676Concentration

/-! ### Pairs forced to have the same offset -/

/-- The bound `d_m / v ^ 2`, `v = l / gcd(m, l)`, for the probability of two truncated hits with a
common offset, `m < l`. It is zero unless `v ≤ R`. -/
def sameErr (w : ℕ → ℕ) (R m l : ℕ) : ℝ :=
  if m < l ∧ l / Nat.gcd m l ≤ R then Erdos676SquareDensity.dens w m / ((l / Nat.gcd m l : ℕ) : ℝ) ^ 2 else 0

lemma sameErr_nonneg (w : ℕ → ℕ) (R m l : ℕ) : 0 ≤ sameErr w R m l := by
  unfold sameErr; split_ifs
  · exact div_nonneg (dens_nonneg _ _) (by positivity)
  · exact le_rfl

/-- If both widths are at most `gcd(m, l) ^ 2`, two hits share their offset `b`, and
`(l / gcd(m, l)) ^ 2` divides the quotient at base `m`. -/
lemma hit_pair_common {w : ℕ → ℕ} {a0 n m l : ℕ} (hm : 0 < m)
    (hwm : w m ≤ (Nat.gcd m l) ^ 2) (hwl : w l ≤ (Nat.gcd m l) ^ 2)
    {a b : ℕ} (hn : n = a * m ^ 2 + b) (hb : b < w m) (h2 : Hit w a0 n l) :
    (l / Nat.gcd m l) ^ 2 ∣ a := by
  set g := Nat.gcd m l with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  set u := m / g with hu
  set v := l / g with hv
  have hmu : m = g * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m l)).symm
  have hlv : l = g * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m l)).symm
  have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hgpos
  obtain ⟨a', b', hn', -, hb'⟩ := h2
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
  have : v ^ 2 ∣ a * u ^ 2 := ⟨a', by rw [e5]; ring⟩
  exact hcop2.symm.dvd_of_dvd_mul_right this

lemma count_same_le (w : ℕ → ℕ) {a0 R m l : ℕ} (ha0 : 1 ≤ a0) (hm : 0 < m) (hml : m < l)
    (hwm : w m ≤ (Nat.gcd m l) ^ 2) (hwl : w l ≤ (Nat.gcd m l) ^ 2) (X : ℕ) :
    (((Icc 1 X).filter (fun n => HitR w a0 R n m ∧ HitR w a0 R n l)).card : ℝ) ≤
      X * sameErr w R m l := by
  set v := l / Nat.gcd m l with hv
  have hl : 0 < l := by omega
  have hvpos : 0 < v :=
    Nat.div_pos (Nat.gcd_le_right (m := m) (n := l) hl) (Nat.gcd_pos_of_pos_left _ hm)
  by_cases hvR : v ≤ R
  · have hs : sameErr w R m l = Erdos676SquareDensity.dens w m / (v : ℝ) ^ 2 := by
      unfold sameErr; simp only [← hv, hml, hvR, and_self, ite_true]
    rw [hs]
    have hsub : (Icc 1 X).filter (fun n => HitR w a0 R n m ∧ HitR w a0 R n l) ⊆
        ((Icc 1 (X / (m ^ 2 * v ^ 2))) ×ˢ range (w m)).image
          (fun p : ℕ × ℕ => p.1 * (m ^ 2 * v ^ 2) + p.2) := by
      intro n hn
      simp only [mem_filter, mem_Icc] at hn
      obtain ⟨⟨-, hnX⟩, ⟨a, b, hnab, ha, hb, -⟩, h2⟩ := hn
      obtain ⟨c, hc⟩ := hit_pair_common hm hwm hwl hnab hb h2.hit
      rw [← hv] at hc
      have hc1 : 1 ≤ c := by
        rcases c with _ | c
        · simp at hc; omega
        · omega
      have e : n = c * (m ^ 2 * v ^ 2) + b := by rw [hnab, hc]; ring
      simp only [mem_image, mem_product, mem_Icc, mem_range, Prod.exists]
      exact ⟨c, b, ⟨⟨hc1, (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)⟩, hb⟩, e.symm⟩
    have h1 := (card_le_card hsub).trans card_image_le
    rw [card_product] at h1
    simp only [Nat.card_Icc, add_tsub_cancel_right, card_range] at h1
    have h2 : ((X / (m ^ 2 * v ^ 2) : ℕ) : ℝ) ≤ (X : ℝ) / ((m : ℝ) ^ 2 * (v : ℝ) ^ 2) := by
      have := Nat.cast_div_le (α := ℝ) (m := X) (n := m ^ 2 * v ^ 2)
      simpa using this
    calc _ ≤ ((X / (m ^ 2 * v ^ 2) * w m : ℕ) : ℝ) := by exact_mod_cast h1
      _ = ((X / (m ^ 2 * v ^ 2) : ℕ) : ℝ) * w m := by push_cast; ring
      _ ≤ (X : ℝ) / ((m : ℝ) ^ 2 * (v : ℝ) ^ 2) * w m := by gcongr
      _ = _ := by unfold Erdos676SquareDensity.dens; field_simp
  · have hempty : (Icc 1 X).filter (fun n => HitR w a0 R n m ∧ HitR w a0 R n l) = ∅ := by
      apply Finset.filter_false_of_mem
      intro n _ hn
      exact hvR (hitR_pair_small hm hwm hwl hn.1 hn.2).2
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) (sameErr_nonneg _ _ _ _)

/-- The inner sum in (6): each reduced base `v ≤ R` occurs with at most `v` values of `u`. -/
lemma sum_sameErr_le (w : ℕ → ℕ) (I : Finset ℕ) (hI : ∀ m ∈ I, 2 ≤ m) {R : ℕ} :
    ∑ m ∈ I, ∑ l ∈ I, sameErr w R m l ≤ (1 + Real.log R) * ∑ m ∈ I, Erdos676SquareDensity.dens w m := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hmI
  have hm : 0 < m := by have := hI m hmI; omega
  unfold sameErr
  rw [← Finset.sum_filter]
  set T := I.filter (fun l => m < l ∧ l / Nat.gcd m l ≤ R) with hT
  set φ : ℕ → (_ : ℕ) × ℕ := fun l => ⟨l / Nat.gcd m l, m / Nat.gcd m l⟩ with hφ
  have hinj : Set.InjOn φ (T : Set ℕ) := by
    intro l _ l' _ h
    simp only [hφ, Sigma.mk.injEq, heq_eq_eq] at h
    have hg : Nat.gcd m l = Nat.gcd m l' := by
      rw [← Nat.div_div_self (Nat.gcd_dvd_left m l) hm.ne',
        ← Nat.div_div_self (Nat.gcd_dvd_left m l') hm.ne', h.2]
    calc l = Nat.gcd m l * (l / Nat.gcd m l) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m l)).symm
      _ = Nat.gcd m l' * (l' / Nat.gcd m l') := by rw [h.1, hg]
      _ = l' := Nat.mul_div_cancel' (Nat.gcd_dvd_right m l')
  have himage : T.image φ ⊆ (Icc 1 R).sigma (fun v => range v) := by
    intro p hp
    simp only [mem_image] at hp
    obtain ⟨l, hl, rfl⟩ := hp
    simp only [hT, mem_filter] at hl
    have hgp : 0 < Nat.gcd m l := Nat.gcd_pos_of_pos_left _ hm
    simp only [hφ, mem_sigma, mem_Icc, mem_range]
    refine ⟨⟨Nat.div_pos (Nat.gcd_le_right (m := m) (n := l) (by omega)) hgp, hl.2.2⟩, ?_⟩
    exact Nat.div_lt_div_of_lt_of_dvd (Nat.gcd_dvd_right m l) hl.2.1
  have hd := dens_nonneg w m
  calc ∑ l ∈ T, Erdos676SquareDensity.dens w m / ((l / Nat.gcd m l : ℕ) : ℝ) ^ 2
      = ∑ p ∈ T.image φ, Erdos676SquareDensity.dens w m / (p.1 : ℝ) ^ 2 := (Finset.sum_image
          (f := fun p : (_ : ℕ) × ℕ => Erdos676SquareDensity.dens w m / (p.1 : ℝ) ^ 2) hinj).symm
    _ ≤ ∑ p ∈ (Icc 1 R).sigma (fun v => range v), Erdos676SquareDensity.dens w m / (p.1 : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg himage (fun p _ _ => by positivity)
    _ = ∑ v ∈ Icc 1 R, Erdos676SquareDensity.dens w m * (v : ℝ)⁻¹ := by
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro v hv
        have : (0 : ℝ) < v := by
          simp only [mem_Icc] at hv; exact_mod_cast (show 0 < v by omega)
        simp only [sum_const, card_range, nsmul_eq_mul]
        field_simp
    _ = Erdos676SquareDensity.dens w m * ((harmonic R : ℚ) : ℝ) := by
        rw [← Finset.mul_sum, harmonic_eq_sum_Icc]; push_cast; rfl
    _ ≤ Erdos676SquareDensity.dens w m * (1 + Real.log R) := by
        gcongr; exact harmonic_le_one_add_log R
    _ = _ := by ring

/-! ### Pairs with room for different offsets -/

/-- The error `d_m d_l G / F` in (4), restricted to pairs with `G = gcd(m, l) ^ 2` at most
`F = max (w m) (w l)`. -/
def roomErr (w : ℕ → ℕ) (m l : ℕ) : ℝ :=
  if (Nat.gcd m l) ^ 2 ≤ max (w m) (w l) then pairErr w m l else 0

/-- A number in `[0, 1]` is bounded by the dyadic thresholds that it exceeds. -/
lemma dyadic_threshold {ρ : ℝ} (h1 : ρ ≤ 1) (K : ℕ) :
    ρ ≤ (1 / 2) ^ K +
      ∑ k ∈ range K, (if (1 / 2 : ℝ) ^ (k + 1) ≤ ρ then (1 / 2 : ℝ) ^ (k + 1) else 0) := by
  induction K with
  | zero => simpa using h1
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hs : 0 ≤ ∑ k ∈ range K,
        (if (1 / 2 : ℝ) ^ (k + 1) ≤ ρ then (1 / 2 : ℝ) ^ (k + 1) else 0) :=
      Finset.sum_nonneg (fun k _ => by split_ifs <;> positivity)
    split_ifs with h
    · have e : (1 / 2 : ℝ) ^ K = (1 / 2) ^ (K + 1) + (1 / 2) ^ (K + 1) := by ring
      linarith
    · push Not at h; linarith

lemma roomErr_le (w : ℕ → ℕ) {m l : ℕ} (hm : 0 < m) (hl : 0 < l) (K : ℕ) :
    roomErr w m l ≤ (1 / 2) ^ K * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l) +
      ∑ k ∈ range K, (1 / 2 : ℝ) ^ (k + 1) * c4 w ((1 / 2) ^ (k + 1)) m l := by
  have hdd : 0 ≤ Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l := mul_nonneg (dens_nonneg _ _) (dens_nonneg _ _)
  unfold roomErr
  split_ifs with h
  swap
  · exact add_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (c4_nonneg _ _ _ _))
  set F := max (w m) (w l) with hF
  set g := Nat.gcd m l with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hFpos : 0 < F := lt_of_lt_of_le (by positivity) h
  have hFr : (0 : ℝ) < F := by exact_mod_cast hFpos
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlr : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  set ρ : ℝ := (g : ℝ) ^ 2 / F with hρ
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one hFr]; exact_mod_cast h
  have hmm : ((min (w m) (w l) : ℕ) : ℝ) * (F : ℝ) = (w m : ℝ) * w l := by
    exact_mod_cast min_mul_max (w m) (w l)
  have he : pairErr w m l = ρ * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l) := by
    unfold pairErr Erdos676SquareDensity.dens
    rw [← hg, hρ, div_mul_div_comm, ← hmm]
    field_simp
  rw [he]
  calc ρ * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l) ≤ ((1 / 2) ^ K +
      ∑ k ∈ range K, (if (1 / 2 : ℝ) ^ (k + 1) ≤ ρ then (1 / 2 : ℝ) ^ (k + 1) else 0)) *
        (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l) := by gcongr; exact dyadic_threshold hρ1 K
    _ = _ := by
      rw [add_mul, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      unfold c4
      rw [← hF, ← hg]
      have : (1 / 2 : ℝ) ^ (k + 1) ≤ ρ ↔ (1 / 2 : ℝ) ^ (k + 1) * (F : ℝ) ≤ (g : ℝ) ^ 2 := by
        rw [hρ, le_div_iff₀ hFr]
      simp only [this]
      split_ifs <;> simp

/-- The estimate (5), with explicit constants. -/
lemma sum_roomErr_le (w : ℕ → ℕ) (I : Finset ℕ) (hI : ∀ m ∈ I, 2 ≤ m) :
    ∑ m ∈ I, ∑ l ∈ I, roomErr w m l ≤
      20 * (∑ m ∈ I, Erdos676SquareDensity.dens w m) * Real.log (2 + ∑ m ∈ I, Erdos676SquareDensity.dens w m) := by
  set M := ∑ m ∈ I, Erdos676SquareDensity.dens w m with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun m _ => dens_nonneg w m)
  set N := ⌊M⌋₊ + 1 with hN
  set K := Nat.log 2 N + 1 with hK
  have hNM : M < N := by rw [hN]; push_cast; exact Nat.lt_floor_add_one M
  have hNM' : (N : ℝ) ≤ M + 1 := by
    rw [hN]; push_cast; linarith [Nat.floor_le hM0]
  have h2K : M ≤ (2 : ℝ) ^ K := by
    have : N < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num) N
    have : (N : ℝ) < 2 ^ K := by exact_mod_cast this
    linarith
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2 : Real.log 2 ≤ Real.log (2 + M) := Real.log_le_log (by norm_num) (by linarith)
  have hKlog : (K : ℝ) ≤ 3 * Real.log (2 + M) := by
    have h1 : 2 ^ (K - 1) ≤ N := by
      rw [hK, Nat.add_sub_cancel]; exact Nat.pow_log_le_self 2 (by omega)
    have h2 : (2 : ℝ) ^ (K - 1) ≤ 1 + M := by
      have : ((2 ^ (K - 1) : ℕ) : ℝ) ≤ N := by exact_mod_cast h1
      push_cast at this; linarith
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 : Real.log (1 + M) ≤ Real.log (2 + M) := Real.log_le_log (by linarith) (by linarith)
    have h5 : ((K - 1 : ℕ) : ℝ) = K - 1 := by rw [hK]; push_cast; ring
    rw [h5] at h3
    have hK0 : (0 : ℝ) ≤ K := by positivity
    nlinarith
  have hpow : ∀ k : ℕ, (0 : ℝ) < (1 / 2) ^ (k + 1) := fun k => by positivity
  calc ∑ m ∈ I, ∑ l ∈ I, roomErr w m l
      ≤ ∑ m ∈ I, ∑ l ∈ I, ((1 / 2) ^ K * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l) +
          ∑ k ∈ range K, (1 / 2 : ℝ) ^ (k + 1) * c4 w ((1 / 2) ^ (k + 1)) m l) := by
        apply Finset.sum_le_sum; intro m hm
        apply Finset.sum_le_sum; intro l hl
        exact roomErr_le w (by have := hI m hm; omega) (by have := hI l hl; omega) K
    _ = (1 / 2) ^ K * M ^ 2 + ∑ k ∈ range K, (1 / 2 : ℝ) ^ (k + 1) *
          ∑ m ∈ I, ∑ l ∈ I, c4 w ((1 / 2) ^ (k + 1)) m l := by
        simp only [Finset.sum_add_distrib]
        congr 1
        · rw [hM, sq, Finset.sum_mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m _; rw [Finset.mul_sum]
        · simp only [Finset.mul_sum]
          rw [Finset.sum_congr rfl fun m _ => Finset.sum_comm, Finset.sum_comm]
    _ ≤ (1 / 2) ^ K * M ^ 2 + ∑ k ∈ range K, 6 * M := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
        have := sum_c4_le w I hI (hpow k)
        calc _ ≤ (1 / 2 : ℝ) ^ (k + 1) * (6 * M / (1 / 2) ^ (k + 1)) :=
                mul_le_mul_of_nonneg_left this (hpow k).le
          _ = 6 * M := by field_simp
    _ ≤ M + 6 * M * K := by
        have : (1 / 2 : ℝ) ^ K * M ^ 2 ≤ M := by
          rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity)]
          nlinarith
        simp only [sum_const, card_range, nsmul_eq_mul]
        linarith
    _ ≤ _ := by nlinarith

/-! ### The second moment -/

lemma pair_count (w : ℕ → ℕ) {a0 R m l : ℕ} (ha0 : 1 ≤ a0) (hm : 0 < m) (hl : 0 < l) (hml : m ≠ l)
    (hwm : w m ≤ m ^ 2) (hwl : w l ≤ l ^ 2) (X : ℕ) :
    (((Icc 1 X).filter (fun n => HitR w a0 R n m ∧ HitR w a0 R n l)).card : ℝ) ≤
      X * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l + roomErr w m l + sameErr w R m l + sameErr w R l m) +
        4 * (w m * w l) := by
  have hdd : 0 ≤ Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l := mul_nonneg (dens_nonneg _ _) (dens_nonneg _ _)
  have h1 := sameErr_nonneg w R m l
  have h2 := sameErr_nonneg w R l m
  have hX : (0 : ℝ) ≤ X := by positivity
  have hww : (0 : ℝ) ≤ 4 * (w m * w l) := by positivity
  by_cases hroom : (Nat.gcd m l) ^ 2 ≤ max (w m) (w l)
  · have hr : roomErr w m l = pairErr w m l := by unfold roomErr; simp only [hroom, ite_true]
    rw [hr]
    have hp : 0 ≤ pairErr w m l := by unfold pairErr; positivity
    by_cases hz : w m = 0 ∨ w l = 0
    · have hempty : (Icc 1 X).filter (fun n => HitR w a0 R n m ∧ HitR w a0 R n l) = ∅ := by
        apply Finset.filter_false_of_mem
        rintro n _ ⟨⟨_, _, _, _, hb, _⟩, ⟨_, _, _, _, hb', _⟩⟩
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    · push Not at hz
      have hsub : (Icc 1 X).filter (fun n => HitR w a0 R n m ∧ HitR w a0 R n l) ⊆
          (Icc 1 X).filter (fun n => Hit w a0 n m ∧ Hit w a0 n l) := by
        intro n hn
        simp only [mem_filter] at hn ⊢
        exact ⟨hn.1, hn.2.1.hit, hn.2.2.hit⟩
      have a := count_pair_le w a0 hm hl hwm hwl X
      have b : (((Icc 1 X).filter (fun n => HitR w a0 R n m ∧ HitR w a0 R n l)).card : ℝ) ≤
          (((Icc 1 X).filter (fun n => Hit w a0 n m ∧ Hit w a0 n l)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
      have c1 : (1 : ℝ) ≤ w m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hz.1
      have c2 : (1 : ℝ) ≤ w l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hz.2
      have c3 : ((w m : ℝ) + 1) * (w l + 1) ≤ 4 * (w m * w l) := by nlinarith
      have c4 : 0 ≤ X * (sameErr w R m l + sameErr w R l m) := by positivity
      nlinarith
  · push Not at hroom
    have hr : roomErr w m l = 0 := by
      unfold roomErr; simp only [not_le.2 hroom, ite_false]
    rw [hr]
    have b1 : w m ≤ (Nat.gcd m l) ^ 2 := (le_max_left _ _).trans hroom.le
    have b2 : w l ≤ (Nat.gcd m l) ^ 2 := (le_max_right _ _).trans hroom.le
    rcases lt_or_gt_of_ne hml with h | h
    · have := count_same_le w (R := R) ha0 hm h b1 b2 X
      have : 0 ≤ X * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l + sameErr w R l m) := by positivity
      linarith
    · have := count_same_le w (R := R) ha0 hl h (by rwa [Nat.gcd_comm]) (by rwa [Nat.gcd_comm]) X
      have hf : (Icc 1 X).filter (fun n => HitR w a0 R n m ∧ HitR w a0 R n l) =
          (Icc 1 X).filter (fun n => HitR w a0 R n l ∧ HitR w a0 R n m) :=
        Finset.filter_congr (fun n _ => and_comm)
      rw [hf]
      have : 0 ≤ X * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l + sameErr w R m l) := by positivity
      linarith

/-- The number of hits discarded by the truncation, summed over the family: the second part
of (3). -/
lemma sum_loss_le (w : ℕ → ℕ) {a0 R : ℕ} (ha0 : 1 ≤ a0) (hR : 1 ≤ R) (I : Finset ℕ)
    (hI : ∀ m ∈ I, 2 ≤ m) (X : ℕ) :
    ∑ n ∈ Icc 1 X, ∑ m ∈ I, ((if Hit w a0 n m then (1 : ℝ) else 0) - zI w a0 R m n) ≤
      2 * (∑ m ∈ I, Erdos676SquareDensity.dens w m) * X / R := by
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_le_sum
  intro m hm
  refine le_trans (le_of_eq ?_) (count_loss_le w ha0 (by have := hI m hm; omega) hR X (a0 := a0))
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro n _
  unfold zI
  by_cases h1 : HitR w a0 R n m
  · simp [h1, h1.hit]
  · simp [h1]

/-- The estimate (7), as a sum over `1 ≤ n ≤ X`, with explicit constants. -/
theorem second_moment_uniform (w : ℕ → ℕ) {a0 : ℕ} (ha0 : 1 ≤ a0) (I : Finset ℕ)
    (hI : ∀ m ∈ I, 2 ≤ m) (hw : ∀ m ∈ I, w m ≤ m ^ 2) {R : ℕ} (hR : 1 ≤ R) (X : ℕ) :
    ∑ n ∈ Icc 1 X, (∑ m ∈ I, zI w a0 R m n - ∑ m ∈ I, Erdos676SquareDensity.dens w m) ^ 2 ≤
      X * ((∑ m ∈ I, Erdos676SquareDensity.dens w m) * (3 + 20 * Real.log (2 + ∑ m ∈ I, Erdos676SquareDensity.dens w m) + 2 * Real.log R) +
          4 * (∑ m ∈ I, Erdos676SquareDensity.dens w m) ^ 2 / R) + (2 * a0 + 8) * (∑ m ∈ I, (w m : ℝ)) ^ 2 := by
  set M := ∑ m ∈ I, Erdos676SquareDensity.dens w m with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun m _ => dens_nonneg w m)
  set W : ℝ := ∑ m ∈ I, (w m : ℝ) with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg (fun m _ => by positivity)
  have hMW : M ≤ W := by
    apply Finset.sum_le_sum
    intro m hm
    unfold Erdos676SquareDensity.dens
    apply div_le_self (by positivity)
    have : (2 : ℝ) ≤ m := by exact_mod_cast hI m hm
    nlinarith
  have hXr : (0 : ℝ) ≤ X := by positivity
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  set z := zI w a0 R with hz
  have h1 : ∀ m ∈ I, ∑ n ∈ Icc 1 X, z m n ≤ Erdos676SquareDensity.dens w m * X := by
    intro m hmI
    have hm : 0 < m := by have := hI m hmI; omega
    rw [hz, sum_zI]
    have hsub : (Icc 1 X).filter (fun n => HitR w a0 R n m) ⊆
        (Icc 1 X).filter (fun n => Hit w a0 n m) := by
      intro n hn; simp only [mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.hit⟩
    have a := count_hit_le w ha0 hm X
    have b : (((Icc 1 X).filter (fun n => HitR w a0 R n m)).card : ℝ) ≤
        (((Icc 1 X).filter (fun n => Hit w a0 n m)).card : ℝ) := by exact_mod_cast card_le_card hsub
    have e : (w m : ℝ) * X / (m : ℝ) ^ 2 = Erdos676SquareDensity.dens w m * X := by unfold Erdos676SquareDensity.dens; ring
    linarith
  have hsum : X * M - (a0 + 2) * W - 2 * M * X / R ≤ ∑ n ∈ Icc 1 X, ∑ m ∈ I, z m n := by
    have hl := sum_loss_le w ha0 hR I hI X
    simp only [Finset.sum_sub_distrib] at hl
    have hh : X * M - (a0 + 2) * W ≤
        ∑ n ∈ Icc 1 X, ∑ m ∈ I, (if Hit w a0 n m then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm, hM, hW, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro m hmI
      rw [Finset.sum_boole]
      have := count_hit_ge w ha0 (by have := hI m hmI; omega) (hw m hmI) X
      linarith
    linarith
  have h3 : ∀ m ∈ I, ∀ l ∈ I, ∑ n ∈ Icc 1 X, z m n * z l n ≤
      (if m = l then Erdos676SquareDensity.dens w m * X else 0) +
        X * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l + roomErr w m l + sameErr w R m l + sameErr w R l m) +
          4 * ((w m : ℝ) * (w l : ℝ)) := by
    intro m hmI l hlI
    have hm : 0 < m := by have := hI m hmI; omega
    have hl : 0 < l := by have := hI l hlI; omega
    by_cases hml : m = l
    · subst hml
      simp only [ite_true]
      have : ∑ n ∈ Icc 1 X, z m n * z m n = ∑ n ∈ Icc 1 X, z m n := by
        apply Finset.sum_congr rfl; intro n _; rw [hz]; unfold zI; split_ifs <;> simp
      rw [this]
      have := h1 m hmI
      have h5 := sameErr_nonneg w R m m
      have h6 : 0 ≤ roomErr w m m := by unfold roomErr pairErr; split_ifs <;> positivity
      have h7 := dens_nonneg w m
      have : 0 ≤ X * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w m + roomErr w m m + sameErr w R m m + sameErr w R m m) := by
        positivity
      have : (0 : ℝ) ≤ 4 * ((w m : ℝ) * (w m : ℝ)) := by positivity
      linarith
    · simp only [hml, ite_false, zero_add]
      rw [hz, sum_zI_mul]
      exact pair_count w ha0 hm hl hml (hw m hmI) (hw l hlI) X
  have hsq : ∑ n ∈ Icc 1 X, (∑ m ∈ I, z m n) ^ 2 =
      ∑ m ∈ I, ∑ l ∈ I, ∑ n ∈ Icc 1 X, z m n * z l n := by
    simp only [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m _
    rw [Finset.sum_comm]
  have hsqle : ∑ n ∈ Icc 1 X, (∑ m ∈ I, z m n) ^ 2 ≤
      X * M + X * (M ^ 2 + 20 * M * Real.log (2 + M) + 2 * ((1 + Real.log R) * M)) +
        4 * W ^ 2 := by
    rw [hsq]
    have hr := sum_roomErr_le w I hI
    have hs := sum_sameErr_le w I hI (R := R)
    have hs' : ∑ m ∈ I, ∑ l ∈ I, sameErr w R l m = ∑ m ∈ I, ∑ l ∈ I, sameErr w R m l :=
      Finset.sum_comm
    have e1 : ∑ m ∈ I, ∑ l ∈ I, (if m = l then Erdos676SquareDensity.dens w m * X else 0) = X * M := by
      rw [hM, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.sum_ite_eq]
      simp only [hm, ite_true]
      ring
    calc ∑ m ∈ I, ∑ l ∈ I, ∑ n ∈ Icc 1 X, z m n * z l n
        ≤ ∑ m ∈ I, ∑ l ∈ I, ((if m = l then Erdos676SquareDensity.dens w m * X else 0) +
          X * (Erdos676SquareDensity.dens w m * Erdos676SquareDensity.dens w l + roomErr w m l + sameErr w R m l + sameErr w R l m) +
          4 * ((w m : ℝ) * (w l : ℝ))) :=
          Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun l hl => h3 m hm l hl))
      _ = X * M + X * (M ^ 2 + ∑ m ∈ I, ∑ l ∈ I, roomErr w m l +
            2 * ∑ m ∈ I, ∑ l ∈ I, sameErr w R m l) + 4 * W ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [e1, hs', ← Finset.sum_mul, ← Finset.sum_mul, ← hM, ← hW]; ring
      _ ≤ _ := by gcongr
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
  have e5 : 2 * M * ((a0 + 2) * W) ≤ (2 * a0 + 4) * W ^ 2 := by
    have : M * W ≤ W * W := by gcongr
    have h0 : (0 : ℝ) ≤ 2 * a0 + 4 := by positivity
    nlinarith
  nlinarith

/-! ### Theorem 2 -/

/-- `C_I(n)`: the number of bases `m ∈ I` with a hit (1). -/
def hitCount (w : ℕ → ℕ) (a0 : ℕ) (I : Finset ℕ) (n : ℕ) : ℕ :=
  (I.filter (fun m => Hit w a0 n m)).card

/-- Markov's inequality for the counting measure on a finite set. -/
lemma card_filter_mul_le {ι : Type*} (Ω : Finset ι) (f : ι → ℝ) (hf : ∀ n ∈ Ω, 0 ≤ f n) (h : ℝ) :
    ((Ω.filter (fun n => h ≤ f n)).card : ℝ) * h ≤ ∑ n ∈ Ω, f n := by
  calc ((Ω.filter (fun n => h ≤ f n)).card : ℝ) * h
      = ∑ n ∈ Ω.filter (fun n => h ≤ f n), h := by simp
    _ ≤ ∑ n ∈ Ω.filter (fun n => h ≤ f n), f n :=
        Finset.sum_le_sum (fun n hn => (mem_filter.1 hn).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n hn _ => hf n hn)

lemma zI_nonneg (w : ℕ → ℕ) (a0 R m n : ℕ) : 0 ≤ zI w a0 R m n := by
  unfold zI; split_ifs <;> norm_num

lemma zI_le_hit (w : ℕ → ℕ) (a0 R m n : ℕ) :
    zI w a0 R m n ≤ if Hit w a0 n m then (1 : ℝ) else 0 := by
  unfold zI
  by_cases h : HitR w a0 R n m
  · simp [h, h.hit]
  · simp only [h, ite_false]; split_ifs <;> norm_num

/-- **Theorem 2**, the estimate (2) multiplied by `X`. The constant depends only on `a0`. -/
theorem erdos676_concentration (a0 : ℕ) (ha0 : 1 ≤ a0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℕ) (I : Finset ℕ) (w : ℕ → ℕ) (η : ℝ),
      1 ≤ X → I ⊆ Icc 2 Y → (∀ m ∈ I, w m ≤ m ^ 2) → 1 ≤ ∑ m ∈ I, Erdos676SquareDensity.dens w m →
      0 < η → η ≤ 1 →
      (((Icc 1 X).filter (fun n =>
          η * ∑ m ∈ I, Erdos676SquareDensity.dens w m ≤ |(hitCount w a0 I n : ℝ) - ∑ m ∈ I, Erdos676SquareDensity.dens w m|)).card : ℝ) ≤
        C * X / η ^ 2 * (Real.log (2 + ∑ m ∈ I, Erdos676SquareDensity.dens w m) / (∑ m ∈ I, Erdos676SquareDensity.dens w m) +
          (∑ m ∈ I, (w m : ℝ)) ^ 2 / (X * (∑ m ∈ I, Erdos676SquareDensity.dens w m) ^ 2)) := by
  refine ⟨8 * a0 + 152, by positivity, ?_⟩
  intro X Y I w η hX hIY hw hM1 hη hη1
  have hI : ∀ m ∈ I, 2 ≤ m := fun m hm => (mem_Icc.1 (hIY hm)).1
  set M := ∑ m ∈ I, Erdos676SquareDensity.dens w m with hM
  set W : ℝ := ∑ m ∈ I, (w m : ℝ) with hW
  set ℓ := Real.log (2 + M) with hℓ
  have hMpos : 0 < M := by linarith
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  set R := ⌈M⌉₊ with hR
  have hRM : M ≤ R := Nat.le_ceil M
  have hRr : (0 : ℝ) < R := by linarith
  have hR1 : 1 ≤ R := by exact_mod_cast hRr
  have hlogR : Real.log R ≤ ℓ :=
    Real.log_le_log hRr (by linarith [Nat.ceil_lt_add_one hMpos.le])
  set Z : ℕ → ℝ := fun n => ∑ m ∈ I, zI w a0 R m n with hZ
  have hC : ∀ n, (hitCount w a0 I n : ℝ) = ∑ m ∈ I, (if Hit w a0 n m then (1 : ℝ) else 0) := by
    intro n; unfold hitCount; rw [Finset.sum_boole]
  have hCZ : ∀ n, Z n ≤ hitCount w a0 I n := by
    intro n; rw [hC]; exact Finset.sum_le_sum (fun m _ => zI_le_hit w a0 R m n)
  have h2 : ∑ n ∈ Icc 1 X, (Z n - M) ^ 2 ≤ 29 * X * M * ℓ + (2 * a0 + 8) * W ^ 2 := by
    refine (second_moment_uniform w ha0 I hI hw hR1 X).trans ?_
    rw [← hM, ← hW, ← hℓ]
    have e1 : 4 * M ^ 2 / R ≤ 4 * M := by
      rw [div_le_iff₀ hRr]; nlinarith
    have e2 : M * (3 + 20 * ℓ + 2 * Real.log R) + 4 * M ^ 2 / R ≤ 29 * M * ℓ := by nlinarith
    have := mul_le_mul_of_nonneg_left e2 hXr.le
    linarith
  have h1 : ∑ n ∈ Icc 1 X, ((hitCount w a0 I n : ℝ) - Z n) ≤ 2 * X := by
    have := sum_loss_le w ha0 hR1 I hI X
    simp only [Finset.sum_sub_distrib] at this ⊢
    simp only [hC]
    refine this.trans ?_
    rw [← hM, div_le_iff₀ hRr]
    nlinarith
  have hsub : (Icc 1 X).filter (fun n => η * M ≤ |(hitCount w a0 I n : ℝ) - M|) ⊆
      (Icc 1 X).filter (fun n => (η * M / 2) ^ 2 ≤ (Z n - M) ^ 2) ∪
        (Icc 1 X).filter (fun n => η * M / 2 ≤ (hitCount w a0 I n : ℝ) - Z n) := by
    intro n hn
    simp only [mem_filter, mem_union] at hn ⊢
    by_cases hc : η * M / 2 ≤ (hitCount w a0 I n : ℝ) - Z n
    · exact Or.inr ⟨hn.1, hc⟩
    · refine Or.inl ⟨hn.1, ?_⟩
      push Not at hc
      rw [sq_le_sq, abs_of_pos (by positivity : 0 < η * M / 2)]
      have t1 := abs_add_le (Z n - M) ((hitCount w a0 I n : ℝ) - Z n)
      rw [abs_of_nonneg (sub_nonneg.2 (hCZ n)),
        show Z n - M + ((hitCount w a0 I n : ℝ) - Z n) = hitCount w a0 I n - M by ring] at t1
      linarith [hn.2]
  have hcard : (((Icc 1 X).filter (fun n => η * M ≤ |(hitCount w a0 I n : ℝ) - M|)).card : ℝ) ≤
      (((Icc 1 X).filter (fun n => (η * M / 2) ^ 2 ≤ (Z n - M) ^ 2)).card : ℝ) +
        (((Icc 1 X).filter (fun n => η * M / 2 ≤ (hitCount w a0 I n : ℝ) - Z n)).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have a1 := (card_filter_mul_le (Icc 1 X) (fun n => (Z n - M) ^ 2) (fun n _ => sq_nonneg _)
    ((η * M / 2) ^ 2)).trans h2
  have a2 := (card_filter_mul_le (Icc 1 X) (fun n => (hitCount w a0 I n : ℝ) - Z n)
    (fun n _ => sub_nonneg.2 (hCZ n)) (η * M / 2)).trans h1
  rw [← le_div_iff₀ (by positivity)] at a1 a2
  refine (hcard.trans (add_le_add a1 a2)).trans ?_
  have e1 : (29 * X * M * ℓ + (2 * a0 + 8) * W ^ 2) / (η * M / 2) ^ 2 =
      1 / η ^ 2 * (116 * (X * ℓ / M) + (8 * a0 + 32) * (W ^ 2 / M ^ 2)) := by
    field_simp; ring
  have e2 : 2 * X / (η * M / 2) ≤ 1 / η ^ 2 * (4 * (X * ℓ / M)) := by
    have : 2 * X / (η * M / 2) = 1 / η ^ 2 * (4 * (X * η / M)) := by field_simp; ring
    rw [this]
    gcongr
    linarith
  have e3 : (8 * a0 + 152) * X / η ^ 2 * (ℓ / M + W ^ 2 / (X * M ^ 2)) =
      1 / η ^ 2 * ((8 * a0 + 152) * (X * ℓ / M) + (8 * a0 + 152) * (W ^ 2 / M ^ 2)) := by
    field_simp
  rw [e1, e3]
  refine (add_le_add le_rfl e2).trans ?_
  rw [← mul_add]
  have p1 : 0 ≤ X * ℓ / M := by positivity
  have p2 : 0 ≤ W ^ 2 / M ^ 2 := by positivity
  have p3 : (0 : ℝ) ≤ a0 := by positivity
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith [mul_nonneg p3 p1]

/-- Theorem 2 with `W ≤ Y ^ 2 M` inserted: the last error term becomes `Y ^ 4 / X`. -/
theorem erdos676_concentration_cutoff (a0 : ℕ) (ha0 : 1 ≤ a0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℕ) (I : Finset ℕ) (w : ℕ → ℕ) (η : ℝ),
      1 ≤ X → I ⊆ Icc 2 Y → (∀ m ∈ I, w m ≤ m ^ 2) → 1 ≤ ∑ m ∈ I, Erdos676SquareDensity.dens w m →
      0 < η → η ≤ 1 →
      (((Icc 1 X).filter (fun n =>
          η * ∑ m ∈ I, Erdos676SquareDensity.dens w m ≤ |(hitCount w a0 I n : ℝ) - ∑ m ∈ I, Erdos676SquareDensity.dens w m|)).card : ℝ) ≤
        C * X / η ^ 2 * (Real.log (2 + ∑ m ∈ I, Erdos676SquareDensity.dens w m) / (∑ m ∈ I, Erdos676SquareDensity.dens w m) +
          (Y : ℝ) ^ 4 / X) := by
  obtain ⟨C, hC, h⟩ := erdos676_concentration a0 ha0
  refine ⟨C, hC, ?_⟩
  intro X Y I w η hX hIY hw hM1 hη hη1
  refine (h X Y I w η hX hIY hw hM1 hη hη1).trans ?_
  set M := ∑ m ∈ I, Erdos676SquareDensity.dens w m with hM
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hW : ∑ m ∈ I, (w m : ℝ) ≤ (Y : ℝ) ^ 2 * M := by
    rw [hM, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    obtain ⟨h2, hY⟩ := mem_Icc.1 (hIY hm)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hmY : (m : ℝ) ≤ Y := by exact_mod_cast hY
    unfold Erdos676SquareDensity.dens
    rw [mul_div_assoc', le_div_iff₀ (by positivity), mul_comm]
    gcongr
  have hW0 : 0 ≤ ∑ m ∈ I, (w m : ℝ) := Finset.sum_nonneg (fun m _ => by positivity)
  gcongr C * X / η ^ 2 * (_ + ?_)
  rw [div_le_div_iff₀ (by positivity) hXr]
  calc (∑ m ∈ I, (w m : ℝ)) ^ 2 * X ≤ ((Y : ℝ) ^ 2 * M) ^ 2 * X := by gcongr
    _ = _ := by ring

/-! ### The maximal inequality -/

/-- Dyadic chaining: the increment of `F` over `[0, t)`, `t ≤ 2 ^ J`, is a sum of at most `J + 1`
increments over dyadic blocks. -/
lemma dyadic_chain (F : ℕ → ℝ) {J t : ℕ} (ht : t ≤ 2 ^ J) :
    (F t - F 0) ^ 2 ≤ (J + 1) * ∑ l ∈ range (J + 1), ∑ q ∈ range (2 ^ (J - l)),
      (F ((q + 1) * 2 ^ l) - F (q * 2 ^ l)) ^ 2 := by
  set G : ℕ → ℝ := fun l => F (t / 2 ^ l * 2 ^ l) with hG
  have htel : F t - F 0 = ∑ l ∈ range (J + 1), (G l - G (l + 1)) := by
    rw [Finset.sum_range_sub', hG]
    have : t / 2 ^ (J + 1) = 0 := by
      apply Nat.div_eq_of_lt
      have : 2 ^ J < 2 ^ (J + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    simp [this]
  rw [htel]
  have hcs := sq_sum_le_card_mul_sum_sq (s := range (J + 1)) (f := fun l => G l - G (l + 1))
  rw [card_range] at hcs
  push_cast at hcs
  refine hcs.trans ?_
  gcongr with l hl
  have hlJ : l ≤ J := by simp only [mem_range] at hl; omega
  have hnn : ∀ q ∈ range (2 ^ (J - l)), 0 ≤ (F ((q + 1) * 2 ^ l) - F (q * 2 ^ l)) ^ 2 :=
    fun q _ => sq_nonneg _
  have hdiv : t / 2 ^ (l + 1) = t / 2 ^ l / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have hle : t / 2 ^ l ≤ 2 ^ (J - l) := by
    apply Nat.div_le_of_le_mul
    rwa [← pow_add, Nat.add_sub_cancel' hlJ]
  simp only [hG]
  rw [hdiv]
  set s := t / 2 ^ l with hs
  rcases Nat.even_or_odd' s with ⟨q, hq | hq⟩
  · have e : s / 2 * 2 ^ (l + 1) = s * 2 ^ l := by
      rw [show s / 2 = q by omega, hq]; ring
    rw [e, sub_self]
    simpa using Finset.sum_nonneg hnn
  · have e : s / 2 * 2 ^ (l + 1) = (2 * q) * 2 ^ l := by
      rw [show s / 2 = q by omega]; ring
    rw [e, hq]
    exact Finset.single_le_sum hnn (mem_range.2 (by omega))

/-- The maximal inequality. The terms `i < N` have means `d i ∈ [0, 1]` of total mass at most
`2 ^ j`, and every consecutive block has second moment at most `V` times its mass plus `E`. -/
lemma maximal_inequality {ι : Type*} (Ω : Finset ι) (z : ℕ → ι → ℝ) (d : ℕ → ℝ) {N j : ℕ}
    {V E H : ℝ} (hz : ∀ i n, 0 ≤ z i n) (hd0 : ∀ i, 0 ≤ d i) (hd1 : ∀ i < N, d i ≤ 1)
    (hmass : ∑ i ∈ range N, d i ≤ 2 ^ j) (hV : 0 ≤ V) (hE : 0 ≤ E) (hH : 0 < H)
    (hblock : ∀ a b, a ≤ b → b ≤ N →
      ∑ n ∈ Ω, (∑ i ∈ Ico a b, z i n - ∑ i ∈ Ico a b, d i) ^ 2 ≤ V * ∑ i ∈ Ico a b, d i + E) :
    ((Ω.filter (fun n => ∃ k ≤ N,
        H + 2 ≤ |∑ i ∈ range k, z i n - ∑ i ∈ range k, d i|)).card : ℝ) * H ^ 2 ≤
      (j + 2) ^ 2 * (V * 2 ^ j + 2 ^ (j + 1) * E) := by
  set S : ℕ → ℝ := fun k => ∑ i ∈ range k, d i with hS
  have hSmono : Monotone S := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset_of_nonneg (range_mono hab) (fun i _ _ => hd0 i)
  have hS0 : S 0 = 0 := by simp [hS]
  have hSnn : ∀ k, 0 ≤ S k := fun k => Finset.sum_nonneg (fun i _ => hd0 i)
  -- `p t` is the first cutoff at which bin `t` starts
  have hex : ∀ t : ℕ, ∃ k, N ≤ k ∨ (t : ℝ) ≤ S k := fun t => ⟨N, Or.inl le_rfl⟩
  set p : ℕ → ℕ := fun t => Nat.find (hex t) with hp
  have hpN : ∀ t, p t ≤ N := fun t => Nat.find_min' (hex t) (Or.inl le_rfl)
  have hpspec : ∀ t, N ≤ p t ∨ (t : ℝ) ≤ S (p t) := fun t => Nat.find_spec (hex t)
  have hpmono : Monotone p := by
    intro s t hst
    apply Nat.find_min' (hex s)
    rcases hpspec t with h | h
    · exact Or.inl h
    · right
      have : (s : ℝ) ≤ t := by exact_mod_cast hst
      linarith
  have hp0 : p 0 = 0 := by
    have : p 0 ≤ 0 := Nat.find_min' (hex 0) (Or.inr (by simp [hS0]))
    omega
  set J := j + 1 with hJ
  set F : ι → ℕ → ℝ := fun n t => ∑ i ∈ range (p t), z i n - S (p t) with hF
  have hF0 : ∀ n, F n 0 = 0 := by intro n; simp [hF, hp0, hS0]
  set Q : ι → ℝ := fun n => (J + 1) * ∑ l ∈ range (J + 1), ∑ q ∈ range (2 ^ (J - l)),
      (F n ((q + 1) * 2 ^ l) - F n (q * 2 ^ l)) ^ 2 with hQ
  have hQ0 : ∀ n, 0 ≤ Q n := by
    intro n
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun q _ => sq_nonneg _)
  have hchain : ∀ n t, t ≤ 2 ^ J → (F n t) ^ 2 ≤ Q n := by
    intro n t ht
    have := dyadic_chain (F n) ht
    rwa [hF0, sub_zero] at this
  -- a large discrepancy forces a large value at a bin boundary
  have hsub : Ω.filter (fun n => ∃ k ≤ N, H + 2 ≤ |∑ i ∈ range k, z i n - ∑ i ∈ range k, d i|) ⊆
      Ω.filter (fun n => H ^ 2 ≤ Q n) := by
    intro n hn
    simp only [mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    obtain ⟨k, hkN, hk⟩ := hn.2
    by_contra hcon
    push Not at hcon
    have hsmall : ∀ t ≤ 2 ^ J, |F n t| < H := by
      intro t ht
      exact abs_lt_of_sq_lt_sq (lt_of_le_of_lt (hchain n t ht) hcon) hH.le
    set t := ⌊S k⌋₊ with ht
    have htk : (t : ℝ) ≤ S k := Nat.floor_le (hSnn k)
    have hkt : S k < t + 1 := Nat.lt_floor_add_one (S k)
    have hSk : S k ≤ 2 ^ j := (hSmono hkN).trans hmass
    have htj : t ≤ 2 ^ j := by
      have : (t : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h2j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hJ2 : 2 ^ J = 2 * 2 ^ j := by rw [hJ, pow_succ]; ring
    have h1 := hsmall t (by omega)
    have h2 := hsmall (t + 1) (by omega)
    have hpk : p t ≤ k := Nat.find_min' (hex t) (Or.inr htk)
    have hkp : k ≤ p (t + 1) := by
      by_contra hc
      push Not at hc
      rcases hpspec (t + 1) with h | h
      · omega
      · have := hSmono hc.le
        push_cast at h
        linarith
    have hlow : (t : ℝ) ≤ S (p t) := by
      rcases hpspec t with h | h
      · have : p t = k := by omega
        rw [this]; exact htk
      · exact h
    have hup : S (p (t + 1)) ≤ t + 2 := by
      rcases Nat.eq_zero_or_pos (p (t + 1)) with h | h
      · rw [h, hS0]; positivity
      · have hm := Nat.find_min (hex (t + 1)) (m := p (t + 1) - 1) (by
          change p (t + 1) - 1 < p (t + 1); omega)
        push Not at hm
        have hs : S (p (t + 1)) = S (p (t + 1) - 1) + d (p (t + 1) - 1) := by
          conv_lhs => rw [show p (t + 1) = p (t + 1) - 1 + 1 by omega]
          simp only [hS]; rw [Finset.sum_range_succ]
        have := hd1 _ hm.1
        have h3 := hm.2
        push_cast at h3
        linarith
    have z1 : ∑ i ∈ range (p t), z i n ≤ ∑ i ∈ range k, z i n :=
      Finset.sum_le_sum_of_subset_of_nonneg (range_mono hpk) (fun i _ _ => hz i n)
    have z2 : ∑ i ∈ range k, z i n ≤ ∑ i ∈ range (p (t + 1)), z i n :=
      Finset.sum_le_sum_of_subset_of_nonneg (range_mono hkp) (fun i _ _ => hz i n)
    rw [abs_lt] at h1 h2
    simp only [hF] at h1 h2
    have : |∑ i ∈ range k, z i n - S k| < H + 2 := by
      rw [abs_lt]; constructor <;> linarith [h1.1, h2.2]
    exact absurd hk (not_le.2 this)
  have hinc : ∀ n, ∀ s t, s ≤ t → F n t - F n s =
      ∑ i ∈ Ico (p s) (p t), z i n - ∑ i ∈ Ico (p s) (p t), d i := by
    intro n s t hst
    rw [Finset.sum_Ico_eq_sub _ (hpmono hst), Finset.sum_Ico_eq_sub _ (hpmono hst)]
    simp only [hF, hS]; ring
  have hlevel : ∀ l ∈ range (J + 1), ∑ q ∈ range (2 ^ (J - l)),
      ∑ n ∈ Ω, (F n ((q + 1) * 2 ^ l) - F n (q * 2 ^ l)) ^ 2 ≤ V * 2 ^ j + 2 ^ J * E := by
    intro l _
    have hq : ∀ q, q * 2 ^ l ≤ (q + 1) * 2 ^ l := fun q => Nat.mul_le_mul_right _ (by omega)
    calc _ ≤ ∑ q ∈ range (2 ^ (J - l)),
          (V * (S (p ((q + 1) * 2 ^ l)) - S (p (q * 2 ^ l))) + E) := by
          apply Finset.sum_le_sum
          intro q _
          simp only [hinc _ _ _ (hq q)]
          have := hblock _ _ (hpmono (hq q)) (hpN _)
          rw [Finset.sum_Ico_eq_sub d (hpmono (hq q))] at this ⊢
          exact this
      _ = V * S (p (2 ^ (J - l) * 2 ^ l)) + 2 ^ (J - l) * E := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_range_sub (fun q => S (p (q * 2 ^ l)))]
          simp [hp0, hS0]
      _ ≤ _ := by
          have a1 : S (p (2 ^ (J - l) * 2 ^ l)) ≤ 2 ^ j := (hSmono (hpN _)).trans hmass
          have a2 : (2 : ℝ) ^ (J - l) ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) (by omega)
          gcongr
  have hsumQ : ∑ n ∈ Ω, Q n ≤ (j + 2) ^ 2 * (V * 2 ^ j + 2 ^ J * E) := by
    calc ∑ n ∈ Ω, Q n = (J + 1) * ∑ l ∈ range (J + 1), ∑ q ∈ range (2 ^ (J - l)),
          ∑ n ∈ Ω, (F n ((q + 1) * 2 ^ l) - F n (q * 2 ^ l)) ^ 2 := by
          simp only [hQ]
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ ≤ (J + 1) * ∑ l ∈ range (J + 1), (V * 2 ^ j + 2 ^ J * E) := by
          gcongr with l hl
          exact hlevel l hl
      _ = _ := by
          rw [Finset.sum_const, card_range, nsmul_eq_mul, hJ]; push_cast; ring
  calc _ ≤ ((Ω.filter (fun n => H ^ 2 ≤ Q n)).card : ℝ) * H ^ 2 := by
        gcongr
    _ ≤ ∑ n ∈ Ω, Q n := card_filter_mul_le Ω Q (fun n _ => hQ0 n) _
    _ ≤ _ := hsumQ

/-! ### The finite maximal estimate for the hits -/

/-- The bound for the discrepancy along a finite prefix of an arbitrary sequence of distinct
bases, counted over `1 ≤ n ≤ X`. The last term does not depend on `X`. -/
lemma prefix_count_le (w b : ℕ → ℕ) {N j : ℕ} {H : ℝ} (hb : Set.InjOn b (range N : Finset ℕ))
    (hb2 : ∀ i < N, 2 ≤ b i) (hw : ∀ i < N, w (b i) ≤ b i ^ 2)
    (hmass : ∑ i ∈ range N, Erdos676SquareDensity.dens w (b i) ≤ 2 ^ j) (hH : 0 < H) :
    ∃ K : ℝ, ∀ X : ℕ, (((Icc 1 X).filter (fun n => ∃ k ≤ N, 2 * H + 2 ≤
      |∑ i ∈ range k, (if Hit w 1 n (b i) then (1 : ℝ) else 0) -
        ∑ i ∈ range k, Erdos676SquareDensity.dens w (b i)|)).card : ℝ) ≤
      X * (256 * (j + 1) ^ 3 * 2 ^ j / H ^ 2 + 2 / H) + K := by
  set R := 2 ^ j with hR
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  have hRr : (R : ℝ) = 2 ^ j := by rw [hR]; push_cast; rfl
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1
  set W : ℝ := ∑ i ∈ range N, (w (b i) : ℝ) with hW
  refine ⟨(j + 2) ^ 2 * (2 ^ (j + 1) * (10 * W ^ 2)) / H ^ 2, fun X => ?_⟩
  have hXr : (0 : ℝ) ≤ X := by positivity
  have hd0 : ∀ i, 0 ≤ Erdos676SquareDensity.dens w (b i) := fun i => dens_nonneg _ _
  have hd1 : ∀ i < N, Erdos676SquareDensity.dens w (b i) ≤ 1 := by
    intro i hi
    have : 0 < b i := by have := hb2 i hi; omega
    unfold Erdos676SquareDensity.dens
    rw [div_le_one (by positivity)]
    exact_mod_cast hw i hi
  have hblock : ∀ s t, s ≤ t → t ≤ N →
      ∑ n ∈ Icc 1 X, (∑ i ∈ Ico s t, zI w 1 R (b i) n - ∑ i ∈ Ico s t, Erdos676SquareDensity.dens w (b i)) ^ 2 ≤
        (64 * (j + 1) * X) * ∑ i ∈ Ico s t, Erdos676SquareDensity.dens w (b i) + 10 * W ^ 2 := by
    intro s t _ htN
    have hsubN : Ico s t ⊆ range N := fun i hi => by
      simp only [mem_Ico, mem_range] at hi ⊢; omega
    have hinj : Set.InjOn b (Ico s t : Finset ℕ) := hb.mono (by exact_mod_cast hsubN)
    have hIm : ∀ m ∈ (Ico s t).image b, 2 ≤ m ∧ w m ≤ m ^ 2 := by
      intro m hm
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hm
      have := mem_range.1 (hsubN hi)
      exact ⟨hb2 i this, hw i this⟩
    have h := second_moment_uniform w le_rfl ((Ico s t).image b) (fun m hm => (hIm m hm).1)
      (fun m hm => (hIm m hm).2) hR1 X
    simp only [Finset.sum_image hinj] at h
    refine h.trans ?_
    set B := ∑ i ∈ Ico s t, Erdos676SquareDensity.dens w (b i) with hB
    have hB0 : 0 ≤ B := Finset.sum_nonneg (fun i _ => hd0 i)
    have hBR : B ≤ R := by
      rw [hRr]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsubN (fun i _ _ => hd0 i)).trans hmass
    have hWle : ∑ i ∈ Ico s t, (w (b i) : ℝ) ≤ W :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubN (fun i _ _ => by positivity)
    have hW0 : 0 ≤ ∑ i ∈ Ico s t, (w (b i) : ℝ) := Finset.sum_nonneg (fun i _ => by positivity)
    have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlR : Real.log R ≤ j := by
      rw [hRr, Real.log_pow]
      have : (0 : ℝ) ≤ j := by positivity
      nlinarith
    have hlB : Real.log (2 + B) ≤ j + 2 := by
      have h1 : 2 + B ≤ 2 ^ (j + 2) := by
        have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        rw [hRr] at hBR
        rw [pow_add]; linarith
      have h2 := Real.log_le_log (by linarith) h1
      rw [Real.log_pow] at h2
      push_cast at h2
      have : (0 : ℝ) ≤ j := by positivity
      nlinarith
    have e1 : 4 * B ^ 2 / R ≤ 4 * B := by
      rw [div_le_iff₀ hRpos]; nlinarith
    have e2 : B * (3 + 20 * Real.log (2 + B) + 2 * Real.log R) + 4 * B ^ 2 / R ≤
        64 * (j + 1) * B := by
      have hj : (0 : ℝ) ≤ j := by positivity
      have : B * (3 + 20 * Real.log (2 + B) + 2 * Real.log R) ≤
          B * (3 + 20 * (j + 2) + 2 * j) := by gcongr
      nlinarith [mul_nonneg hB0 hj]
    calc _ ≤ X * (64 * (j + 1) * B) + (2 * (1 : ℕ) + 8) * W ^ 2 := by gcongr
      _ = _ := by push_cast; ring
  have hmaxi := maximal_inequality (Icc 1 X) (fun i n => zI w 1 R (b i) n)
    (fun i => Erdos676SquareDensity.dens w (b i)) (fun i n => zI_nonneg _ _ _ _ _) hd0 hd1 hmass
    (V := 64 * (j + 1) * X) (E := 10 * W ^ 2) (by positivity) (by positivity) hH hblock
  -- the discarded hits
  set loss : ℕ → ℝ := fun n =>
    ∑ i ∈ range N, ((if Hit w 1 n (b i) then (1 : ℝ) else 0) - zI w 1 R (b i) n) with hloss
  have hloss0 : ∀ n, 0 ≤ loss n := fun n =>
    Finset.sum_nonneg (fun i _ => sub_nonneg.2 (zI_le_hit _ _ _ _ _))
  have hlossX : ∑ n ∈ Icc 1 X, loss n ≤ 2 * X := by
    have h := sum_loss_le w (a0 := 1) le_rfl hR1 ((range N).image b) (by
      intro m hm
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hm
      exact hb2 i (mem_range.1 hi)) X
    simp only [Finset.sum_image hb] at h
    refine h.trans ?_
    rw [div_le_iff₀ hRpos, hRr]
    have := mul_le_mul_of_nonneg_right hmass hXr
    linarith
  have hmark := (card_filter_mul_le (Icc 1 X) loss (fun n _ => hloss0 n) H).trans hlossX
  have hsub : (Icc 1 X).filter (fun n => ∃ k ≤ N, 2 * H + 2 ≤
      |∑ i ∈ range k, (if Hit w 1 n (b i) then (1 : ℝ) else 0) -
        ∑ i ∈ range k, Erdos676SquareDensity.dens w (b i)|) ⊆
      (Icc 1 X).filter (fun n => ∃ k ≤ N, H + 2 ≤
        |∑ i ∈ range k, zI w 1 R (b i) n - ∑ i ∈ range k, Erdos676SquareDensity.dens w (b i)|) ∪
      (Icc 1 X).filter (fun n => H ≤ loss n) := by
    intro n hn
    simp only [mem_filter, mem_union] at hn ⊢
    obtain ⟨hnX, k, hkN, hk⟩ := hn
    by_cases hc : H ≤ loss n
    · exact Or.inr ⟨hnX, hc⟩
    · refine Or.inl ⟨hnX, k, hkN, ?_⟩
      push Not at hc
      set l := ∑ i ∈ range k, ((if Hit w 1 n (b i) then (1 : ℝ) else 0) - zI w 1 R (b i) n) with hl
      have hl0 : 0 ≤ l := Finset.sum_nonneg (fun i _ => sub_nonneg.2 (zI_le_hit _ _ _ _ _))
      have hll : l ≤ loss n := Finset.sum_le_sum_of_subset_of_nonneg (range_mono hkN)
        (fun i _ _ => sub_nonneg.2 (zI_le_hit _ _ _ _ _))
      have e : ∑ i ∈ range k, (if Hit w 1 n (b i) then (1 : ℝ) else 0) -
          ∑ i ∈ range k, Erdos676SquareDensity.dens w (b i) =
          (∑ i ∈ range k, zI w 1 R (b i) n - ∑ i ∈ range k, Erdos676SquareDensity.dens w (b i)) + l := by
        rw [hl, Finset.sum_sub_distrib]; ring
      rw [e] at hk
      have := hk.trans (abs_add_le _ _)
      rw [abs_of_nonneg hl0] at this
      linarith
  have hcard : (((Icc 1 X).filter (fun n => ∃ k ≤ N, 2 * H + 2 ≤
      |∑ i ∈ range k, (if Hit w 1 n (b i) then (1 : ℝ) else 0) -
        ∑ i ∈ range k, Erdos676SquareDensity.dens w (b i)|)).card : ℝ) ≤
      (((Icc 1 X).filter (fun n => ∃ k ≤ N, H + 2 ≤
        |∑ i ∈ range k, zI w 1 R (b i) n - ∑ i ∈ range k, Erdos676SquareDensity.dens w (b i)|)).card : ℝ) +
      (((Icc 1 X).filter (fun n => H ≤ loss n)).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  rw [← le_div_iff₀ (by positivity)] at hmaxi hmark
  refine (hcard.trans (add_le_add hmaxi hmark)).trans ?_
  have hj2 : ((j : ℝ) + 2) ^ 2 ≤ 4 * (j + 1) ^ 2 := by
    have : (0 : ℝ) ≤ j := by positivity
    nlinarith
  calc (j + 2) ^ 2 * (64 * (j + 1) * X * 2 ^ j + 2 ^ (j + 1) * (10 * W ^ 2)) / H ^ 2 + 2 * X / H
      = ((j : ℝ) + 2) ^ 2 * (64 * (j + 1) * X * 2 ^ j / H ^ 2) + 2 * X / H +
          (j + 2) ^ 2 * (2 ^ (j + 1) * (10 * W ^ 2)) / H ^ 2 := by ring
    _ ≤ 4 * (j + 1) ^ 2 * (64 * (j + 1) * X * 2 ^ j / H ^ 2) + 2 * X / H +
          (j + 2) ^ 2 * (2 ^ (j + 1) * (10 * W ^ 2)) / H ^ 2 := by gcongr
    _ = _ := by ring

/-- A periodic predicate has `Q` times its number of solutions modulo `L` in `1, …, L * Q`. -/
lemma card_periodic (P : ℕ → Prop) [DecidablePred P] {L : ℕ} (hP : Function.Periodic P L) (Q : ℕ) :
    ((Icc 1 (L * Q)).filter P).card = Q * ((range L).filter P).card := by
  have e : ∀ n, Icc 1 n = Ico 1 (1 + n) := fun n => by ext; simp only [mem_Icc, mem_Ico]; omega
  rw [e]
  induction Q with
  | zero => simp
  | succ Q ih =>
    have hu : Ico 1 (1 + L * (Q + 1)) = Ico 1 (1 + L * Q) ∪ Ico (1 + L * Q) (1 + L * Q + L) := by
      rw [Ico_union_Ico_eq_Ico (by omega) (by omega)]; congr 1; ring
    rw [hu, filter_union, card_union_of_disjoint
      (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)), ih,
      Nat.filter_Ico_card_eq_of_periodic _ _ _ hP, Nat.count_eq_card_filter_range]
    ring

/-- The finite maximal estimate for the residue tests `r mod (b i) ^ 2 < w (b i)`, for `r` uniform
modulo any common multiple `L` of the squares. -/
theorem residue_maximal (w b : ℕ → ℕ) {N j L : ℕ} {H : ℝ}
    (hb : Set.InjOn b (range N : Finset ℕ))
    (hb2 : ∀ i < N, 2 ≤ b i) (hw : ∀ i < N, w (b i) ≤ b i ^ 2)
    (hmass : ∑ i ∈ range N, Erdos676SquareDensity.dens w (b i) ≤ 2 ^ j) (hH : 0 < H) (hL : 0 < L)
    (hdvd : ∀ i < N, b i ^ 2 ∣ L) :
    (((range L).filter (fun r => ∃ k ≤ N, 2 * H + 2 ≤
      |∑ i ∈ range k, (if r % b i ^ 2 < w (b i) then (1 : ℝ) else 0) -
        ∑ i ∈ range k, Erdos676SquareDensity.dens w (b i)|)).card : ℝ) ≤
      L * (256 * (j + 1) ^ 3 * 2 ^ j / H ^ 2 + 2 / H) := by
  set P : ℕ → Prop := fun r => ∃ k ≤ N, 2 * H + 2 ≤
      |∑ i ∈ range k, (if r % b i ^ 2 < w (b i) then (1 : ℝ) else 0) -
        ∑ i ∈ range k, Erdos676SquareDensity.dens w (b i)| with hPdef
  set c := 256 * ((j : ℝ) + 1) ^ 3 * 2 ^ j / H ^ 2 + 2 / H with hc
  obtain ⟨K, hK⟩ := prefix_count_le w b hb hb2 hw hmass hH
  have hper : Function.Periodic P L := by
    intro r
    simp only [hPdef]
    apply propext
    refine exists_congr fun k => and_congr_right fun hk => ?_
    have : ∀ i ∈ range k, (if (r + L) % b i ^ 2 < w (b i) then (1 : ℝ) else 0) =
        if r % b i ^ 2 < w (b i) then (1 : ℝ) else 0 := by
      intro i hi
      obtain ⟨q, hq⟩ := hdvd i (by have := mem_range.1 hi; omega)
      rw [hq, Nat.add_mul_mod_self_left]
    rw [Finset.sum_congr rfl this]
  have hQ : ∀ Q : ℕ, (Q : ℝ) * ((range L).filter P).card ≤ Q * (L * c) + (K + L) := by
    intro Q
    have hsub : (Icc 1 (L * Q)).filter P ⊆ (Icc 1 (L * Q)).filter (fun n => ∃ k ≤ N, 2 * H + 2 ≤
        |∑ i ∈ range k, (if Hit w 1 n (b i) then (1 : ℝ) else 0) -
          ∑ i ∈ range k, Erdos676SquareDensity.dens w (b i)|) ∪ range L := by
      intro n hn
      simp only [mem_filter, mem_union, mem_range] at hn ⊢
      by_cases hnL : n < L
      · exact Or.inr hnL
      · refine Or.inl ⟨hn.1, ?_⟩
        obtain ⟨k, hkN, hk⟩ := hn.2
        refine ⟨k, hkN, ?_⟩
        have : ∀ i ∈ range k, (if Hit w 1 n (b i) then (1 : ℝ) else 0) =
            if n % b i ^ 2 < w (b i) then (1 : ℝ) else 0 := by
          intro i hi
          have hiN : i < N := by have := mem_range.1 hi; omega
          have h1 := Nat.le_of_dvd hL (hdvd i hiN)
          simp only [hit_iff_mod (a0 := 1) (by have := hb2 i hiN; omega) (hw i hiN)
            (by omega : 1 * b i ^ 2 ≤ n)]
        rw [Finset.sum_congr rfl this]
        exact hk
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_periodic P hper Q, card_range] at h1
    have h2 := (Nat.cast_le (α := ℝ)).2 h1
    push_cast at h2
    have h3 := hK (L * Q)
    push_cast at h3
    linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨Q, hQ'⟩ := exists_nat_gt ((K + L) / ((((range L).filter P).card : ℝ) - L * c))
  rw [div_lt_iff₀ (by linarith)] at hQ'
  have := hQ Q
  linarith

/-! ### The Borel–Cantelli step -/

/-- An eventual bound becomes a bound for every index if the two sides vanish together. -/
lemma exists_bound_all {f g : ℕ → ℝ} {K₁ : ℝ} (hK : 0 ≤ K₁) (hf : ∀ n, 0 ≤ f n)
    (hg : ∀ n, 0 ≤ g n) (hfg : ∀ n, g n = 0 → f n = 0) (h : ∀ᶠ n in atTop, f n ≤ K₁ * g n) :
    ∃ K, ∀ n, f n ≤ K * g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hs : 0 ≤ ∑ i ∈ range N, f i / g i :=
    Finset.sum_nonneg fun i _ => div_nonneg (hf i) (hg i)
  refine ⟨K₁ + ∑ i ∈ range N, f i / g i, fun n => ?_⟩
  rcases (hg n).eq_or_lt with h0 | h0
  · rw [hfg n h0.symm, ← h0]; simp
  by_cases hn : N ≤ n
  · have := hN n hn
    nlinarith
  · have h1 : f n / g n ≤ ∑ i ∈ range N, f i / g i :=
      Finset.single_le_sum (f := fun i => f i / g i)
        (fun i _ => div_nonneg (hf i) (hg i)) (mem_range.2 (by omega))
    rw [div_le_iff₀ h0] at h1
    nlinarith

/-- The strong law from the maximal estimate over prefixes of mass at most `2 ^ j`. -/
theorem strong_law_of_maximal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : ℕ → Ω → Prop)
    [∀ i, DecidablePred (A i)] (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hA : ∀ i, d i = 0 → ∀ ω, ¬ A i ω)
    (hS : Tendsto (fun N => ∑ i ∈ range N, d i) atTop atTop)
    (hmax : ∀ (j N : ℕ) (H : ℝ), 0 < H → ∑ i ∈ range N, d i ≤ 2 ^ j →
      μ {ω | ∃ k ≤ N, 2 * H + 3 ≤
        |∑ i ∈ range k, (if A i ω then (1 : ℝ) else 0) - ∑ i ∈ range k, d i|} ≤
        ENNReal.ofReal (256 * (j + 1) ^ 3 * 2 ^ j / H ^ 2 + 3 / H))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ K : ℝ, ∀ N : ℕ,
      |∑ i ∈ range N, (if A i ω then (1 : ℝ) else 0) - ∑ i ∈ range N, d i| ≤
        K * (√(∑ i ∈ range N, d i) * Real.log (2 + ∑ i ∈ range N, d i) ^ (2 + ε)) := by
  set S : ℕ → ℝ := fun k => ∑ i ∈ range k, d i with hSdef
  have hSmono : Monotone S := fun a b hab =>
    Finset.sum_le_sum_of_subset_of_nonneg (range_mono hab) (fun i _ _ => hd i)
  have hSnn : ∀ k, 0 ≤ S k := fun k => Finset.sum_nonneg (fun i _ => hd i)
  have hpre : ∀ j : ℕ, ∃ N, S N ≤ 2 ^ j ∧ ∀ n, S n ≤ 2 ^ j → n ≤ N := by
    intro j
    obtain ⟨N0, hN0⟩ := (hS.eventually_gt_atTop ((2 : ℝ) ^ j)).exists
    have hle : ∀ n, S n ≤ 2 ^ j → n ≤ N0 := by
      intro n hn
      by_contra hc
      push Not at hc
      have := hSmono hc.le
      simp only [hSdef] at this hn
      linarith
    refine ⟨Nat.findGreatest (fun n => S n ≤ 2 ^ j) N0, ?_, ?_⟩
    · exact Nat.findGreatest_spec (P := fun n => S n ≤ 2 ^ j) (Nat.zero_le N0) (by simp [hSdef])
    · intro n hn
      exact Nat.le_findGreatest (hle n hn) hn
  choose T hT1 hT2 using hpre
  set H : ℕ → ℝ := fun j => √(2 ^ j) * ((j : ℝ) + 1) ^ (2 + ε) with hHdef
  have hH1 : ∀ j, 1 ≤ H j := by
    intro j
    have a : 1 ≤ √((2 : ℝ) ^ j) := Real.one_le_sqrt.2 (one_le_pow₀ (by norm_num))
    have b : 1 ≤ ((j : ℝ) + 1) ^ (2 + ε) :=
      Real.one_le_rpow (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) (by linarith)
    exact one_le_mul_of_one_le_of_one_le a b
  set Bad : ℕ → Set Ω := fun j => {ω | ∃ k ≤ T j, 2 * H j + 3 ≤
        |∑ i ∈ range k, (if A i ω then (1 : ℝ) else 0) - ∑ i ∈ range k, d i|} with hBad
  set g : ℕ → ℝ := fun j =>
    256 * (((j + 1 : ℕ) : ℝ) ^ (1 + 2 * ε))⁻¹ + 3 * (((j + 1 : ℕ) : ℝ) ^ (2 + ε))⁻¹ with hg
  have hgs : Summable g := by
    have a := (summable_nat_add_iff 1).2
      (Real.summable_nat_rpow_inv.2 (by linarith : (1 : ℝ) < 1 + 2 * ε))
    have b := (summable_nat_add_iff 1).2
      (Real.summable_nat_rpow_inv.2 (by linarith : (1 : ℝ) < 2 + ε))
    exact (a.mul_left 256).add (b.mul_left 3)
  have hbound : ∀ j, μ (Bad j) ≤ ENNReal.ofReal (g j) := by
    intro j
    refine (hmax j (T j) (H j) (by linarith [hH1 j]) (hT1 j)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < 2 ^ j := by positivity
    have e1 : H j ^ 2 = 2 ^ j * ((j : ℝ) + 1) ^ (4 + 2 * ε) := by
      simp only [hHdef]
      rw [mul_pow, Real.sq_sqrt h2.le, ← Real.rpow_natCast (((j : ℝ) + 1) ^ (2 + ε)) 2,
        ← Real.rpow_mul hj.le]
      congr 2; push_cast; ring
    have e2 : ((j : ℝ) + 1) ^ (4 + 2 * ε) = ((j : ℝ) + 1) ^ 3 * ((j : ℝ) + 1) ^ (1 + 2 * ε) := by
      rw [← Real.rpow_natCast ((j : ℝ) + 1) 3, ← Real.rpow_add hj]
      congr 1; push_cast; ring
    have hp : 0 < ((j : ℝ) + 1) ^ (1 + 2 * ε) := Real.rpow_pos_of_pos hj _
    have hp2 : 0 < ((j : ℝ) + 1) ^ (2 + ε) := Real.rpow_pos_of_pos hj _
    have e3 : 256 * ((j : ℝ) + 1) ^ 3 * 2 ^ j / H j ^ 2 =
        256 * (((j : ℝ) + 1) ^ (1 + 2 * ε))⁻¹ := by
      rw [e1, e2]; field_simp
    have e4 : 3 / H j ≤ 3 * (((j : ℝ) + 1) ^ (2 + ε))⁻¹ := by
      rw [div_eq_mul_inv]
      gcongr
      have : 1 ≤ √((2 : ℝ) ^ j) := Real.one_le_sqrt.2 (one_le_pow₀ (by norm_num))
      simp only [hHdef]
      nlinarith
    simp only [hg]
    push_cast
    rw [e3]
    linarith
  have hsum : ∑' j, μ (Bad j) ≠ ⊤ :=
    ne_top_of_le_ne_top hgs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hbound)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hω
  apply exists_bound_all (K₁ := 5 * √2 * 3 ^ (2 + ε)) (by positivity) (fun _ => abs_nonneg _)
  · intro N
    exact mul_nonneg (Real.sqrt_nonneg _)
      (Real.rpow_nonneg (Real.log_nonneg (by linarith [hSnn N])) _)
  · intro N h0
    have hl : 0 < Real.log (2 + S N) := Real.log_pos (by linarith [hSnn N])
    have hSN : S N = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact (Real.sqrt_eq_zero (hSnn N)).1 h
      · exact absurd h (Real.rpow_pos_of_pos hl _).ne'
    have hdi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hd i)).1 hSN
    have : ∑ i ∈ range N, (if A i ω then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [hA i (hdi i hi) ω]
    rw [this]
    change |0 - S N| = 0
    rw [hSN]; simp
  · filter_upwards [hS.eventually_gt_atTop ((2 : ℝ) ^ J)] with N hN
    change (2 : ℝ) ^ J < S N at hN
    change |_ - S N| ≤ _ * (√(S N) * Real.log (2 + S N) ^ (2 + ε))
    have hSN1 : 1 ≤ S N := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hN.le
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hSN1 (by norm_num : (1 : ℝ) < 2)
    have hJn : J < n + 1 := by
      by_contra hc
      push Not at hc
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hc
      linarith
    have hnot := hJ (n + 1) hJn.le
    have hlt : |∑ i ∈ range N, (if A i ω then (1 : ℝ) else 0) - S N| < 2 * H (n + 1) + 3 := by
      by_contra hc
      push Not at hc
      exact hnot ⟨N, hT2 (n + 1) N hn2.le, hc⟩
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hℓ : ((n + 1 : ℕ) : ℝ) + 1 ≤ 3 * Real.log (2 + S N) := by
      have h1 : (2 : ℝ) ^ (n + 2) ≤ (2 + S N) ^ 2 := by
        rw [pow_add]; nlinarith [sq_nonneg (S N - 2), sq_nonneg (S N)]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_pow] at h2
      push_cast at h2 ⊢
      have : (0 : ℝ) ≤ n := by positivity
      nlinarith
    have hsq : √((2 : ℝ) ^ (n + 1)) ≤ √2 * √(S N) := by
      rw [← Real.sqrt_mul (by norm_num)]
      apply Real.sqrt_le_sqrt
      rw [pow_succ]; linarith
    have hHle : H (n + 1) ≤ √2 * √(S N) * (3 ^ (2 + ε) * Real.log (2 + S N) ^ (2 + ε)) := by
      rw [← Real.mul_rpow (by norm_num) (Real.log_nonneg (by linarith))]
      simp only [hHdef]
      gcongr
    calc _ ≤ 5 * H (n + 1) := by linarith [hH1 (n + 1)]
      _ ≤ 5 * (√2 * √(S N) * (3 ^ (2 + ε) * Real.log (2 + S N) ^ (2 + ε))) := by gcongr
      _ = _ := by ring

/-! ### Corollary 3: consistent uniform residues -/

/-- `z h` is a random residue modulo `h`, for every `h ≥ 1`: each `z h` is measurable and uniform
on `ZMod h`, and the residues are consistent under divisibility. The value `z 0` plays no role. -/
structure UniformResidues {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (z : (h : ℕ) → Ω → ZMod h) : Prop where
  measurable : ∀ h, 1 ≤ h → ∀ a : ZMod h, MeasurableSet {ω | z h ω = a}
  uniform : ∀ h, 1 ≤ h → ∀ a : ZMod h, μ {ω | z h ω = a} = (h : ENNReal)⁻¹
  consistent : ∀ h k (hk : h ∣ k), 1 ≤ h → 1 ≤ k → ∀ ω, ZMod.castHom hk (ZMod h) (z k ω) = z h ω

lemma UniformResidues.val_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {z : (h : ℕ) → Ω → ZMod h} (hz : UniformResidues μ z) {h k : ℕ} (hk : h ∣ k) (h1 : 1 ≤ h)
    (k1 : 1 ≤ k) (ω : Ω) : (z h ω).val = (z k ω).val % h := by
  have : NeZero k := ⟨by omega⟩
  rw [← hz.consistent h k hk h1 k1 ω]
  conv_lhs => rw [← ZMod.natCast_zmod_val (z k ω)]
  rw [map_natCast, ZMod.val_natCast]

lemma UniformResidues.maximal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {z : (h : ℕ) → Ω → ZMod h} (hz : UniformResidues μ z) (w b : ℕ → ℕ) {N j : ℕ} {H : ℝ}
    (hb : Set.InjOn b (range N : Finset ℕ))
    (hb2 : ∀ i < N, 2 ≤ b i) (hw : ∀ i < N, w (b i) ≤ b i ^ 2)
    (hmass : ∑ i ∈ range N, Erdos676SquareDensity.dens w (b i) ≤ 2 ^ j) (hH : 0 < H) :
    μ {ω | ∃ k ≤ N, 2 * H + 3 ≤
      |∑ i ∈ range k, (if (z (b i ^ 2) ω).val < w (b i) then (1 : ℝ) else 0) -
        ∑ i ∈ range k, Erdos676SquareDensity.dens w (b i)|} ≤
      ENNReal.ofReal (256 * (j + 1) ^ 3 * 2 ^ j / H ^ 2 + 3 / H) := by
  set L := ∏ i ∈ range N, b i ^ 2 with hLdef
  have hL : 0 < L := Finset.prod_pos fun i hi => by
    have := hb2 i (mem_range.1 hi); positivity
  have hdvd : ∀ i < N, b i ^ 2 ∣ L := fun i hi =>
    Finset.dvd_prod_of_mem (fun i => b i ^ 2) (mem_range.2 hi)
  have hres := residue_maximal w b hb hb2 hw hmass hH hL hdvd
  set B := (range L).filter (fun r => ∃ k ≤ N, 2 * H + 2 ≤
      |∑ i ∈ range k, (if r % b i ^ 2 < w (b i) then (1 : ℝ) else 0) -
        ∑ i ∈ range k, Erdos676SquareDensity.dens w (b i)|) with hB
  have : NeZero L := ⟨hL.ne'⟩
  have hsub : {ω | ∃ k ≤ N, 2 * H + 3 ≤
      |∑ i ∈ range k, (if (z (b i ^ 2) ω).val < w (b i) then (1 : ℝ) else 0) -
        ∑ i ∈ range k, Erdos676SquareDensity.dens w (b i)|} ⊆ ⋃ r ∈ B, {ω | z L ω = (r : ZMod L)} := by
    rintro ω ⟨k, hkN, hk⟩
    simp only [Set.mem_iUnion]
    refine ⟨(z L ω).val, ?_, (ZMod.natCast_zmod_val _).symm⟩
    rw [hB, mem_filter, mem_range]
    refine ⟨ZMod.val_lt _, k, hkN, ?_⟩
    have : ∀ i ∈ range k,
        (if (z (b i ^ 2) ω).val < w (b i) then (1 : ℝ) else 0) =
          if (z L ω).val % b i ^ 2 < w (b i) then (1 : ℝ) else 0 := by
      intro i hi
      have hiN : i < N := by have := mem_range.1 hi; omega
      have h1 : 1 ≤ b i ^ 2 := Nat.one_le_pow _ _ (by have := hb2 i hiN; omega)
      simp only [hz.val_eq (hdvd i hiN) h1 hL ω]
    rw [Finset.sum_congr rfl this] at hk
    linarith
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  calc _ ≤ μ (⋃ r ∈ B, {ω | z L ω = (r : ZMod L)}) := measure_mono hsub
    _ ≤ ∑ r ∈ B, μ {ω | z L ω = (r : ZMod L)} := measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (B.card * (L : ℝ)⁻¹) := by
        simp only [hz.uniform L hL, Finset.sum_const, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hLr,
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [← div_eq_mul_inv, div_le_iff₀ hLr]
        refine hres.trans ?_
        rw [mul_comm]
        gcongr
        norm_num

lemma sum_Icc_two (f : ℕ → ℝ) (Y : ℕ) : ∑ m ∈ Icc 2 Y, f m = ∑ i ∈ range (Y - 1), f (i + 2) := by
  have : Icc 2 Y = Ico 2 (Y + 1) := by ext; simp only [mem_Icc, mem_Ico]; omega
  rw [this, Finset.sum_Ico_eq_sum_range, show Y + 1 - 2 = Y - 1 by omega]
  exact Finset.sum_congr rfl fun i _ => by rw [add_comm]

/-- **Corollary 3** for every probability space with consistent uniform residues. The bound holds
for every cutoff `Y`, with one `K` depending on the sample point and on `ε`. -/
theorem strong_law_uniformResidues {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {z : (h : ℕ) → Ω → ZMod h} (hz : UniformResidues μ z) (w : ℕ → ℕ)
    (hw : ∀ m, 2 ≤ m → w m ≤ m ^ 2)
    (hM : Tendsto (fun Y => ∑ m ∈ Icc 2 Y, Erdos676SquareDensity.dens w m) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ K : ℝ, ∀ Y : ℕ,
      |(((Icc 2 Y).filter (fun m => (z (m ^ 2) ω).val < w m)).card : ℝ) -
          ∑ m ∈ Icc 2 Y, Erdos676SquareDensity.dens w m| ≤
        K * (√(∑ m ∈ Icc 2 Y, Erdos676SquareDensity.dens w m) *
          Real.log (2 + ∑ m ∈ Icc 2 Y, Erdos676SquareDensity.dens w m) ^ (2 + ε)) := by
  have hS : Tendsto (fun N => ∑ i ∈ range N, Erdos676SquareDensity.dens w (i + 2)) atTop atTop := by
    have := hM.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun N => ?_
    simp only [Function.comp]
    rw [sum_Icc_two, Nat.add_sub_cancel]
  have hmax := fun (j N : ℕ) (H : ℝ) (hH : 0 < H) hmass =>
    hz.maximal w (fun i => i + 2) (N := N) (j := j)
      (fun a _ b _ hab => Nat.add_right_cancel hab) (fun i _ => Nat.le_add_left 2 i)
      (fun i _ => hw _ (Nat.le_add_left 2 i)) hmass hH
  have hempty : ∀ i, Erdos676SquareDensity.dens w (i + 2) = 0 →
      ∀ ω, ¬ (z ((i + 2) ^ 2) ω).val < w (i + 2) := by
    intro i hi ω
    have : w (i + 2) = 0 := by
      unfold Erdos676SquareDensity.dens at hi
      have h0 : ((i + 2 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
      exact_mod_cast (div_eq_zero_iff.1 hi).resolve_right h0
    simp [this]
  have h := strong_law_of_maximal μ (fun i ω => (z ((i + 2) ^ 2) ω).val < w (i + 2))
    (fun i => Erdos676SquareDensity.dens w (i + 2)) (fun i => dens_nonneg _ _) hempty hS hmax hε
  filter_upwards [h] with ω hω
  obtain ⟨K, hK⟩ := hω
  refine ⟨K, fun Y => ?_⟩
  rw [← Finset.sum_boole, sum_Icc_two, sum_Icc_two]
  exact hK (Y - 1)

/-! ### Profinite integers with Haar measure -/

/-- The consistent families of residues, as a subgroup of `∏ h ≥ 1, ZMod h`. -/
def consistentResidues : AddSubgroup ((h : ℕ+) → ZMod h) where
  carrier := {x | ∀ (h k : ℕ+) (hk : (h : ℕ) ∣ k), ZMod.castHom hk (ZMod h) (x k) = x h}
  zero_mem' := fun h k hk => by simp only [Pi.zero_apply, map_zero]
  add_mem' := fun {x y} hx hy h k hk => by
    simp only [Pi.add_apply, map_add, hx h k hk, hy h k hk]
  neg_mem' := fun {x} hx h k hk => by simp only [Pi.neg_apply, map_neg, hx h k hk]

/-- The profinite integers: consistent families of residues modulo all `h ≥ 1`. The topology is
induced by the product of the discrete spaces `ZMod h`. -/
def ProfiniteInt : Type := consistentResidues

namespace ProfiniteInt

instance : AddCommGroup ProfiniteInt := inferInstanceAs (AddCommGroup consistentResidues)
instance : TopologicalSpace ProfiniteInt := inferInstanceAs (TopologicalSpace consistentResidues)
instance : IsTopologicalAddGroup ProfiniteInt :=
  inferInstanceAs (IsTopologicalAddGroup consistentResidues)
instance : T2Space ProfiniteInt := inferInstanceAs (T2Space consistentResidues)

instance : CompactSpace ProfiniteInt := by
  have hclosed : IsClosed (consistentResidues : Set ((h : ℕ+) → ZMod h)) := by
    have : (consistentResidues : Set ((h : ℕ+) → ZMod h)) =
        ⋂ (h : ℕ+) (k : ℕ+) (hk : (h : ℕ) ∣ k),
          {x | ZMod.castHom hk (ZMod h) (x k) = x h} := by
      ext x; simp only [Set.mem_iInter]; rfl
    rw [this]
    refine isClosed_iInter fun h => isClosed_iInter fun k => isClosed_iInter fun hk => ?_
    exact isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply k))
      (continuous_apply h)
  exact isCompact_iff_compactSpace.1 hclosed.isCompact

instance : MeasurableSpace ProfiniteInt := borel ProfiniteInt
instance : BorelSpace ProfiniteInt := ⟨rfl⟩

/-- The coordinate of `x` at `h ≥ 1`. -/
def coord (x : ProfiniteInt) (h : ℕ+) : ZMod h := Subtype.val (p := (· ∈ consistentResidues)) x h

lemma coord_consistent (x : ProfiniteInt) (h k : ℕ+) (hk : (h : ℕ) ∣ k) :
    ZMod.castHom hk (ZMod h) (x.coord k) = x.coord h :=
  Subtype.property (p := (· ∈ consistentResidues)) x h k hk

lemma coord_add (x y : ProfiniteInt) (h : ℕ+) : (x + y).coord h = x.coord h + y.coord h := rfl

lemma continuous_coord (h : ℕ+) : Continuous fun x : ProfiniteInt => x.coord h :=
  (continuous_apply h).comp
    (continuous_subtype_val (p := (· ∈ consistentResidues)))

/-- Reduction modulo `h`, for `h ≥ 1`. (The value at `h = 0` is the junk value `0`.) -/
def residue (h : ℕ) (x : ProfiniteInt) : ZMod h :=
  if hh : 0 < h then x.coord (h.toPNat hh) else 0

lemma residue_eq {h : ℕ} (hh : 1 ≤ h) (x : ProfiniteInt) : residue h x = x.coord (h.toPNat hh) :=
  dif_pos hh

/-- The image of an integer in the profinite integers. -/
def ofInt (n : ℤ) : ProfiniteInt :=
  Subtype.mk (p := (· ∈ consistentResidues)) (fun _ => (n : ZMod _)) fun _ _ _ => map_intCast _ n

lemma coord_ofInt (n : ℤ) (h : ℕ+) : (ofInt n).coord h = n := rfl

/-- The normalized Haar measure. -/
def haar : Measure ProfiniteInt := Measure.addHaarMeasure ⊤

instance : haar.IsAddLeftInvariant := inferInstanceAs (Measure.addHaarMeasure ⊤).IsAddLeftInvariant

instance : IsProbabilityMeasure haar :=
  ⟨Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts ProfiniteInt))⟩

lemma residue_add {h : ℕ} (hh : 1 ≤ h) (x y : ProfiniteInt) :
    residue h (x + y) = residue h x + residue h y := by
  rw [residue_eq hh, residue_eq hh, residue_eq hh, coord_add]
  rfl

lemma residue_ofInt {h : ℕ} (hh : 1 ≤ h) (n : ℤ) : residue h (ofInt n) = n := by
  rw [residue_eq hh, coord_ofInt]
  rfl

lemma measurableSet_residue {h : ℕ} (hh : 1 ≤ h) (a : ZMod h) :
    MeasurableSet {x | residue h x = a} := by
  have hcont : Continuous (residue h) := by
    rw [show residue h = fun x => x.coord (h.toPNat hh) from funext (residue_eq hh)]
    exact continuous_coord _
  exact ((isOpen_discrete {a}).preimage hcont).measurableSet

/-- Haar measure gives every residue class modulo `h ≥ 1` the mass `1 / h`. -/
theorem haar_residue {h : ℕ} (hh : 1 ≤ h) (a : ZMod h) :
    haar {x | residue h x = a} = (h : ENNReal)⁻¹ := by
  have : NeZero h := ⟨by omega⟩
  have htrans : ∀ a : ZMod h, haar {x | residue h x = a} = haar {x | residue h x = 0} := by
    intro a
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
    rw [← measure_preimage_add haar (ofInt n)]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, residue_add hh, residue_ofInt hh,
      add_eq_left]
  have hsum : ∑ a : ZMod h, haar {x | residue h x = a} = 1 := by
    rw [← measure_univ (μ := haar), ← measure_biUnion_finset]
    · congr 1; ext x; simp
    · intro a _ b _ hab
      refine Set.disjoint_left.2 fun x hx hy => hab ?_
      exact hx.symm.trans hy
    · exact fun a _ => measurableSet_residue hh a
  rw [htrans a]
  simp only [htrans, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

/-- The reductions of a Haar-random profinite integer are consistent uniform residues. -/
theorem uniformResidues : UniformResidues haar residue where
  measurable := fun _ hh a => measurableSet_residue hh a
  uniform := fun _ hh a => haar_residue hh a
  consistent := fun h k hk h1 k1 x => by
    rw [residue_eq h1, residue_eq k1]
    exact x.coord_consistent (h.toPNat h1) (k.toPNat k1) hk

end ProfiniteInt

/-- **Corollary 3**: the strong law (8) for almost every profinite integer. -/
theorem erdos676_strong_law_profinite (w : ℕ → ℕ) (hw : ∀ m, 2 ≤ m → w m ≤ m ^ 2)
    (hM : Tendsto (fun Y => ∑ m ∈ Icc 2 Y, Erdos676SquareDensity.dens w m) atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ z ∂ProfiniteInt.haar, ∃ K : ℝ, ∀ Y : ℕ,
      |(((Icc 2 Y).filter (fun m => (z.residue (m ^ 2)).val < w m)).card : ℝ) -
          ∑ m ∈ Icc 2 Y, Erdos676SquareDensity.dens w m| ≤
        K * (√(∑ m ∈ Icc 2 Y, Erdos676SquareDensity.dens w m) *
          Real.log (2 + ∑ m ∈ Icc 2 Y, Erdos676SquareDensity.dens w m) ^ (2 + ε)) :=
  strong_law_uniformResidues ProfiniteInt.uniformResidues w hw hM hε

/-! ### Corollary 4: Lebesgue almost every real number -/

/-- For `y ≥ 0`, the fractional part of `y / q` is below `v / q` exactly when `⌊y⌋ mod q < v`. -/
lemma fract_div_lt_iff {y : ℝ} (hy : 0 ≤ y) {q : ℕ} (hq : 0 < q) (v : ℕ) :
    Int.fract (y / q) < (v : ℝ) / q ↔ ⌊y⌋₊ % q < v := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ((⌊y / q⌋ : ℤ) : ℝ) = ((⌊y⌋₊ / q : ℕ) : ℝ) := by
    rw [← Nat.floor_div_natCast, natCast_floor_eq_intCast_floor (by positivity)]
  have h2 : Int.fract (y / q) = (y - q * ((⌊y⌋₊ / q : ℕ) : ℝ)) / q := by
    rw [← Int.self_sub_floor, h1]; field_simp
  rw [h2, div_lt_div_iff_of_pos_right hqr, sub_lt_iff_lt_add,
    show (v : ℝ) + q * ((⌊y⌋₊ / q : ℕ) : ℝ) = ((v + q * (⌊y⌋₊ / q) : ℕ) : ℝ) by push_cast; ring,
    ← Nat.floor_lt hy]
  have := Nat.div_add_mod ⌊y⌋₊ q
  omega

/-- For `x` uniform on `[0, 1)`, the probability that `⌊q x⌋` satisfies `P` is at most the
proportion of `r` in `0, …, q - 1` with `P r`. -/
lemma volume_floor_le {q : ℕ} (hq : 0 < q) (P : ℕ → Prop) :
    volume {x : ℝ | x ∈ Set.Ico 0 1 ∧ P ⌊(q : ℝ) * x⌋₊} ≤
      ENNReal.ofReal (((range q).filter P).card / q) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hsub : {x : ℝ | x ∈ Set.Ico 0 1 ∧ P ⌊(q : ℝ) * x⌋₊} ⊆
      ⋃ r ∈ (range q).filter P, Set.Ico ((r : ℝ) / q) ((r + 1) / q) := by
    rintro x ⟨⟨h0, h1⟩, hP⟩
    simp only [Set.mem_iUnion]
    have hqx : 0 ≤ (q : ℝ) * x := by positivity
    refine ⟨⌊(q : ℝ) * x⌋₊, mem_filter.2 ⟨mem_range.2 ?_, hP⟩, ?_, ?_⟩
    · rw [Nat.floor_lt hqx]; nlinarith
    · rw [div_le_iff₀ hqr, mul_comm x]; exact Nat.floor_le hqx
    · rw [lt_div_iff₀ hqr, mul_comm x]; exact Nat.lt_floor_add_one _
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans (le_of_eq ?_))
  have : ∀ r : ℕ, volume (Set.Ico ((r : ℝ) / q) ((r + 1) / q)) = ENNReal.ofReal (1 / q) := by
    intro r; rw [Real.volume_Ico]; congr 1; ring
  simp only [this, Finset.sum_const, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- The proportion of `x ∈ [0, 1)` with `{q x} ∈ [a, b)` is at most `b - a`. -/
lemma volume_fract_le {q : ℕ} (hq : 0 < q) (a b : ℝ) :
    volume {x : ℝ | x ∈ Set.Ico 0 1 ∧ a ≤ Int.fract ((q : ℝ) * x) ∧ Int.fract ((q : ℝ) * x) < b} ≤
      ENNReal.ofReal (b - a) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hsub : {x : ℝ | x ∈ Set.Ico 0 1 ∧ a ≤ Int.fract ((q : ℝ) * x) ∧
      Int.fract ((q : ℝ) * x) < b} ⊆
      ⋃ r ∈ range q, Set.Ico (((r : ℝ) + a) / q) ((r + b) / q) := by
    rintro x ⟨⟨h0, h1⟩, ha, hb⟩
    simp only [Set.mem_iUnion]
    have hqx : 0 ≤ (q : ℝ) * x := by positivity
    have hf : Int.fract ((q : ℝ) * x) = q * x - (⌊(q : ℝ) * x⌋₊ : ℝ) := by
      rw [← Int.self_sub_floor, natCast_floor_eq_intCast_floor hqx]
    rw [hf] at ha hb
    refine ⟨⌊(q : ℝ) * x⌋₊, mem_range.2 ?_, ?_, ?_⟩
    · rw [Nat.floor_lt hqx]; nlinarith
    · rw [div_le_iff₀ hqr]; linarith
    · rw [lt_div_iff₀ hqr]; linarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans (le_of_eq ?_))
  have : ∀ r : ℕ, volume (Set.Ico (((r : ℝ) + a) / q) ((r + b) / q)) =
      ENNReal.ofReal ((b - a) / q) := by
    intro r; rw [Real.volume_Ico]; congr 1; ring
  simp only [this, Finset.sum_const, nsmul_eq_mul, card_range]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

/-- The finite maximal estimate for the events `{h_i ^ 2 x} < c_i / D`, where all the widths have
the common denominator `D`. -/
lemma rational_maximal (h c : ℕ → ℕ) (hinj : Function.Injective h) (hpos : ∀ i, 0 < h i) {D : ℕ}
    (hD : 0 < D) (hc : ∀ i, c i ≤ D) {N j : ℕ} {H : ℝ} (hH : 0 < H)
    (hmass : ∑ i ∈ range N, (c i : ℝ) / D ≤ 2 ^ j) :
    volume {x : ℝ | x ∈ Set.Ico 0 1 ∧ ∃ k ≤ N, 2 * H + 2 ≤
      |∑ i ∈ range k, (if Int.fract ((h i : ℝ) ^ 2 * x) < (c i : ℝ) / D then (1 : ℝ) else 0) -
        ∑ i ∈ range k, (c i : ℝ) / D|} ≤
      ENNReal.ofReal (256 * (j + 1) ^ 3 * 2 ^ j / H ^ 2 + 2 / H) := by
  set P₀ := ∏ i ∈ range N, h i with hP
  have hP0 : 0 < P₀ := Finset.prod_pos fun i _ => hpos i
  set L := 2 * D * P₀ with hL
  have hL0 : 0 < L := by positivity
  set q : ℕ → ℕ := fun i => P₀ / h i with hq
  set b : ℕ → ℕ := fun i => 2 * D * q i with hb
  have hqh : ∀ i < N, q i * h i = P₀ := fun i hi =>
    Nat.div_mul_cancel (Finset.dvd_prod_of_mem h (mem_range.2 hi))
  have hq0 : ∀ i < N, 0 < q i := by
    intro i hi
    rcases Nat.eq_zero_or_pos (q i) with h0 | h0
    · have := hqh i hi; rw [h0] at this; omega
    · exact h0
  have hbh : ∀ i < N, b i * h i = L := by
    intro i hi; simp only [hb, hL]; rw [mul_assoc, hqh i hi]
  have hb0 : ∀ i < N, 0 < b i := fun i hi => by have := hq0 i hi; positivity
  have hbinj : Set.InjOn b (range N : Finset ℕ) := by
    intro i hi l hl hil
    have hi' : i < N := by simpa using hi
    have hl' : l < N := by simpa using hl
    apply hinj
    have e := (hbh i hi').trans (hbh l hl').symm
    rw [hil] at e
    exact Nat.eq_of_mul_eq_mul_left (hb0 l hl') e
  set v : ℕ → ℕ := fun i => c i * (2 * q i) * b i with hv
  set w : ℕ → ℕ := fun m => ∑ i ∈ range N, if b i = m then v i else 0 with hw
  have hwb : ∀ i < N, w (b i) = v i := by
    intro i hi
    simp only [hw]
    rw [Finset.sum_eq_single i]
    · simp
    · intro l hl hli
      have : b l ≠ b i := fun e => hli (hbinj hl (by simpa using hi) e)
      simp [this]
    · intro hni; exact absurd (mem_range.2 hi) hni
  have hdens : ∀ i < N, Erdos676SquareDensity.dens w (b i) = (c i : ℝ) / D := by
    intro i hi
    have h1 : (0 : ℝ) < q i := by exact_mod_cast hq0 i hi
    have h2 : (0 : ℝ) < D := by exact_mod_cast hD
    unfold Erdos676SquareDensity.dens
    rw [hwb i hi]
    simp only [hv, hb]
    push_cast
    field_simp
  have hsumd : ∀ k ≤ N, ∑ i ∈ range k, Erdos676SquareDensity.dens w (b i) = ∑ i ∈ range k, (c i : ℝ) / D := by
    intro k hk
    exact Finset.sum_congr rfl fun i hi => hdens i (by have := mem_range.1 hi; omega)
  have hres := residue_maximal w b (L := L ^ 2) hbinj
    (fun i hi => by
      have := hq0 i hi
      have : 0 < D * q i := by positivity
      simp only [hb]; rw [mul_assoc]; omega)
    (fun i hi => by
      rw [hwb i hi]
      simp only [hv]
      rw [sq]
      apply Nat.mul_le_mul_right
      simp only [hb]
      calc c i * (2 * q i) ≤ D * (2 * q i) := Nat.mul_le_mul_right _ (hc i)
        _ = 2 * D * q i := by ring)
    (by rw [hsumd N le_rfl]; exact hmass) hH (by positivity)
    (fun i hi => pow_dvd_pow_of_dvd ⟨h i, (hbh i hi).symm⟩ 2)
  have hLr : (0 : ℝ) < ((L ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < L ^ 2)
  refine le_trans (measure_mono ?_) ((volume_floor_le (by positivity : 0 < L ^ 2)
    (fun r => ∃ k ≤ N, 2 * H + 2 ≤
      |∑ i ∈ range k, (if r % b i ^ 2 < w (b i) then (1 : ℝ) else 0) -
        ∑ i ∈ range k, Erdos676SquareDensity.dens w (b i)|)).trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro x ⟨hx, k, hkN, hk⟩
    refine ⟨hx, k, hkN, ?_⟩
    rw [hsumd k hkN]
    refine hk.trans (le_of_eq ?_)
    congr 2
    apply Finset.sum_congr rfl
    intro i hi
    have hiN : i < N := by have := mem_range.1 hi; omega
    have hbr : (0 : ℝ) < b i := by exact_mod_cast hb0 i hiN
    have hy : 0 ≤ ((L ^ 2 : ℕ) : ℝ) * x := mul_nonneg hLr.le hx.1
    have h1 := fract_div_lt_iff hy (q := b i ^ 2) (pow_pos (hb0 i hiN) 2) (w (b i))
    have e1 : ((L ^ 2 : ℕ) : ℝ) * x / ((b i ^ 2 : ℕ) : ℝ) = (h i : ℝ) ^ 2 * x := by
      rw [← hbh i hiN]; push_cast; field_simp
    have e2 : (w (b i) : ℝ) / ((b i ^ 2 : ℕ) : ℝ) = (c i : ℝ) / D := by
      rw [← hdens i hiN]; unfold Erdos676SquareDensity.dens; push_cast; rfl
    rw [e1, e2] at h1
    simp only [h1]
  · rw [div_le_iff₀ hLr, mul_comm _ ((L ^ 2 : ℕ) : ℝ)]
    exact_mod_cast hres

/-- The finite maximal estimate on the unit interval for real widths, by approximation from below
with a common denominator. -/
lemma real_maximal (h : ℕ → ℕ) (hinj : Function.Injective h) (hpos : ∀ i, 0 < h i) (δ : ℕ → ℝ)
    (hδ0 : ∀ i, 0 ≤ δ i) (hδ1 : ∀ i, δ i ≤ 1) {N j : ℕ} {H : ℝ} (hH : 0 < H)
    (hmass : ∑ i ∈ range N, δ i ≤ 2 ^ j) :
    volume {x : ℝ | x ∈ Set.Ico 0 1 ∧ ∃ k ≤ N, 2 * H + 3 ≤
      |∑ i ∈ range k, (if Int.fract ((h i : ℝ) ^ 2 * x) < δ i then (1 : ℝ) else 0) -
        ∑ i ∈ range k, δ i|} ≤
      ENNReal.ofReal (256 * (j + 1) ^ 3 * 2 ^ j / H ^ 2 + 3 / H) := by
  set D := ⌈N * H⌉₊ + N + 1 with hD
  have hD0 : 0 < D := by omega
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  have hND : (N : ℝ) / D ≤ 1 := by
    rw [div_le_one hDr]; exact_mod_cast (by omega : N ≤ D)
  have hNH : (N : ℝ) / D ≤ 1 / H := by
    rw [div_le_div_iff₀ hDr hH, one_mul]
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (by omega : ⌈N * H⌉₊ ≤ D)
  set c : ℕ → ℕ := fun i => ⌊δ i * D⌋₊ with hc
  have hcD : ∀ i, c i ≤ D := by
    intro i
    apply Nat.floor_le_of_le
    nlinarith [hδ1 i]
  have hlow : ∀ i, (c i : ℝ) / D ≤ δ i := by
    intro i
    rw [div_le_iff₀ hDr]
    exact Nat.floor_le (mul_nonneg (hδ0 i) hDr.le)
  have hup : ∀ i, δ i ≤ (c i : ℝ) / D + 1 / D := by
    intro i
    rw [← add_div, le_div_iff₀ hDr]
    exact (Nat.lt_floor_add_one _).le
  have hrat := rational_maximal h c hinj hpos hD0 hcD (N := N) (j := j) hH
    ((Finset.sum_le_sum fun i _ => hlow i).trans hmass)
  set E := {x : ℝ | x ∈ Set.Ico 0 1 ∧ ∃ k ≤ N, 2 * H + 2 ≤
      |∑ i ∈ range k, (if Int.fract ((h i : ℝ) ^ 2 * x) < (c i : ℝ) / D then (1 : ℝ) else 0) -
        ∑ i ∈ range k, (c i : ℝ) / D|} with hE
  set G : ℕ → Set ℝ := fun i => {x : ℝ | x ∈ Set.Ico 0 1 ∧
    (c i : ℝ) / D ≤ Int.fract (((h i ^ 2 : ℕ) : ℝ) * x) ∧
      Int.fract (((h i ^ 2 : ℕ) : ℝ) * x) < δ i} with hG
  have hGvol : volume (⋃ i ∈ range N, G i) ≤ ENNReal.ofReal (1 / H) := by
    calc _ ≤ ∑ i ∈ range N, volume (G i) := measure_biUnion_finset_le _ _
      _ ≤ ∑ i ∈ range N, ENNReal.ofReal (1 / D) := by
          apply Finset.sum_le_sum
          intro i _
          refine (volume_fract_le (pow_pos (hpos i) 2) _ _).trans
            (ENNReal.ofReal_le_ofReal ?_)
          linarith [hup i]
      _ = ENNReal.ofReal (N / D) := by
          rw [Finset.sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal hNH
  have hsub : {x : ℝ | x ∈ Set.Ico 0 1 ∧ ∃ k ≤ N, 2 * H + 3 ≤
      |∑ i ∈ range k, (if Int.fract ((h i : ℝ) ^ 2 * x) < δ i then (1 : ℝ) else 0) -
        ∑ i ∈ range k, δ i|} ⊆ E ∪ ⋃ i ∈ range N, G i := by
    rintro x ⟨hx, k, hkN, hk⟩
    by_cases hxG : x ∈ ⋃ i ∈ range N, G i
    · exact Or.inr hxG
    · refine Or.inl ⟨hx, k, hkN, ?_⟩
      simp only [Set.mem_iUnion, not_exists] at hxG
      have hsame : ∑ i ∈ range k, (if Int.fract ((h i : ℝ) ^ 2 * x) < δ i then (1 : ℝ) else 0) =
          ∑ i ∈ range k,
            (if Int.fract ((h i : ℝ) ^ 2 * x) < (c i : ℝ) / D then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hiN : i ∈ range N := range_mono hkN hi
        have hiff : Int.fract ((h i : ℝ) ^ 2 * x) < δ i ↔
            Int.fract ((h i : ℝ) ^ 2 * x) < (c i : ℝ) / D := by
          constructor
          · intro h1
            by_contra h2
            push Not at h2
            apply hxG i hiN
            simp only [hG, Set.mem_ofPred_eq]
            push_cast
            exact ⟨hx, h2, h1⟩
          · exact fun h1 => h1.trans_le (hlow i)
        simp only [hiff]
      rw [hsame] at hk
      have h1 : ∑ i ∈ range k, (c i : ℝ) / D ≤ ∑ i ∈ range k, δ i :=
        Finset.sum_le_sum fun i _ => hlow i
      have h2 : ∑ i ∈ range k, δ i ≤ ∑ i ∈ range k, (c i : ℝ) / D + 1 := by
        calc _ ≤ ∑ i ∈ range k, ((c i : ℝ) / D + 1 / D) := Finset.sum_le_sum fun i _ => hup i
          _ = ∑ i ∈ range k, (c i : ℝ) / D + k / D := by
              rw [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul]; ring
          _ ≤ ∑ i ∈ range k, (c i : ℝ) / D + N / D := by gcongr
          _ ≤ _ := by linarith
      rcases le_abs.1 hk with h3 | h3
      · exact le_abs.2 (Or.inl (by linarith))
      · exact le_abs.2 (Or.inr (by linarith))
  calc _ ≤ volume E + volume (⋃ i ∈ range N, G i) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (256 * (j + 1) ^ 3 * 2 ^ j / H ^ 2 + 2 / H) + ENNReal.ofReal (1 / H) :=
        add_le_add hrat hGvol
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **Corollary 4**: the metric statement (9) for Lebesgue almost every real `x`. The integers
`h 0, h 1, …` are distinct and positive, in any order. -/
theorem erdos676_metric (h : ℕ → ℕ) (hinj : Function.Injective h) (hpos : ∀ i, 0 < h i)
    (δ : ℕ → ℝ) (hδ0 : ∀ i, 0 ≤ δ i) (hδ1 : ∀ i, δ i ≤ 1)
    (hS : Tendsto (fun N => ∑ i ∈ range N, δ i) atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ x : ℝ, ∃ K : ℝ, ∀ N : ℕ,
      |(((range N).filter (fun i => Int.fract ((h i : ℝ) ^ 2 * x) < δ i)).card : ℝ) -
          ∑ i ∈ range N, δ i| ≤
        K * (√(∑ i ∈ range N, δ i) * Real.log (2 + ∑ i ∈ range N, δ i) ^ (2 + ε)) := by
  have hunit := strong_law_of_maximal (volume.restrict (Set.Ico (0 : ℝ) 1))
    (fun i (x : ℝ) => Int.fract ((h i : ℝ) ^ 2 * x) < δ i) δ hδ0 (by
      intro i hi x
      rw [hi, not_lt]
      exact Int.fract_nonneg _) hS (by
      intro j N H hH hmass
      rw [Measure.restrict_apply' measurableSet_Ico]
      refine le_trans (measure_mono ?_) (real_maximal h hinj hpos δ hδ0 hδ1 hH hmass)
      rintro x ⟨hx1, hx2⟩
      exact ⟨hx2, hx1⟩) hε
  rw [ae_restrict_iff' measurableSet_Ico] at hunit
  -- translate by integers
  have hall : ∀ᵐ x : ℝ, ∀ n : ℤ, x + n ∈ Set.Ico (0 : ℝ) 1 → ∃ K : ℝ, ∀ N : ℕ,
      |∑ i ∈ range N,
          (if Int.fract ((h i : ℝ) ^ 2 * (x + n)) < δ i then (1 : ℝ) else 0) -
          ∑ i ∈ range N, δ i| ≤
        K * (√(∑ i ∈ range N, δ i) * Real.log (2 + ∑ i ∈ range N, δ i) ^ (2 + ε)) := by
    rw [ae_all_iff]
    intro n
    exact (measurePreserving_add_right volume (n : ℝ)).quasiMeasurePreserving.ae hunit
  filter_upwards [hall] with x hx
  obtain ⟨K, hK⟩ := hx (-⌊x⌋) (by
    push_cast
    exact ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩)
  refine ⟨K, fun N => ?_⟩
  have := hK N
  rw [← Finset.sum_boole]
  have hf : ∀ i, Int.fract ((h i : ℝ) ^ 2 * (x + ((-⌊x⌋ : ℤ) : ℝ))) =
      Int.fract ((h i : ℝ) ^ 2 * x) := by
    intro i
    have : (h i : ℝ) ^ 2 * (x + ((-⌊x⌋ : ℤ) : ℝ)) =
        (h i : ℝ) ^ 2 * x + (((h i : ℤ) ^ 2 * (-⌊x⌋) : ℤ) : ℝ) := by push_cast; ring
    rw [this, Int.fract_add_intCast]
  simpa only [hf] using this

end Erdos676Concentration
-- ==== END Erdos676Concentration ====


lemma hitCount_eq_countHits (w : ℕ → ℕ) (a₀ : ℕ) (I : Finset ℕ) (n : ℕ) :
    Erdos676Concentration.hitCount w a₀ I n =
      Prove2MeSquareHitCounts.countHits a₀ I w n := by
  classical
  unfold Erdos676Concentration.hitCount Prove2MeSquareHitCounts.countHits
  have hset : ({m : ℕ | m ∈ I ∧ ∃ a b : ℕ, a₀ ≤ a ∧ b < w m ∧ n = a * m ^ 2 + b} : Set ℕ) =
      ↑(I.filter (fun m => Erdos676SquareDensity.Hit w a₀ n m)) := by
    ext m
    simp [Erdos676SquareDensity.Hit, and_assoc, and_comm]
  rw [hset]
  exact (Set.ncard_coe_finset _).symm

lemma mass_eq_sum_dens (I : Finset ℕ) (w : ℕ → ℕ) :
    Prove2MeSquareHitCounts.mass I w =
      ∑ m ∈ I, Erdos676SquareDensity.dens w m := by
  simp [Prove2MeSquareHitCounts.mass, Erdos676SquareDensity.dens]

theorem solution (a₀ : ℕ) (ha : 1 ≤ a₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (I : Finset ℕ) (w : ℕ → ℕ) (X : ℕ) (η : ℝ),
      (∀ m ∈ I, 2 ≤ m ∧ w m ≤ m ^ 2) → 0 < X → 1 ≤ mass I w →
      0 < η → η ≤ 1 →
      tailProb a₀ I w X η ≤ K / η ^ 2 * (Real.log (2 + mass I w) / mass I w +
        (∑ m ∈ I, (w m : ℝ)) ^ 2 / ((X : ℝ) * mass I w ^ 2)) := by
  obtain ⟨C, hC, hconc⟩ := Erdos676Concentration.erdos676_concentration a₀ ha
  refine ⟨C, hC, ?_⟩
  intro I w X η hI hX hM hη hη1
  let Y : ℕ := ∑ m ∈ I, m
  have hIY : I ⊆ Finset.Icc 2 Y := by
    intro m hm
    have h2 : 2 ≤ m := (hI m hm).1
    have hle : m ≤ Y := Finset.single_le_sum (f := fun x : ℕ => x)
      (fun x _ => Nat.zero_le x) hm
    exact Finset.mem_Icc.mpr ⟨h2, hle⟩
  have hw : ∀ m ∈ I, w m ≤ m ^ 2 := fun m hm => (hI m hm).2
  have hMsum : 1 ≤ ∑ m ∈ I, Erdos676SquareDensity.dens w m := by
    simpa [Prove2MeSquareHitCounts.mass, Erdos676SquareDensity.dens] using hM
  have hcard := hconc X Y I w η hX hIY hw hMsum hη hη1
  set M : ℝ := ∑ m ∈ I, Erdos676SquareDensity.dens w m with hMdef
  have hmass : Prove2MeSquareHitCounts.mass I w = M := by
    rw [hMdef, mass_eq_sum_dens]
  have htail : Prove2MeSquareHitCounts.tailProb a₀ I w X η =
      (((Finset.Icc 1 X).filter (fun n =>
        η * M ≤ |(Erdos676Concentration.hitCount w a₀ I n : ℝ) - M|)).card : ℝ) / X := by
    unfold Prove2MeSquareHitCounts.tailProb
    let S : Set ℕ := {n : ℕ | n ∈ Set.Icc 1 X ∧
        η * Prove2MeSquareHitCounts.mass I w ≤
          |(Prove2MeSquareHitCounts.countHits a₀ I w n : ℝ) -
            Prove2MeSquareHitCounts.mass I w|}
    let F : Finset ℕ := (Finset.Icc 1 X).filter (fun n =>
      η * M ≤ |(Erdos676Concentration.hitCount w a₀ I n : ℝ) - M|)
    have hset : S = (F : Set ℕ) := by
      ext n
      simp only [S, F, Set.mem_setOf_eq, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      rw [hitCount_eq_countHits, hmass]
    have hcard_eq : S.ncard = F.card := by
      rw [hset]
      simp
    change (S.ncard : ℝ) / X = (F.card : ℝ) / X
    rw [hcard_eq]
  rw [htail]
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
  have hratio : (((Finset.Icc 1 X).filter (fun n =>
        η * M ≤ |(Erdos676Concentration.hitCount w a₀ I n : ℝ) - M|)).card : ℝ) / X ≤
      (C * X / η ^ 2 * (Real.log (2 + M) / M +
        (∑ m ∈ I, (w m : ℝ)) ^ 2 / (X * M ^ 2))) / X :=
    div_le_div_of_nonneg_right hcard (le_of_lt hXpos)
  refine hratio.trans ?_
  have hMeq : M = Prove2MeSquareHitCounts.mass I w := hmass.symm
  rw [← hMeq]
  field_simp [hXpos.ne']
  exact le_rfl
