import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Botsford's interval-difference count: partial formalization

`d m` counts the distinct positive difference sets `Δ(A) = {x - y : x, y ∈ A, x > y}` of subsets
`A` of an interval of `m` integers (OEIS A067247). The written result
(`results/botsford-cycle-spectra/DIFFERENCES.md`) proves `d(m) = Θ(2^(m/2))`.

Proved here without extra hypotheses:
* the lower bound `2^(m/2) ≤ √2 · d(m)` for all `m` and `2^(m/2) = O(d(m))`;
* the normalization `d(m) = 1 + ∑_{1 ≤ n < m} g(n)` and the equivalence
  `d(m) = Θ(2^(m/2)) ↔ g(n) = O(2^(n/2))`, with explicit constants;
* the matching estimate and the parity-case count (Section 3): at most `1216 · 2^(n/2)`
  distinct difference sets of span `n` come from parity-type inputs.

Not proved: the stability estimate (Section 1) and the interval-case count (Section 2), which
use hypergraph containers, Green's arithmetic removal lemma and the boundary estimate (8).
They appear only as the named hypotheses `StabilityEstimate` and `IntervalCountBound` of
`d_isTheta_of_stability_of_intervalCount`. The upper half of the main theorem is therefore
**not** established unconditionally in this file.
-/

namespace BotsfordCycleSpectra

open Finset

/-- The positive difference set `Δ(A) = {x - y : x, y ∈ A, x > y}` of a finite set of integers. -/
def posDiff (A : Finset ℤ) : Finset ℤ :=
  ((A ×ˢ A).filter (fun p => p.2 < p.1)).image (fun p => p.1 - p.2)

theorem mem_posDiff {A : Finset ℤ} {z : ℤ} :
    z ∈ posDiff A ↔ ∃ x ∈ A, ∃ y ∈ A, y < x ∧ x - y = z := by
  unfold posDiff
  simp only [mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨⟨hx, hy⟩, hlt⟩, rfl⟩
    exact ⟨x, hx, y, hy, hlt, rfl⟩
  · rintro ⟨x, hx, y, hy, hlt, rfl⟩
    exact ⟨x, y, ⟨⟨hx, hy⟩, hlt⟩, rfl⟩

/-- `d m`: the number of distinct positive difference sets `Δ(A)` of subsets `A` of the
interval `{0, …, m-1}` of `m` integers (OEIS A067247). -/
def d (m : ℕ) : ℕ := ((Finset.Ico (0 : ℤ) m).powerset.image posDiff).card

/-- The same count for an arbitrary interval `{a, …, a+m-1}` of `m` integers. -/
def dOn (a : ℤ) (m : ℕ) : ℕ := ((Finset.Ico a (a + m)).powerset.image posDiff).card

theorem posDiff_map_add (A : Finset ℤ) (c : ℤ) :
    posDiff (A.map (addRightEmbedding c)) = posDiff A := by
  ext z
  simp only [mem_posDiff, mem_map, addRightEmbedding_apply]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hlt, rfl⟩
    exact ⟨x, hx, y, hy, by omega, by ring⟩
  · rintro ⟨x, hx, y, hy, hlt, rfl⟩
    exact ⟨x + c, ⟨x, hx, rfl⟩, y + c, ⟨y, hy, rfl⟩, by omega, by ring⟩

/-- The count does not depend on which interval of `m` integers is used. -/
theorem dOn_eq_d (a : ℤ) (m : ℕ) : dOn a m = d m := by
  unfold dOn d
  congr 1
  ext D
  simp only [mem_image, mem_powerset]
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨A.map (addRightEmbedding (-a)), ?_, posDiff_map_add _ _⟩
    intro z hz
    simp only [mem_map, addRightEmbedding_apply] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    have := hA hx
    simp only [mem_Ico] at this ⊢
    omega
  · rintro ⟨A, hA, rfl⟩
    refine ⟨A.map (addRightEmbedding a), ?_, posDiff_map_add _ _⟩
    intro z hz
    simp only [mem_map, addRightEmbedding_apply] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    have := hA hx
    simp only [mem_Ico] at this ⊢
    omega

/-! ## Lower bound -/

theorem d_zero : d 0 = 1 := by
  unfold d
  simp

/-- The repository's lower-bound construction: `{0} ∪ S` with `S` in the upper half. -/
theorem filter_posDiff_insert_zero {m h : ℕ} (hh : m ≤ 2 * h) {S : Finset ℤ}
    (hS : S ⊆ Finset.Ico (h : ℤ) m) :
    (posDiff (insert 0 S)).filter (fun z => (h : ℤ) ≤ z) = S := by
  ext z
  simp only [mem_filter, mem_posDiff, mem_insert]
  constructor
  · rintro ⟨⟨x, hx, y, hy, hlt, rfl⟩, hz⟩
    rcases hy with rfl | hy
    · rcases hx with rfl | hx
      · omega
      · simpa using hx
    · have h1 := mem_Ico.mp (hS hy)
      rcases hx with rfl | hx
      · omega
      · have h2 := mem_Ico.mp (hS hx)
        omega
  · intro hz
    have h1 := mem_Ico.mp (hS hz)
    exact ⟨⟨z, Or.inr hz, 0, Or.inl rfl, by omega, by ring⟩, h1.1⟩

theorem two_pow_half_le_d (m : ℕ) : 2 ^ (m / 2) ≤ d m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [d_zero]
  set h := (m + 1) / 2 with hh
  have hmh : m ≤ 2 * h := by omega
  have hcard : ((Finset.Ico (h : ℤ) m).powerset.image
      (fun S => posDiff (insert 0 S))).card = 2 ^ (m / 2) := by
    rw [card_image_of_injOn, card_powerset]
    · congr 1
      simp only [Int.card_Ico]
      omega
    · intro S hS T hT hST
      simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hS hT
      have := congrArg (fun D => D.filter (fun z => (h : ℤ) ≤ z)) hST
      simp only at this
      rwa [filter_posDiff_insert_zero hmh hS, filter_posDiff_insert_zero hmh hT] at this
  rw [← hcard]
  unfold d
  apply card_le_card
  intro D hD
  simp only [mem_image, mem_powerset] at hD ⊢
  obtain ⟨S, hS, rfl⟩ := hD
  refine ⟨insert 0 S, ?_, rfl⟩
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · simp only [mem_Ico]; omega
  · have := mem_Ico.mp (hS hz)
    simp only [mem_Ico]; omega


/-! ## Normalization of the endpoints -/

/-- Subsets of `{0, …, n}` containing both endpoints `0` and `n`. -/
def anchored (n : ℕ) : Finset (Finset ℤ) :=
  (Finset.Icc (0 : ℤ) n).powerset.filter (fun A => 0 ∈ A ∧ (n : ℤ) ∈ A)

/-- The distinct difference sets of inputs with endpoints `0, n`. -/
def spanImg (n : ℕ) : Finset (Finset ℤ) := (anchored n).image posDiff

/-- `g n`: the number of distinct difference sets of inputs with endpoints `0, n`. -/
def g (n : ℕ) : ℕ := (spanImg n).card

theorem mem_spanImg_max {n : ℕ} (hn : 1 ≤ n) {D : Finset ℤ} (hD : D ∈ spanImg n) :
    (n : ℤ) ∈ D ∧ ∀ z ∈ D, z ≤ n := by
  unfold spanImg anchored at hD
  simp only [mem_image, mem_filter, mem_powerset] at hD
  obtain ⟨A, ⟨hA, h0, hn'⟩, rfl⟩ := hD
  refine ⟨mem_posDiff.mpr ⟨n, hn', 0, h0, by omega, by ring⟩, ?_⟩
  intro z hz
  obtain ⟨x, hx, y, hy, hlt, rfl⟩ := mem_posDiff.mp hz
  have h1 := mem_Icc.mp (hA hx)
  have h2 := mem_Icc.mp (hA hy)
  omega

theorem image_eq_union (m : ℕ) :
    (Finset.Ico (0 : ℤ) m).powerset.image posDiff =
      {∅} ∪ (Finset.Ico 1 m).biUnion spanImg := by
  ext D
  simp only [mem_image, mem_powerset, mem_union, mem_singleton, mem_biUnion, mem_Ico]
  constructor
  · rintro ⟨A, hA, rfl⟩
    by_cases hE : posDiff A = ∅
    · exact Or.inl hE
    · right
      obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr hE
      obtain ⟨x, hx, y, hy, hlt, rfl⟩ := mem_posDiff.mp hz
      have hne : A.Nonempty := ⟨x, hx⟩
      set a := A.min' hne
      set b := A.max' hne
      have ha : a ∈ A := min'_mem A hne
      have hb : b ∈ A := max'_mem A hne
      have hya : a ≤ y := min'_le A y hy
      have hxb : x ≤ b := le_max' A x hx
      have ha0 := mem_Ico.mp (hA ha)
      have hb0 := mem_Ico.mp (hA hb)
      refine ⟨(b - a).toNat, ⟨by omega, by omega⟩, ?_⟩
      unfold spanImg anchored
      simp only [mem_image, mem_filter, mem_powerset]
      refine ⟨A.map (addRightEmbedding (-a)), ⟨?_, ?_, ?_⟩, posDiff_map_add _ _⟩
      · intro w hw
        simp only [mem_map, addRightEmbedding_apply] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        have h1 : a ≤ v := min'_le A v hv
        have h2 : v ≤ b := le_max' A v hv
        simp only [mem_Icc]; omega
      · simp only [mem_map, addRightEmbedding_apply]
        exact ⟨a, ha, by ring⟩
      · simp only [mem_map, addRightEmbedding_apply]
        exact ⟨b, hb, by omega⟩
  · rintro (rfl | ⟨n, ⟨hn1, hnm⟩, hD⟩)
    · exact ⟨∅, empty_subset _, by simp [posDiff]⟩
    · unfold spanImg anchored at hD
      simp only [mem_image, mem_filter, mem_powerset] at hD
      obtain ⟨A, ⟨hA, _, _⟩, rfl⟩ := hD
      refine ⟨A, ?_, rfl⟩
      intro z hz
      have := mem_Icc.mp (hA hz)
      simp only [mem_Ico]; omega

/-- `d(m) = 1 + ∑_{1 ≤ n < m} g(n)`: the empty difference set plus the spans. -/
theorem d_eq_one_add_sum (m : ℕ) : d m = 1 + ∑ n ∈ Finset.Ico 1 m, g n := by
  unfold d
  rw [image_eq_union, card_union_of_disjoint, card_singleton, card_biUnion]
  · rfl
  · intro n hn n' hn' hne
    simp only [coe_Ico, Set.mem_Ico] at hn hn'
    rw [Function.onFun, disjoint_left]
    intro D h1 h2
    have a1 := mem_spanImg_max hn.1 h1
    have a2 := mem_spanImg_max hn'.1 h2
    have := a1.2 _ a2.1
    have := a2.2 _ a1.1
    omega
  · rw [disjoint_singleton_left]
    simp only [mem_biUnion, mem_Ico, not_exists, not_and]
    intro n hn hD
    have := (mem_spanImg_max hn.1 hD).1
    simp at this

theorem g_le_d_succ (n : ℕ) : g n ≤ d (n + 1) := by
  unfold g d
  apply card_le_card
  intro D hD
  unfold spanImg anchored at hD
  simp only [mem_image, mem_filter, mem_powerset] at hD ⊢
  obtain ⟨A, ⟨hA, _, _⟩, rfl⟩ := hD
  refine ⟨A, ?_, rfl⟩
  intro z hz
  have := mem_Icc.mp (hA hz)
  simp only [mem_Ico]; omega

/-- The trivial bound `g(n) ≤ 2^(n-1)` for `n ≥ 1`. -/
theorem g_le_two_pow (n : ℕ) (hn : 1 ≤ n) : g n ≤ 2 ^ (n - 1) := by
  unfold g spanImg
  refine (card_image_le).trans ?_
  have : anchored n ⊆ (Finset.Ioo (0 : ℤ) n).powerset.image (fun S => insert 0 (insert (n : ℤ) S)) := by
    intro A hA
    unfold anchored at hA
    simp only [mem_filter, mem_powerset] at hA
    obtain ⟨hA, h0, hn'⟩ := hA
    simp only [mem_image, mem_powerset]
    refine ⟨A.filter (fun z => 0 < z ∧ z < n), ?_, ?_⟩
    · intro z hz
      simp only [mem_filter] at hz
      simp only [mem_Ioo]; exact hz.2
    · ext z
      simp only [mem_insert, mem_filter]
      constructor
      · rintro (rfl | rfl | ⟨hz, _⟩)
        · exact h0
        · exact hn'
        · exact hz
      · intro hz
        have := mem_Icc.mp (hA hz)
        by_cases h1 : z = 0
        · exact Or.inl h1
        · by_cases h2 : z = n
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨hz, by omega, by omega⟩)
  refine (card_le_card this).trans (card_image_le.trans ?_)
  rw [card_powerset, Int.card_Ioo]
  apply le_of_eq
  congr 1
  omega


/-! ## Real-valued forms -/

theorem two_rpow_half (m : ℕ) : (2 : ℝ) ^ ((m : ℝ) / 2) = Real.sqrt 2 ^ m := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

theorem sqrt_two_pow_le (m : ℕ) : Real.sqrt 2 ^ m ≤ Real.sqrt 2 * (2 : ℝ) ^ (m / 2) := by
  have hs : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  calc Real.sqrt 2 ^ m ≤ Real.sqrt 2 ^ (2 * (m / 2) + 1) := pow_le_pow_right₀ hs (by omega)
    _ = Real.sqrt 2 * (2 : ℝ) ^ (m / 2) := by
      rw [pow_succ, pow_mul, Real.sq_sqrt (by norm_num)]
      ring

/-- Explicit lower bound: `2^(m/2) ≤ √2 · d(m)` for every `m`. -/
theorem two_rpow_le_sqrt_two_mul_d (m : ℕ) :
    (2 : ℝ) ^ ((m : ℝ) / 2) ≤ Real.sqrt 2 * d m := by
  rw [two_rpow_half]
  refine (sqrt_two_pow_le m).trans ?_
  have h := two_pow_half_le_d m
  have : ((2 ^ (m / 2) : ℕ) : ℝ) ≤ (d m : ℝ) := by exact_mod_cast h
  push_cast at this
  exact mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg 2)

/-- Lower half of the main theorem: `2^(m/2) = O(d(m))`. -/
theorem two_rpow_isBigO_d :
    (fun m : ℕ => (2 : ℝ) ^ ((m : ℝ) / 2)) =O[Filter.atTop] (fun m => (d m : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (Real.sqrt 2) (Filter.Eventually.of_forall fun m => ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact two_rpow_le_sqrt_two_mul_d m

theorem sum_sqrt_two_pow_le (m : ℕ) :
    ∑ n ∈ Finset.range m, Real.sqrt 2 ^ n ≤ 3 * Real.sqrt 2 ^ m := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs' : Real.sqrt 2 < 3 / 2 := by nlinarith
  have hpos : (0 : ℝ) < Real.sqrt 2 - 1 := by linarith
  rw [geom_sum_eq (ne_of_gt hs), div_le_iff₀ hpos]
  have : (0 : ℝ) ≤ Real.sqrt 2 ^ m := by positivity
  nlinarith

/-- Explicit conditional upper bound: a span bound `g(n) ≤ C 2^(n/2)` gives
`d(m) ≤ (1 + 3C) 2^(m/2)` for every `m`. -/
theorem d_le_of_span_bound {C : ℝ} (hg : ∀ n, 1 ≤ n → (g n : ℝ) ≤ C * 2 ^ ((n : ℝ) / 2))
    (m : ℕ) : (d m : ℝ) ≤ (1 + 3 * C) * 2 ^ ((m : ℝ) / 2) := by
  have hC : 0 ≤ C := by
    have h1 := hg 1 le_rfl
    have : (0 : ℝ) ≤ g 1 := by positivity
    have hp : (0 : ℝ) < 2 ^ ((1 : ℕ) : ℝ) / 2 := by positivity
    by_contra hneg
    push Not at hneg
    have : C * 2 ^ (((1 : ℕ) : ℝ) / 2) < 0 :=
      mul_neg_of_neg_of_pos hneg (by positivity)
    linarith
  rw [d_eq_one_add_sum]
  push_cast
  rw [two_rpow_half]
  have h1 : ∑ n ∈ Finset.Ico 1 m, (g n : ℝ) ≤ ∑ n ∈ Finset.range m, C * Real.sqrt 2 ^ n := by
    calc ∑ n ∈ Finset.Ico 1 m, (g n : ℝ) ≤ ∑ n ∈ Finset.Ico 1 m, C * Real.sqrt 2 ^ n := by
          apply sum_le_sum
          intro n hn
          rw [← two_rpow_half]
          exact hg n (mem_Ico.mp hn).1
      _ ≤ ∑ n ∈ Finset.range m, C * Real.sqrt 2 ^ n := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro n hn; simp only [mem_Ico, mem_range] at hn ⊢; omega
          · intro n _ _; positivity
  rw [← mul_sum] at h1
  have h2 := sum_sqrt_two_pow_le m
  have h3 : (1 : ℝ) ≤ Real.sqrt 2 ^ m := one_le_pow₀ (by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num))
  nlinarith [mul_le_mul_of_nonneg_left h2 hC]

/-- The precise remaining analytic input: the span count is `O(2^(n/2))`. -/
def SpanBound : Prop :=
  (fun n : ℕ => (g n : ℝ)) =O[Filter.atTop] (fun n => (2 : ℝ) ^ ((n : ℝ) / 2))

/-- The repository's reduction, proved in both directions:
`d(m) = Θ(2^(m/2))` holds if and only if `g(n) = O(2^(n/2))`. -/
theorem d_isTheta_iff_spanBound :
    (fun m : ℕ => (d m : ℝ)) =Θ[Filter.atTop] (fun m => (2 : ℝ) ^ ((m : ℝ) / 2)) ↔
      SpanBound := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := h.1.bound
    unfold SpanBound
    refine Asymptotics.IsBigO.of_bound (C * Real.sqrt 2) ?_
    rw [Filter.eventually_atTop] at hC ⊢
    obtain ⟨N, hN⟩ := hC
    refine ⟨N, fun n hn => ?_⟩
    have := hN (n + 1) (by omega)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at this
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hg : (g n : ℝ) ≤ d (n + 1) := by exact_mod_cast g_le_d_succ n
    rw [two_rpow_half] at this ⊢
    calc (g n : ℝ) ≤ d (n + 1) := hg
      _ ≤ C * Real.sqrt 2 ^ (n + 1) := this
      _ = C * Real.sqrt 2 * Real.sqrt 2 ^ n := by ring
  · intro h
    refine ⟨?_, two_rpow_isBigO_d⟩
    obtain ⟨C, hC⟩ := h.bound
    rw [Filter.eventually_atTop] at hC
    obtain ⟨N, hN⟩ := hC
    -- a global bound on all spans
    set C' := max C (2 ^ N : ℝ) with hC'
    have hg : ∀ n, 1 ≤ n → (g n : ℝ) ≤ C' * 2 ^ ((n : ℝ) / 2) := by
      intro n hn
      by_cases hnN : N ≤ n
      · have := hN n hnN
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · have h1 : (g n : ℝ) ≤ 2 ^ (n - 1) := by exact_mod_cast g_le_two_pow n hn
        have h2 : (2 : ℝ) ^ (n - 1) ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) (by omega)
        have h3 : (1 : ℝ) ≤ 2 ^ ((n : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
        calc (g n : ℝ) ≤ 2 ^ N := h1.trans h2
          _ ≤ C' * 1 := by rw [mul_one]; exact le_max_right _ _
          _ ≤ C' * 2 ^ ((n : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left h3 ((by positivity : (0 : ℝ) ≤ 2 ^ N).trans (le_max_right _ _))
    refine Asymptotics.IsBigO.of_bound (1 + 3 * C') (Filter.Eventually.of_forall fun m => ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact d_le_of_span_bound hg m


/-! ## The matching estimate

If `L` is a set of left endpoints of pairwise disjoint pairs `{a, a + δ}` inside `U`, the
subsets of `U` containing no full pair number at most `2^|U| (3/4)^|L|`. -/

theorem avoid_card_mul (L : Finset ℤ) {δ : ℤ} (hδ : δ ≠ 0) :
    ∀ (U : Finset ℤ), L ⊆ U → (∀ a ∈ L, a + δ ∈ U) → (∀ a ∈ L, a + δ ∉ L) →
    (U.powerset.filter (fun X => ∀ a ∈ L, ¬ (a ∈ X ∧ a + δ ∈ X))).card * 4 ^ L.card
      ≤ 2 ^ U.card * 3 ^ L.card := by
  induction L using Finset.induction_on with
  | empty =>
    intro U _ _ _
    simp only [card_empty, pow_zero, mul_one]
    exact (card_filter_le _ _).trans (by rw [card_powerset])
  | insert a L haL ih =>
    intro U hLU hLU' hdisj
    have haU : a ∈ U := hLU (mem_insert_self a L)
    have haU' : a + δ ∈ U := hLU' a (mem_insert_self a L)
    have hne : a ≠ a + δ := by omega
    set U' := (U.erase (a + δ)).erase a with hU'
    have hU'card : U'.card + 2 = U.card := by
      rw [hU', card_erase_of_mem (mem_erase.mpr ⟨hne, haU⟩), card_erase_of_mem haU']
      have : 2 ≤ U.card := by
        have : ({a, a + δ} : Finset ℤ) ⊆ U := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have h2 := card_le_card this
        rwa [card_pair hne] at h2
      omega
    have h1 : L ⊆ U' := by
      intro b hb
      have hbU := hLU (mem_insert_of_mem hb)
      have hba : b ≠ a := fun h => haL (h ▸ hb)
      have hbad : b ≠ a + δ := fun h => hdisj a (mem_insert_self a L) (h ▸ mem_insert_of_mem hb)
      exact mem_erase.mpr ⟨hba, mem_erase.mpr ⟨hbad, hbU⟩⟩
    have h2 : ∀ b ∈ L, b + δ ∈ U' := by
      intro b hb
      have hbU := hLU' b (mem_insert_of_mem hb)
      have hba : b + δ ≠ a := fun h => hdisj b (mem_insert_of_mem hb) (h ▸ mem_insert_self a L)
      have hbad : b + δ ≠ a + δ := by
        intro h; exact haL ((by omega : b = a) ▸ hb)
      exact mem_erase.mpr ⟨hba, mem_erase.mpr ⟨hbad, hbU⟩⟩
    have h3 : ∀ b ∈ L, b + δ ∉ L := fun b hb h => hdisj b (mem_insert_of_mem hb) (mem_insert_of_mem h)
    have ih' := ih U' h1 h2 h3
    set T : Finset (Finset ℤ) := {∅, {a}, {a + δ}}
    have hT : T.card ≤ 3 := card_le_three
    have hmain : (U.powerset.filter (fun X => ∀ b ∈ insert a L, ¬ (b ∈ X ∧ b + δ ∈ X))).card ≤
        (U'.powerset.filter (fun X => ∀ b ∈ L, ¬ (b ∈ X ∧ b + δ ∈ X))).card * 3 := by
      refine le_trans ?_ (Nat.mul_le_mul_left _ hT)
      rw [← card_product]
      refine card_le_card_of_injOn (fun X => (X ∩ U', X ∩ {a, a + δ})) ?_ ?_
      · intro X hX
        simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq, forall_mem_insert] at hX
        obtain ⟨hXU, hXa, hXL⟩ := hX
        simp only [coe_product, Set.mem_prod, coe_filter, mem_powerset, Set.mem_ofPred_eq]
        refine ⟨⟨inter_subset_right, fun b hb hb' => hXL b hb
          ⟨(mem_inter.mp hb'.1).1, (mem_inter.mp hb'.2).1⟩⟩, ?_⟩
        simp only [T, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
        by_cases ha : a ∈ X
        · have hb : a + δ ∉ X := fun h => hXa ⟨ha, h⟩
          right; left
          ext z; simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hz, rfl | rfl⟩
            · rfl
            · exact absurd hz hb
          · rintro rfl; exact ⟨ha, Or.inl rfl⟩
        · by_cases hb : a + δ ∈ X
          · right; right
            ext z; simp only [mem_inter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hz, rfl | rfl⟩
              · exact absurd hz ha
              · rfl
            · rintro rfl; exact ⟨hb, Or.inr rfl⟩
          · left
            ext z; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false,
              not_and]
            rintro hz (rfl | rfl)
            · exact ha hz
            · exact hb hz
      · intro X hX Y hY hXY
        simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hX hY
        simp only [Prod.mk.injEq] at hXY
        obtain ⟨e1, e2⟩ := hXY
        ext z
        have key : ∀ W : Finset ℤ, W ⊆ U → (z ∈ W ↔ z ∈ W ∩ U' ∨ z ∈ W ∩ {a, a + δ}) := by
          intro W hW
          constructor
          · intro hz
            by_cases h : z = a ∨ z = a + δ
            · right; simp only [mem_inter, mem_insert, mem_singleton]; exact ⟨hz, h⟩
            · left
              push Not at h
              exact mem_inter.mpr ⟨hz, mem_erase.mpr ⟨h.1, mem_erase.mpr ⟨h.2, hW hz⟩⟩⟩
          · rintro (h | h) <;> exact (mem_inter.mp h).1
        rw [key X hX.1, key Y hY.1, e1, e2]
    have hpow : 2 ^ U.card = 2 ^ U'.card * 4 := by
      rw [← hU'card, pow_add]; norm_num
    rw [card_insert_of_notMem haL, pow_succ, pow_succ, hpow]
    calc _ = (U.powerset.filter (fun X => ∀ b ∈ insert a L, ¬ (b ∈ X ∧ b + δ ∈ X))).card
          * 4 ^ L.card * 4 := by ring
      _ ≤ (U'.powerset.filter (fun X => ∀ b ∈ L, ¬ (b ∈ X ∧ b + δ ∈ X))).card * 3
          * 4 ^ L.card * 4 := by gcongr
      _ = ((U'.powerset.filter (fun X => ∀ b ∈ L, ¬ (b ∈ X ∧ b + δ ∈ X))).card
          * 4 ^ L.card) * 12 := by ring
      _ ≤ (2 ^ U'.card * 3 ^ L.card) * 12 := by gcongr
      _ = _ := by ring


/-! ## Counting the parity case -/

theorem posDiff_mono {A B : Finset ℤ} (h : A ⊆ B) : posDiff A ⊆ posDiff B := by
  intro z hz
  obtain ⟨x, hx, y, hy, hlt, rfl⟩ := mem_posDiff.mp hz
  exact mem_posDiff.mpr ⟨x, h hx, y, h hy, hlt, rfl⟩

/-- The positions `c, c+2, …` of `{0, …, n}` (with `c ∈ {0,1}`). -/
def parityClass (n c : ℕ) : Finset ℤ :=
  (range ((n + 2 - c) / 2)).image (fun i : ℕ => (c : ℤ) + 2 * i)

theorem card_parityClass (n c : ℕ) : (parityClass n c).card = (n + 2 - c) / 2 := by
  unfold parityClass
  rw [card_image_of_injective _ (fun i j h => by omega), card_range]

theorem good_count_ge (N k : ℕ) (hk : 1 ≤ k) :
    N ≤ 2 * ((range N).filter (fun i => (i / k) % 2 = 0)).card := by
  have htot := card_filter_add_card_filter_not
    (s := range N) (fun i => (i / k) % 2 = 0)
  rw [card_range] at htot
  have hle : ((range N).filter (fun i => ¬ (i / k) % 2 = 0)).card ≤
      ((range N).filter (fun i => (i / k) % 2 = 0)).card := by
    refine card_le_card_of_injOn (fun i => i - k) ?_ ?_
    · intro i hi
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hi ⊢
      have hik : k ≤ i := by
        by_contra h
        push Not at h
        rw [Nat.div_eq_of_lt h] at hi
        exact hi.2 rfl
      have hdiv : (i - k) / k = i / k - 1 := by
        have : i - k + k = i := by omega
        have h2 : (i - k + k) / k = (i - k) / k + 1 := Nat.add_div_right _ (by omega)
        rw [this] at h2
        rw [h2, Nat.add_sub_cancel]
      refine ⟨by omega, ?_⟩
      rw [hdiv]
      have : 1 ≤ i / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
    · intro i hi j hj hij
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hi hj hij
      have hik : k ≤ i := by
        by_contra h; push Not at h; rw [Nat.div_eq_of_lt h] at hi; exact hi.2 rfl
      have hjk : k ≤ j := by
        by_contra h; push Not at h; rw [Nat.div_eq_of_lt h] at hj; exact hj.2 rfl
      omega
  omega

/-- Left endpoints of disjoint pairs at distance `2k` in `parityClass n c`. -/
def pairLefts (n c k : ℕ) : Finset ℤ :=
  ((range ((n + 2 - c) / 2 - k)).filter (fun i => (i / k) % 2 = 0)).image
    (fun i : ℕ => (c : ℤ) + 2 * i)

theorem card_pairLefts (n c k : ℕ) (hk : 1 ≤ k) :
    (n + 2 - c) / 2 - k ≤ 2 * (pairLefts n c k).card := by
  unfold pairLefts
  rw [card_image_of_injective _ (fun i j h => by omega)]
  exact good_count_ge _ _ hk

/-- Subsets of the parity class missing the even difference `2k`. -/
theorem bad_card_le (n c k : ℕ) (hk : 1 ≤ k) :
    (((parityClass n c).powerset.filter (fun X => ((2 * k : ℕ) : ℤ) ∉ posDiff X)).card : ℝ)
      ≤ 2 ^ ((n + 2 - c) / 2) * (7 / 8 : ℝ) ^ ((n + 2 - c) / 2 - k) := by
  set L := pairLefts n c k
  set U := parityClass n c
  have hδ : ((2 * k : ℕ) : ℤ) ≠ 0 := by omega
  have hsub : U.powerset.filter (fun X => ((2 * k : ℕ) : ℤ) ∉ posDiff X) ⊆
      U.powerset.filter (fun X => ∀ a ∈ L, ¬ (a ∈ X ∧ a + ((2 * k : ℕ) : ℤ) ∈ X)) := by
    intro X hX
    simp only [mem_filter] at hX ⊢
    refine ⟨hX.1, fun a _ h => hX.2 (mem_posDiff.mpr ⟨_, h.2, a, h.1, by omega, by ring⟩)⟩
  have hLU : L ⊆ U := by
    intro z hz
    simp only [L, U, pairLefts, parityClass, mem_image, mem_filter, mem_range] at hz ⊢
    obtain ⟨i, ⟨hi, _⟩, rfl⟩ := hz
    exact ⟨i, by omega, rfl⟩
  have hLU' : ∀ a ∈ L, a + ((2 * k : ℕ) : ℤ) ∈ U := by
    intro z hz
    simp only [L, U, pairLefts, parityClass, mem_image, mem_filter, mem_range] at hz ⊢
    obtain ⟨i, ⟨hi, _⟩, rfl⟩ := hz
    exact ⟨i + k, by omega, by push_cast; ring⟩
  have hdisj : ∀ a ∈ L, a + ((2 * k : ℕ) : ℤ) ∉ L := by
    intro z hz hz'
    simp only [L, pairLefts, mem_image, mem_filter, mem_range] at hz hz'
    obtain ⟨i, ⟨hi, hi2⟩, rfl⟩ := hz
    obtain ⟨j, ⟨hj, hj2⟩, hj3⟩ := hz'
    have hji : j = i + k := by push_cast at hj3; omega
    rw [hji, Nat.add_div_right _ (by omega)] at hj2
    omega
  have hm := avoid_card_mul L hδ U hLU hLU' hdisj
  have hc := card_le_card hsub
  have hLc := card_pairLefts n c k hk
  rw [card_parityClass] at hm
  set B := (U.powerset.filter (fun X => ((2 * k : ℕ) : ℤ) ∉ posDiff X)).card
  set B' := (U.powerset.filter (fun X => ∀ a ∈ L, ¬ (a ∈ X ∧ a + ((2 * k : ℕ) : ℤ) ∈ X))).card
  have h1 : (B : ℝ) * 4 ^ L.card ≤ 2 ^ ((n + 2 - c) / 2) * 3 ^ L.card := by
    have : B * 4 ^ L.card ≤ 2 ^ ((n + 2 - c) / 2) * 3 ^ L.card :=
      (Nat.mul_le_mul_right _ hc).trans hm
    exact_mod_cast this
  have h2 : (B : ℝ) ≤ 2 ^ ((n + 2 - c) / 2) * (3 / 4 : ℝ) ^ L.card := by
    rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    exact h1
  have h3 : (3 / 4 : ℝ) ^ L.card ≤ (7 / 8 : ℝ) ^ ((n + 2 - c) / 2 - k) := by
    calc (3 / 4 : ℝ) ^ L.card ≤ ((7 / 8 : ℝ) ^ 2) ^ L.card := by
          gcongr; norm_num
      _ = (7 / 8 : ℝ) ^ (2 * L.card) := by rw [← pow_mul]
      _ ≤ (7 / 8 : ℝ) ^ ((n + 2 - c) / 2 - k) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hLc
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))


theorem geom_tail_le (s : ℕ) : ∀ K, K ≤ s →
    ∑ k ∈ Ioc 0 K, (7 / 8 : ℝ) ^ (s - k) ≤ 8 * (7 / 8 : ℝ) ^ (s - K) := by
  intro K
  induction K with
  | zero => intro _; simp only [Ioc_self, sum_empty]; positivity
  | succ K ih =>
    intro hK
    rw [sum_Ioc_succ_top (by omega)]
    have h1 := ih (by omega)
    have h2 : (7 / 8 : ℝ) ^ (s - K) = (7 / 8 : ℝ) ^ (s - (K + 1)) * (7 / 8) := by
      rw [← pow_succ]; congr 1; omega
    rw [h2] at h1
    have : (0 : ℝ) ≤ (7 / 8 : ℝ) ^ (s - (K + 1)) := by positivity
    linarith

/-- The distinct outputs for a fixed exceptional point `x`: `x` together with any subset of
the opposite parity class of `{0, …, n}`. -/
def outputsAt (n x : ℕ) : Finset (Finset ℤ) :=
  (parityClass n ((x + 1) % 2)).powerset.image (fun A' => posDiff (insert (x : ℤ) A'))

theorem card_odd_Icc_le (N : ℕ) :
    ((Icc (1 : ℤ) N).filter (fun z => z % 2 = 1)).card ≤ (N + 1) / 2 := by
  have : (Icc (1 : ℤ) N).filter (fun z => z % 2 = 1) ⊆
      (range ((N + 1) / 2)).image (fun i : ℕ => 2 * (i : ℤ) + 1) := by
    intro z hz
    simp only [mem_filter, mem_Icc] at hz
    simp only [mem_image, mem_range]
    exact ⟨((z - 1) / 2).toNat, by omega, by omega⟩
  exact (card_le_card this).trans (card_image_le.trans (by rw [card_range]))

theorem card_even_Ioc_le (a n : ℕ) :
    ((Ioc ((2 * a : ℕ) : ℤ) n).filter (fun z => z % 2 = 0)).card ≤ (n - 2 * a) / 2 := by
  have : (Ioc ((2 * a : ℕ) : ℤ) n).filter (fun z => z % 2 = 0) ⊆
      (range ((n - 2 * a) / 2)).image (fun i : ℕ => 2 * (a : ℤ) + 2 + 2 * (i : ℤ)) := by
    intro z hz
    simp only [mem_filter, mem_Ioc] at hz
    simp only [mem_image, mem_range]
    exact ⟨((z - 2 * a - 2) / 2).toNat, by omega, by omega⟩
  exact (card_le_card this).trans (card_image_le.trans (by rw [card_range]))

theorem card_outputsAt_le (n x : ℕ) (hx : x ≤ n) :
    ((outputsAt n x).card : ℝ) ≤ 19 * Real.sqrt 2 ^ n * (7 / 8 : ℝ) ^ (min x (n - x) / 4) := by
  set c := (x + 1) % 2 with hc
  set s := (n + 2 - c) / 2 with hs
  set q := min x (n - x) with hq
  set j := q / 4 with hj
  set K := s - 1 - j with hK
  clear_value c s q j K
  set P := parityClass n c with hPdef
  set f : Finset ℤ → Finset ℤ := fun A' => posDiff (insert (x : ℤ) A') with hf
  set Bad := P.powerset.filter (fun X => ∃ k ∈ Ioc 0 K, ((2 * k : ℕ) : ℤ) ∉ posDiff X)
  set Good := P.powerset.filter (fun X => ¬ ∃ k ∈ Ioc 0 K, ((2 * k : ℕ) : ℤ) ∉ posDiff X)
  set R := (Icc (1 : ℤ) ((n - q : ℕ) : ℤ)).filter (fun z => z % 2 = 1) ∪
    (Ioc ((2 * K : ℕ) : ℤ) (n : ℤ)).filter (fun z => z % 2 = 0) with hR
  set E := (Ioc 0 K).image (fun k : ℕ => ((2 * k : ℕ) : ℤ)) with hE
  have hPmem : ∀ u ∈ P, ∃ i : ℕ, i < s ∧ u = (c : ℤ) + 2 * i := by
    intro u hu
    simp only [hPdef, parityClass, mem_image, mem_range] at hu
    obtain ⟨i, hi, rfl⟩ := hu
    exact ⟨i, by omega, rfl⟩
  -- splitting the outputs
  have hsplit : outputsAt n x ⊆ Bad.image f ∪ Good.image f := by
    intro D hD
    simp only [outputsAt, mem_image, ← hc, ← hPdef] at hD
    obtain ⟨X, hX, rfl⟩ := hD
    by_cases hb : ∃ k ∈ Ioc 0 K, ((2 * k : ℕ) : ℤ) ∉ posDiff X
    · exact mem_union_left _ (mem_image.mpr ⟨X, mem_filter.mpr ⟨hX, hb⟩, rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨X, mem_filter.mpr ⟨hX, hb⟩, rfl⟩)
  -- the bad inputs
  have hBad : (Bad.card : ℝ) ≤ 8 * 2 ^ s * (7 / 8 : ℝ) ^ j := by
    have hsub : Bad ⊆ (Ioc 0 K).biUnion
        (fun k => P.powerset.filter (fun X => ((2 * k : ℕ) : ℤ) ∉ posDiff X)) := by
      intro X hX
      simp only [Bad, mem_filter] at hX
      obtain ⟨hX, k, hk, hk'⟩ := hX
      exact mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨hX, hk'⟩⟩
    have h1 : (Bad.card : ℝ) ≤ ∑ k ∈ Ioc 0 K,
        ((P.powerset.filter (fun X => ((2 * k : ℕ) : ℤ) ∉ posDiff X)).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    have h2 : ∑ k ∈ Ioc 0 K,
        ((P.powerset.filter (fun X => ((2 * k : ℕ) : ℤ) ∉ posDiff X)).card : ℝ) ≤
        ∑ k ∈ Ioc 0 K, (2 : ℝ) ^ s * (7 / 8 : ℝ) ^ (s - k) := by
      apply sum_le_sum
      intro k hk
      have := bad_card_le n c k (mem_Ioc.mp hk).1
      rwa [← hs, ← hPdef] at this
    rw [← mul_sum] at h2
    have h3 := geom_tail_le s K (by omega)
    have h4 : (7 / 8 : ℝ) ^ (s - K) ≤ (7 / 8 : ℝ) ^ j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc (Bad.card : ℝ) ≤ 2 ^ s * ∑ k ∈ Ioc 0 K, (7 / 8 : ℝ) ^ (s - k) := h1.trans h2
      _ ≤ 2 ^ s * (8 * (7 / 8 : ℝ) ^ j) := by gcongr; exact h3.trans (by linarith)
      _ = 8 * 2 ^ s * (7 / 8 : ℝ) ^ j := by ring
  -- the good inputs: outputs are determined by their trace on R
  have hGood : (Good.image f).card ≤ 2 ^ R.card := by
    have hstruct : ∀ X ∈ Good, f X ⊆ R ∪ E ∧ E ⊆ f X := by
      intro X hX
      simp only [Good, mem_filter, mem_powerset, not_exists, not_and, not_not] at hX
      obtain ⟨hXP, hgood⟩ := hX
      constructor
      · intro z hz
        obtain ⟨u, hu, v, hv, hlt, rfl⟩ := mem_posDiff.mp hz
        rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hv with rfl | hv
        · omega
        · obtain ⟨i, hi, rfl⟩ := hPmem v (hXP hv)
          apply mem_union_left
          simp only [hR, mem_union, mem_filter, mem_Icc]
          left; omega
        · obtain ⟨i, hi, rfl⟩ := hPmem u (hXP hu)
          apply mem_union_left
          simp only [hR, mem_union, mem_filter, mem_Icc]
          left; omega
        · obtain ⟨i, hi, rfl⟩ := hPmem u (hXP hu)
          obtain ⟨i', hi', rfl⟩ := hPmem v (hXP hv)
          by_cases hk : i - i' ≤ K
          · apply mem_union_right
            simp only [hE, mem_image, mem_Ioc]
            exact ⟨i - i', ⟨by omega, hk⟩, by omega⟩
          · apply mem_union_left
            simp only [hR, mem_union, mem_filter, mem_Ioc]
            right; omega
      · intro z hz
        simp only [hE, mem_image] at hz
        obtain ⟨k, hk, rfl⟩ := hz
        exact posDiff_mono (subset_insert _ _) (hgood k hk)
    have hrec : ∀ X ∈ Good, f X = (f X ∩ R) ∪ E := by
      intro X hX
      obtain ⟨h1, h2⟩ := hstruct X hX
      ext z
      simp only [mem_union, mem_inter]
      constructor
      · intro hz
        rcases mem_union.mp (h1 hz) with h | h
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr h
      · rintro (⟨hz, _⟩ | hz)
        · exact hz
        · exact h2 hz
    rw [← card_powerset]
    refine card_le_card_of_injOn (fun D => D ∩ R) ?_ ?_
    · intro D _
      simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
      exact inter_subset_right
    · intro D1 hD1 D2 hD2 h
      simp only [coe_image, Set.mem_image, mem_coe] at hD1 hD2
      obtain ⟨X1, hX1, rfl⟩ := hD1
      obtain ⟨X2, hX2, rfl⟩ := hD2
      simp only at h
      rw [hrec X1 hX1, hrec X2 hX2, h]
  have hRcard : 2 * R.card + 2 * j ≤ n + 3 := by
    have h1 := card_union_le
      ((Icc (1 : ℤ) ((n - q : ℕ) : ℤ)).filter (fun z => z % 2 = 1))
      ((Ioc ((2 * K : ℕ) : ℤ) (n : ℤ)).filter (fun z => z % 2 = 0))
    have h2 := card_odd_Icc_le (n - q)
    have h3 := card_even_Ioc_le K n
    rw [← hR] at h1
    omega
  -- assembling
  have hsq : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  have hs2 : (2 : ℝ) ^ s ≤ 2 * Real.sqrt 2 ^ n := by
    calc (2 : ℝ) ^ s ≤ 2 ^ (n / 2 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 2 * (Real.sqrt 2 ^ 2) ^ (n / 2) := by rw [hsq2, pow_succ]; ring
      _ = 2 * Real.sqrt 2 ^ (2 * (n / 2)) := by rw [← pow_mul]
      _ ≤ 2 * Real.sqrt 2 ^ n := by gcongr; omega
  have hR2 : (2 : ℝ) ^ R.card * 2 ^ j ≤ 3 * Real.sqrt 2 ^ n := by
    calc (2 : ℝ) ^ R.card * 2 ^ j = Real.sqrt 2 ^ (2 * R.card + 2 * j) := by
          rw [pow_add, pow_mul, pow_mul, hsq2]
      _ ≤ Real.sqrt 2 ^ (n + 3) := pow_le_pow_right₀ hsq hRcard
      _ = Real.sqrt 2 ^ n * (Real.sqrt 2 ^ 2 * Real.sqrt 2) := by ring
      _ ≤ Real.sqrt 2 ^ n * (2 * (3 / 2)) := by
          rw [hsq2]; gcongr
      _ = 3 * Real.sqrt 2 ^ n := by ring
  have hR3 : (2 : ℝ) ^ R.card ≤ 3 * Real.sqrt 2 ^ n * (7 / 8 : ℝ) ^ j := by
    have hj2 : (1 : ℝ) ≤ 2 ^ j * (7 / 8 : ℝ) ^ j := by
      rw [← mul_pow]; exact one_le_pow₀ (by norm_num)
    have : (0 : ℝ) ≤ 2 ^ R.card := by positivity
    have hρ : (0 : ℝ) ≤ (7 / 8 : ℝ) ^ j := by positivity
    calc (2 : ℝ) ^ R.card ≤ 2 ^ R.card * (2 ^ j * (7 / 8 : ℝ) ^ j) := by nlinarith
      _ = (2 ^ R.card * 2 ^ j) * (7 / 8 : ℝ) ^ j := by ring
      _ ≤ 3 * Real.sqrt 2 ^ n * (7 / 8 : ℝ) ^ j := mul_le_mul_of_nonneg_right hR2 hρ
  have hcard : ((outputsAt n x).card : ℝ) ≤ Bad.card + (Good.image f).card := by
    have := (card_le_card hsplit).trans (card_union_le _ _)
    exact_mod_cast this.trans (Nat.add_le_add_right card_image_le _)
  have hGood' : ((Good.image f).card : ℝ) ≤ 2 ^ R.card := by exact_mod_cast hGood
  have hpos : (0 : ℝ) ≤ (7 / 8 : ℝ) ^ j := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hs2 hpos]


theorem sum_range_four_mul (f : ℕ → ℝ) (M : ℕ) :
    ∑ x ∈ range (4 * M), f (x / 4) = 4 * ∑ y ∈ range M, f y := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 4 * (M + 1) = 4 * M + 1 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_range_succ, ih, sum_range_succ]
    have e0 : (4 * M) / 4 = M := by omega
    have e1 : (4 * M + 1) / 4 = M := by omega
    have e2 : (4 * M + 1 + 1) / 4 = M := by omega
    have e3 : (4 * M + 1 + 1 + 1) / 4 = M := by omega
    rw [e0, e1, e2, e3]
    ring

theorem sum_range_pow_div_four_le (N : ℕ) :
    ∑ x ∈ range N, (7 / 8 : ℝ) ^ (x / 4) ≤ 32 := by
  calc ∑ x ∈ range N, (7 / 8 : ℝ) ^ (x / 4) ≤ ∑ x ∈ range (4 * N), (7 / 8 : ℝ) ^ (x / 4) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro x hx; simp only [mem_range] at hx ⊢; omega
        · intro _ _ _; positivity
    _ = 4 * ∑ y ∈ range N, (7 / 8 : ℝ) ^ y := sum_range_four_mul (fun y => (7 / 8 : ℝ) ^ y) N
    _ ≤ 4 * 8 := by
        gcongr
        rw [geom_sum_eq (by norm_num)]
        have : (0 : ℝ) ≤ (7 / 8 : ℝ) ^ N := by positivity
        have : (7 / 8 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        rw [div_le_iff_of_neg (by norm_num)]
        linarith
    _ = 32 := by norm_num

theorem sum_min_le (n : ℕ) :
    ∑ x ∈ range (n + 1), (7 / 8 : ℝ) ^ (min x (n - x) / 4) ≤ 64 := by
  have h1 : ∀ x ∈ range (n + 1), (7 / 8 : ℝ) ^ (min x (n - x) / 4) ≤
      (7 / 8 : ℝ) ^ (x / 4) + (7 / 8 : ℝ) ^ ((n - x) / 4) := by
    intro x _
    rcases le_total x (n - x) with h | h
    · rw [min_eq_left h]
      have : (0 : ℝ) ≤ (7 / 8 : ℝ) ^ ((n - x) / 4) := by positivity
      linarith
    · rw [min_eq_right h]
      have : (0 : ℝ) ≤ (7 / 8 : ℝ) ^ (x / 4) := by positivity
      linarith
  have h2 : ∑ x ∈ range (n + 1), (7 / 8 : ℝ) ^ ((n - x) / 4) =
      ∑ x ∈ range (n + 1), (7 / 8 : ℝ) ^ (x / 4) := by
    have := sum_range_reflect (fun x => (7 / 8 : ℝ) ^ (x / 4)) (n + 1)
    simpa using this
  calc _ ≤ ∑ x ∈ range (n + 1), ((7 / 8 : ℝ) ^ (x / 4) + (7 / 8 : ℝ) ^ ((n - x) / 4)) :=
        sum_le_sum h1
    _ = 2 * ∑ x ∈ range (n + 1), (7 / 8 : ℝ) ^ (x / 4) := by rw [sum_add_distrib, h2]; ring
    _ ≤ 2 * 32 := by gcongr; exact sum_range_pow_div_four_le _
    _ = 64 := by norm_num

/-- A parity-type input: all points but one exceptional point `x` lie in the parity class
opposite to `x` (the family `𝒫_n` of the asymptotic refinement, with no restriction on the
position of the exceptional point). -/
def IsParityType (A : Finset ℤ) : Prop := ∃ x ∈ A, ∀ a ∈ A, a ≠ x → Odd (a - x)

open scoped Classical in
/-- The distinct difference sets of parity-type inputs with endpoints `0, n`. -/
noncomputable def parityImg (n : ℕ) : Finset (Finset ℤ) :=
  ((anchored n).filter IsParityType).image posDiff

theorem parityImg_subset (n : ℕ) :
    parityImg n ⊆ (range (n + 1)).biUnion (outputsAt n) := by
  classical
  intro D hD
  unfold parityImg anchored at hD
  simp only [mem_image, mem_filter, mem_powerset] at hD
  obtain ⟨A, ⟨⟨hA, _, _⟩, x, hx, hodd⟩, rfl⟩ := hD
  have hx0 := mem_Icc.mp (hA hx)
  refine mem_biUnion.mpr ⟨x.toNat, mem_range.mpr (by omega), ?_⟩
  unfold outputsAt
  refine mem_image.mpr ⟨A.erase x, ?_, ?_⟩
  · rw [mem_powerset]
    intro a ha
    obtain ⟨hax, haA⟩ := mem_erase.mp ha
    obtain ⟨m, hm⟩ := hodd a haA hax
    have ha0 := mem_Icc.mp (hA haA)
    unfold parityClass
    rw [mem_image]
    refine ⟨((a - ((x.toNat + 1) % 2 : ℕ)) / 2).toNat, mem_range.mpr ?_, ?_⟩ <;> omega
  · congr 1
    rw [Int.toNat_of_nonneg hx0.1, insert_erase hx]

/-- **Parity case count** (Section 3 of the interval-difference proof): the number of distinct
difference sets of parity-type inputs with endpoints `0, n` is at most `1216 · 2^(n/2)`. -/
theorem card_parityImg_le (n : ℕ) :
    ((parityImg n).card : ℝ) ≤ 1216 * (2 : ℝ) ^ ((n : ℝ) / 2) := by
  have h1 : ((parityImg n).card : ℝ) ≤ ∑ x ∈ range (n + 1), ((outputsAt n x).card : ℝ) := by
    exact_mod_cast (card_le_card (parityImg_subset n)).trans card_biUnion_le
  have h2 : ∑ x ∈ range (n + 1), ((outputsAt n x).card : ℝ) ≤
      ∑ x ∈ range (n + 1), 19 * Real.sqrt 2 ^ n * (7 / 8 : ℝ) ^ (min x (n - x) / 4) := by
    apply sum_le_sum
    intro x hx
    exact card_outputsAt_le n x (by simp only [mem_range] at hx; omega)
  rw [← mul_sum] at h2
  have h3 := sum_min_le n
  rw [two_rpow_half]
  have : (0 : ℝ) ≤ 19 * Real.sqrt 2 ^ n := by positivity
  calc ((parityImg n).card : ℝ) ≤ 19 * Real.sqrt 2 ^ n *
        ∑ x ∈ range (n + 1), (7 / 8 : ℝ) ^ (min x (n - x) / 4) := h1.trans h2
    _ ≤ 19 * Real.sqrt 2 ^ n * 64 := mul_le_mul_of_nonneg_left h3 this
    _ = 1216 * Real.sqrt 2 ^ n := by ring


/-! ## The remaining structure of the upper bound

The written proof splits the span-`n` outputs into the interval family `ℐ_n`, the parity
family `𝒫_n` and an exponentially small remainder. The parity count is proved above
(`card_parityImg_le`). The stability estimate and the interval count rest on hypergraph
containers and Green's arithmetic removal lemma, which are not formalized here; they are
isolated below as the two named propositions `StabilityEstimate` and `IntervalCountBound`. -/

/-- An interval-type input with endpoints `0, n`: after reflecting if necessary, every point
except the endpoint `0` lies in `[0.49 n, n]` (the family `ℐ_n` of the asymptotic refinement). -/
def IsIntervalType (n : ℕ) (A : Finset ℤ) : Prop :=
  (∀ a ∈ A, a ≠ 0 → 49 * (n : ℤ) ≤ 100 * a) ∨ (∀ a ∈ A, a ≠ n → 100 * a ≤ 51 * (n : ℤ))

open scoped Classical in
/-- The distinct difference sets of interval-type inputs with endpoints `0, n`. -/
noncomputable def intervalImg (n : ℕ) : Finset (Finset ℤ) :=
  ((anchored n).filter (IsIntervalType n)).image posDiff

/-- The stability estimate of the written proof (Section 1), in the form used by the
asymptotic refinement: all but `O(2^((1/2-ρ)n))` span-`n` outputs are of interval or parity
type. Not proved here (it uses hypergraph containers and arithmetic removal). -/
def StabilityEstimate : Prop :=
  ∃ ρ C : ℝ, 0 < ρ ∧ ∀ n : ℕ,
    ((spanImg n \ (intervalImg n ∪ parityImg n)).card : ℝ) ≤ C * 2 ^ ((1 / 2 - ρ) * n)

/-- The interval count of the written proof (Section 2): interval-type outputs number
`O(2^(n/2))`. Not proved here (it uses the strict boundary estimate (8)). -/
def IntervalCountBound : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ((intervalImg n).card : ℝ) ≤ C * 2 ^ ((n : ℝ) / 2)

/-- Assembly of the written proof: stability, the interval count and the (proved) parity
count give the span bound, hence `d(m) = Θ(2^(m/2))`. -/
theorem spanBound_of_stability_of_intervalCount (hS : StabilityEstimate)
    (hI : IntervalCountBound) : SpanBound := by
  obtain ⟨ρ, C, hρ, hC⟩ := hS
  obtain ⟨C', hC'⟩ := hI
  refine Asymptotics.IsBigO.of_bound (|C| + C' + 1216) (Filter.Eventually.of_forall fun n => ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hsub : spanImg n ⊆ (spanImg n \ (intervalImg n ∪ parityImg n)) ∪
      (intervalImg n ∪ parityImg n) := by
    intro D hD
    by_cases h : D ∈ intervalImg n ∪ parityImg n
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hD, h⟩)
  have h1 : (g n : ℝ) ≤ (spanImg n \ (intervalImg n ∪ parityImg n)).card +
      ((intervalImg n).card + (parityImg n).card) := by
    unfold g
    have := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_union_le (intervalImg n) (parityImg n)
    exact_mod_cast this.trans (Nat.add_le_add_left h2 _)
  have h2 := hC n
  have h3 := hC' n
  have h4 := card_parityImg_le n
  have h5 : (2 : ℝ) ^ ((1 / 2 - ρ) * n) ≤ 2 ^ ((n : ℝ) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith
  have h6 : C * (2 : ℝ) ^ ((1 / 2 - ρ) * n) ≤ |C| * 2 ^ ((n : ℝ) / 2) := by
    calc C * (2 : ℝ) ^ ((1 / 2 - ρ) * n) ≤ |C| * 2 ^ ((1 / 2 - ρ) * n) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * 2 ^ ((n : ℝ) / 2) := mul_le_mul_of_nonneg_left h5 (abs_nonneg C)
  nlinarith

theorem d_isTheta_of_stability_of_intervalCount (hS : StabilityEstimate)
    (hI : IntervalCountBound) :
    (fun m : ℕ => (d m : ℝ)) =Θ[Filter.atTop] (fun m => (2 : ℝ) ^ ((m : ℝ) / 2)) :=
  d_isTheta_iff_spanBound.mpr (spanBound_of_stability_of_intervalCount hS hI)

end BotsfordCycleSpectra

#print axioms BotsfordCycleSpectra.two_rpow_le_sqrt_two_mul_d
#print axioms BotsfordCycleSpectra.two_rpow_isBigO_d
#print axioms BotsfordCycleSpectra.d_eq_one_add_sum
#print axioms BotsfordCycleSpectra.d_le_of_span_bound
#print axioms BotsfordCycleSpectra.d_isTheta_iff_spanBound
#print axioms BotsfordCycleSpectra.card_parityImg_le
#print axioms BotsfordCycleSpectra.d_isTheta_of_stability_of_intervalCount
#print axioms BotsfordCycleSpectra.dOn_eq_d
#print axioms BotsfordCycleSpectra.two_pow_half_le_d
#print axioms BotsfordCycleSpectra.avoid_card_mul
#print axioms BotsfordCycleSpectra.spanBound_of_stability_of_intervalCount
#print axioms BotsfordCycleSpectra.g_le_two_pow
#print axioms BotsfordCycleSpectra.g_le_d_succ
