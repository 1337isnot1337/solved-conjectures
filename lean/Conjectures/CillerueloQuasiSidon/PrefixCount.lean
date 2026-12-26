import Mathlib.Data.Finset.Sym
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Prefix sumsets: the counting reduction

This file restates the mission goal and proves its reduction to a statement about pair sums,
for an arbitrary sequence. It does not depend on any construction.

* `card_prefixSums_le`: at most `(N+1).choose 2` distinct sums among the first `N` terms.
* `card_prefixSums_ge`: if the sum is injective on the unordered pairs from `S ⊆ range N`
  outside an exceptional set `B`, then there are at least `(|S|+1).choose 2 - |B|` sums.
* `tendsto_of_window`: if for every `J` almost all pairs among the indices whose level is
  within `J` of the level of the last index have distinct sums, and the indices of lower level
  number `O(2^{-J} N)`, then `|A_N + A_N| / N^2 → 1/2`.
-/

open Filter Topology Finset

namespace CillerueloQuasiSidon

/-- The sums of two of the first `N` terms, as in the mission definition. -/
def prefixSums (a : ℕ → ℕ) (N : ℕ) : Finset ℕ :=
  ((Finset.range N) ×ˢ (Finset.range N)).image fun p => a p.1 + a p.2

/-- The mission goal (`Prove2MeQuasiSumSidon.quadratic_growth`), restated. -/
def Goal : Prop :=
  ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, 0 < a i) ∧
    (∃ C : ℕ, ∀ i, a i ≤ C * (i + 1) ^ 2) ∧
    Tendsto (fun N : ℕ => ((prefixSums a N).card : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 (1 / 2 : ℝ))

/-- The sum of an unordered pair of indices. -/
def pairSum (a : ℕ → ℕ) : Sym2 ℕ → ℕ :=
  Sym2.lift ⟨fun i j => a i + a j, fun _ _ => Nat.add_comm _ _⟩

@[simp] lemma pairSum_mk (a : ℕ → ℕ) (i j : ℕ) : pairSum a s(i, j) = a i + a j := rfl

lemma prefixSums_eq_image_sym2 (a : ℕ → ℕ) (N : ℕ) :
    prefixSums a N = (Finset.range N).sym2.image (pairSum a) := by
  ext s
  simp only [prefixSums, mem_image, mem_product]
  constructor
  · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩
    exact ⟨s(i, j), Finset.mk_mem_sym2_iff.2 ⟨hi, hj⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    induction z using Sym2.ind with
    | h i j =>
      obtain ⟨hi, hj⟩ := Finset.mk_mem_sym2_iff.1 hz
      exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩

/-- At most `(N+1).choose 2` distinct sums. -/
theorem card_prefixSums_le (a : ℕ → ℕ) (N : ℕ) :
    (prefixSums a N).card ≤ (N + 1).choose 2 := by
  rw [prefixSums_eq_image_sym2]
  refine (card_image_le).trans ?_
  rw [card_sym2, card_range]

/-- Lower bound from a set of pairs with distinct sums. -/
theorem card_prefixSums_ge (a : ℕ → ℕ) (N : ℕ) (S : Finset ℕ) (hS : S ⊆ range N)
    (B : Finset (Sym2 ℕ)) (hinj : Set.InjOn (pairSum a) ↑(S.sym2 \ B)) :
    (S.card + 1).choose 2 ≤ (prefixSums a N).card + B.card := by
  have h1 : (S.sym2 \ B).card ≤ (prefixSums a N).card := by
    rw [← card_image_of_injOn hinj, prefixSums_eq_image_sym2]
    apply card_le_card
    apply image_subset_image
    exact (sdiff_subset).trans (Finset.sym2_mono hS)
  have h2 : S.sym2.card ≤ (S.sym2 \ B).card + B.card := by
    have := card_le_card_sdiff_add_card (s := S.sym2) (t := B)
    exact this
  rw [card_sym2] at h2
  omega

lemma choose_two_real (n : ℕ) : (((n + 1).choose 2 : ℕ) : ℝ) = (n : ℝ) * (n + 1) / 2 := by
  rw [Nat.cast_choose_two]
  push_cast
  ring

/-- The basic criterion: if for every `ε > 0`, for all large `N`, there are a set `S` of all
but `ε N` of the first `N` indices and at most `ε N^2` exceptional pairs outside of which the
pair sums from `S` are distinct, then `|A_N + A_N| / N^2 → 1/2`. -/
theorem tendsto_of_good_pairs (a : ℕ → ℕ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ, S ⊆ range N ∧
      ∃ B : Finset (Sym2 ℕ), (N : ℝ) ≤ S.card + ε * N ∧ (B.card : ℝ) ≤ ε * (N : ℝ) ^ 2 ∧
        Set.InjOn (pairSum a) ↑(S.sym2 \ B)) :
    Tendsto (fun N : ℕ => ((prefixSums a N).card : ℝ) / (N : ℝ) ^ 2) atTop
      (𝓝 (1 / 2 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h (δ / 4) (by positivity))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / δ)
  refine ⟨max (max N₀ N₁) 1, fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNpos : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hNδ : 1 / δ < N := lt_of_lt_of_le hN₁ (by exact_mod_cast hN1)
  have hNδ' : 1 < δ * N := by
    have := (div_lt_iff₀ hδ).1 hNδ
    linarith
  obtain ⟨S, hS, B, hSc, hBc, hinj⟩ := hN₀ N hN0
  have hge := card_prefixSums_ge a N S hS B hinj
  have hle := card_prefixSums_le a N
  have hge' : ((S.card : ℝ) * (S.card + 1) / 2) ≤ (prefixSums a N).card + B.card := by
    rw [← choose_two_real]; exact_mod_cast hge
  have hle' : ((prefixSums a N).card : ℝ) ≤ (N : ℝ) * (N + 1) / 2 := by
    rw [← choose_two_real]; exact_mod_cast hle
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  rw [Real.dist_eq, abs_lt]
  set c : ℝ := ((prefixSums a N).card : ℝ) with hcdef
  set s : ℝ := (S.card : ℝ) with hsdef
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hsN : s ≤ N := by
    have := card_le_card hS
    rw [card_range] at this
    rw [hsdef]; exact_mod_cast this
  constructor
  · -- lower bound
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hN2]
    have hs' : (1 - δ / 4) * N ≤ s := by linarith
    have hpos : 0 ≤ (1 - δ / 4) * N ∨ (1 - δ / 4) * N < 0 := le_or_gt 0 _
    have hsq : s * s ≥ ((1 - δ / 4) * N) ^ 2 ∨ (1 - δ / 4) * N < 0 := by
      rcases hpos with hp | hp
      · left; nlinarith
      · right; exact hp
    rcases hsq with hsq | hneg
    · nlinarith
    · -- then δ > 4, and the bound is trivial
      have : (4 : ℝ) < δ := by
        by_contra hcon
        push Not at hcon
        have : 0 ≤ (1 - δ / 4) := by linarith
        have : 0 ≤ (1 - δ / 4) * N := by positivity
        linarith
      have hc0 : 0 ≤ c := Nat.cast_nonneg _
      nlinarith
  · -- upper bound
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hN2]
    nlinarith

/-- The window form of the reduction. `lev i` is the level of the `i`-th term. Hypothesis
`hdens`: for all `N ≥ 1` and `J`, at most `C N / 2^J` of the first `N` indices have level more
than `J` below the level of index `N - 1`. Hypothesis `hwin`: for each fixed `J` and `ε > 0`,
for all large `N`, all pairs of indices below `N` whose levels are at least
`lev (N-1) - J`, outside at most `ε N^2` exceptional pairs, have distinct sums. -/
theorem tendsto_of_window (a : ℕ → ℕ) (lev : ℕ → ℕ) (C : ℝ)
    (hdens : ∀ J N : ℕ, 1 ≤ N →
      (((range N).filter fun i => lev i + J < lev (N - 1)).card : ℝ) ≤ C * N / 2 ^ J)
    (hwin : ∀ J : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ B : Finset (Sym2 ℕ),
      (B.card : ℝ) ≤ ε * (N : ℝ) ^ 2 ∧
      Set.InjOn (pairSum a)
        ↑(((range N).filter fun i => lev (N - 1) ≤ lev i + J).sym2 \ B)) :
    Tendsto (fun N : ℕ => ((prefixSums a N).card : ℝ) / (N : ℝ) ^ 2) atTop
      (𝓝 (1 / 2 : ℝ)) := by
  apply tendsto_of_good_pairs
  intro ε hε
  have hC : ∃ J : ℕ, C / 2 ^ J ≤ ε := by
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (|C| + 1) by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨J, ?_⟩
    rw [div_pow, one_pow] at hJ
    have h2 : (0 : ℝ) < 2 ^ J := by positivity
    rw [div_le_iff₀ h2]
    have : 1 < ε / (|C| + 1) * 2 ^ J := by
      have := (div_lt_iff₀ h2).1 hJ; linarith
    have hCa : C ≤ |C| := le_abs_self C
    have : |C| + 1 < ε * 2 ^ J := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at this; linarith
    linarith
  obtain ⟨J, hJ⟩ := hC
  filter_upwards [hwin J ε hε, eventually_ge_atTop 1] with N hN hN1
  obtain ⟨B, hB, hinj⟩ := hN
  refine ⟨_, filter_subset _ _, B, ?_, hB, hinj⟩
  have hsplit := card_filter_add_card_filter_not
    (s := range N) (p := fun i => lev (N - 1) ≤ lev i + J)
  rw [card_range] at hsplit
  have hneg : ((range N).filter fun i => ¬ (lev (N - 1) ≤ lev i + J)) =
      (range N).filter fun i => lev i + J < lev (N - 1) := by
    ext i; simp [not_le]
  rw [hneg] at hsplit
  have hd := hdens J N hN1
  have hsplit' : (N : ℝ) = ((range N).filter fun i => lev (N - 1) ≤ lev i + J).card +
      ((range N).filter fun i => lev i + J < lev (N - 1)).card := by exact_mod_cast hsplit.symm
  have : C * N / 2 ^ J ≤ ε * N := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hJ (by positivity)
  linarith

/-- Quadratic growth from levels: if the `i`-th term is at most `K 4^{lev i}` and there are at
least `c 2^{lev i}` terms up to and including it, then `a i ≤ C (i+1)^2` for a natural `C`. -/
theorem growth_of_levels (a : ℕ → ℕ) (lev : ℕ → ℕ) (K c : ℝ) (hc : 0 < c)
    (ha : ∀ i, (a i : ℝ) ≤ K * 4 ^ lev i) (hcount : ∀ i, c * 2 ^ lev i ≤ (i + 1 : ℝ)) :
    ∃ C : ℕ, ∀ i, a i ≤ C * (i + 1) ^ 2 := by
  refine ⟨⌈K / c ^ 2⌉₊, fun i => ?_⟩
  have h1 := ha i
  have h2 := hcount i
  have hp : (0 : ℝ) ≤ c * 2 ^ lev i := by positivity
  have hsq : c ^ 2 * 4 ^ lev i ≤ ((i : ℝ) + 1) ^ 2 := by
    have : (c * 2 ^ lev i) ^ 2 ≤ ((i : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hp h2 2
    have e : (c * 2 ^ lev i) ^ 2 = c ^ 2 * 4 ^ lev i := by
      rw [mul_pow, ← pow_mul, mul_comm (lev i) 2, pow_mul]; norm_num
    linarith
  have hK : K * 4 ^ lev i ≤ ⌈K / c ^ 2⌉₊ * ((i : ℝ) + 1) ^ 2 := by
    have hc2 : 0 < c ^ 2 := by positivity
    have h4 : (0 : ℝ) ≤ 4 ^ lev i := by positivity
    calc K * 4 ^ lev i = (K / c ^ 2) * (c ^ 2 * 4 ^ lev i) := by field_simp
      _ ≤ ⌈K / c ^ 2⌉₊ * (c ^ 2 * 4 ^ lev i) :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
      _ ≤ ⌈K / c ^ 2⌉₊ * ((i : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
  have : (a i : ℝ) ≤ ((⌈K / c ^ 2⌉₊ * (i + 1) ^ 2 : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast this

end CillerueloQuasiSidon
