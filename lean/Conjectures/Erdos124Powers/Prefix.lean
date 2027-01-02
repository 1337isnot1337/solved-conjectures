import Conjectures.Erdos124Powers.Covering
import Mathlib.Analysis.Subadditive
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The finite-prefix density lemma (`prefix-density.md`)

`prefixLemma : PrefixLemmaStatement` proves parts 1–3 of the finite-prefix lemma.

The Lean proof is organized differently from the written one but proves the same statement.
Let `β(ℓ)` be the least number of elements of `P_n` in an interval of length `ℓ` inside
`[0, L_n)`, over all `n` and all positions.  Splitting an interval shows that `β` is
superadditive, so by Fekete's lemma (`Subadditive.tendsto_lim` in Mathlib) `β(ℓ)/ℓ` tends to
`α = sup_ℓ β(ℓ)/ℓ`; this gives part 1 at once.  For part 2, if an interval `I` of length at
least `η L_n` in `[0, L_n)` carried `(α + ε)|I|` elements, then by the tiling step a copy of `I`
sits inside an interval `J` of length `2 L_n` in a later prefix with `|P ∩ J| = β(2 L_n) ≤ 2 α L_n`;
the rest of `J` carries at least `(α - o(1))` times its length by part 1, a contradiction once
`L_n` is large.  This is the "propagation of a surplus" of the written proof, with one block.
Part 3 follows as written, by taking `n` last with `a_n < x`.
-/

namespace Erdos124Powers

open Finset Filter Topology

/-- `|P_n ∩ [v, v + t)|`. -/
def cnt (a : ℕ → ℕ) (n v t : ℕ) : ℕ := ((prefixSums a n).filter fun m => v ≤ m ∧ m < v + t).card

lemma cnt_le (a : ℕ → ℕ) (n v t : ℕ) : cnt a n v t ≤ t := by
  unfold cnt
  calc _ ≤ (Ico v (v + t)).card :=
        card_le_card (by intro y hy; simp only [mem_filter] at hy; simp; omega)
    _ = t := by simp

lemma cnt_add (a : ℕ → ℕ) (n v t₁ t₂ : ℕ) :
    cnt a n v (t₁ + t₂) = cnt a n v t₁ + cnt a n (v + t₁) t₂ := by
  unfold cnt
  rw [← card_union_of_disjoint]
  · congr 1
    ext m
    by_cases hm : m ∈ prefixSums a n
    · simp only [mem_filter, mem_union, hm, true_and]; omega
    · simp [hm]
  · rw [disjoint_filter]
    intro m _ h1 h2
    omega

lemma S_mono (a : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) : S a m ≤ S a n :=
  sum_le_sum_of_subset (range_subset_range.2 h)

lemma S_add_Ico (a : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) : S a n = S a m + ∑ i ∈ Ico m n, a i := by
  rw [S, S, sum_range_add_sum_Ico _ h]

/-- A copy of `P_n ∩ [v, v+t)` translated by a subset sum of the labels in `[n, n')`. -/
lemma cnt_translate (a : ℕ → ℕ) {n n' z : ℕ} (hnn : n ≤ n') (hz : z ∈ idxSums a (Ico n n'))
    (v t : ℕ) : cnt a n v t ≤ cnt a n' (z + v) t := by
  unfold cnt
  refine card_le_card_of_injOn (fun m => z + m) ?_ (fun m₁ _ m₂ _ h => by simpa using h)
  intro m hm
  simp only [coe_filter, Set.mem_ofPred_eq] at hm ⊢
  obtain ⟨hmP, h1, h2⟩ := hm
  obtain ⟨J, hJ, hJz⟩ := mem_idxSums.1 hz
  obtain ⟨K, hK, hKm⟩ := mem_idxSums.1 hmP
  have hdisj : Disjoint J K := by
    rw [disjoint_left]
    intro i hiJ hiK
    have h1 := hJ hiJ; have h2 := hK hiK
    simp only [mem_Ico, mem_range] at h1 h2
    omega
  refine ⟨mem_idxSums.2 ⟨J ∪ K, union_subset (fun i hi => ?_) (fun i hi => ?_), ?_⟩, ?_, ?_⟩
  · have := hJ hi; simp only [mem_Ico, mem_range] at this ⊢; omega
  · have := hK hi; simp only [mem_range] at this ⊢; omega
  · rw [sum_union hdisj, hJz, hKm]
  · omega
  · omega

section Beta

variable (a : ℕ → ℕ) (c : ℕ)

/-- `β(ℓ)`: the least value of `|P_n ∩ [v, v + ℓ)|` over all `n` and `v` with
`v + ℓ ≤ L_n = S_n + c`. -/
noncomputable def beta (ℓ : ℕ) : ℕ :=
  sInf {k | ∃ n v, v + ℓ ≤ S a n + c ∧ cnt a n v ℓ = k}

variable {a c}

lemma beta_spec (hpos : ∀ n, 0 < a n) (ℓ : ℕ) :
    ∃ n v, v + ℓ ≤ S a n + c ∧ cnt a n v ℓ = beta a c ℓ := by
  have hne : ({k | ∃ n v, v + ℓ ≤ S a n + c ∧ cnt a n v ℓ = k} : Set ℕ).Nonempty :=
    ⟨_, ℓ, 0, by have := n_le_S hpos ℓ; omega, rfl⟩
  exact Nat.sInf_mem hne

lemma beta_le {ℓ n v : ℕ} (h : v + ℓ ≤ S a n + c) : beta a c ℓ ≤ cnt a n v ℓ :=
  Nat.sInf_le ⟨n, v, h, rfl⟩

lemma beta_super (hpos : ∀ n, 0 < a n) (ℓ₁ ℓ₂ : ℕ) :
    beta a c ℓ₁ + beta a c ℓ₂ ≤ beta a c (ℓ₁ + ℓ₂) := by
  obtain ⟨n, v, h, he⟩ := beta_spec (c := c) hpos (ℓ₁ + ℓ₂)
  rw [← he, cnt_add]
  exact add_le_add (beta_le (by omega)) (beta_le (by omega))

lemma beta_le_self (hpos : ∀ n, 0 < a n) (ℓ : ℕ) : beta a c ℓ ≤ ℓ := by
  obtain ⟨n, v, _, he⟩ := beta_spec (c := c) hpos ℓ
  rw [← he]; exact cnt_le _ _ _ _

lemma beta_subadditive (hpos : ∀ n, 0 < a n) :
    Subadditive (fun ℓ => -(beta a c ℓ : ℝ)) := by
  intro m n
  have := beta_super (c := c) hpos m n
  have : (beta a c m : ℝ) + beta a c n ≤ beta a c (m + n) := by exact_mod_cast this
  linarith

lemma beta_bdd (hpos : ∀ n, 0 < a n) :
    BddBelow (Set.range fun ℓ : ℕ => -(beta a c ℓ : ℝ) / ℓ) := by
  refine ⟨-1, ?_⟩
  rintro _ ⟨ℓ, rfl⟩
  rcases Nat.eq_zero_or_pos ℓ with h | h
  · simp [h]
  · have h1 : (beta a c ℓ : ℝ) ≤ ℓ := by exact_mod_cast beta_le_self hpos ℓ
    have hl : (0 : ℝ) < ℓ := by exact_mod_cast h
    show -1 ≤ -(beta a c ℓ : ℝ) / ℓ
    rw [neg_div, neg_le_neg_iff, div_le_one hl]
    exact h1

/-- The limit `α = lim β(ℓ)/ℓ = sup β(ℓ)/ℓ`. -/
noncomputable def alpha (hpos : ∀ n, 0 < a n) : ℝ := -(beta_subadditive (c := c) hpos).lim

lemma beta_le_alpha (hpos : ∀ n, 0 < a n) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    (beta a c ℓ : ℝ) ≤ alpha (c := c) hpos * ℓ := by
  have h := (beta_subadditive (c := c) hpos).lim_le_div (beta_bdd hpos) hℓ
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast Nat.pos_of_ne_zero hℓ
  unfold alpha
  rw [neg_div, le_neg, div_le_iff₀ hl] at h
  linarith

lemma tendsto_beta (hpos : ∀ n, 0 < a n) :
    Tendsto (fun ℓ : ℕ => (beta a c ℓ : ℝ) / ℓ) atTop (𝓝 (alpha (c := c) hpos)) := by
  have h := (beta_subadditive (c := c) hpos).tendsto_lim (beta_bdd hpos)
  have h2 := h.neg
  unfold alpha
  refine h2.congr fun ℓ => ?_
  simp [neg_div]

lemma alpha_nonneg (hpos : ∀ n, 0 < a n) : 0 ≤ alpha (c := c) hpos :=
  ge_of_tendsto (tendsto_beta hpos) (Eventually.of_forall fun ℓ => by positivity)

lemma alpha_le_one (hpos : ∀ n, 0 < a n) : alpha (c := c) hpos ≤ 1 := by
  refine le_of_tendsto (tendsto_beta hpos) ?_
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  rw [div_le_one hl]
  exact_mod_cast beta_le_self hpos ℓ

/-- **Part 1** in the form `β(ℓ) ≥ (α - ε) ℓ` for `ℓ ≥ T`. -/
lemma beta_lower (hpos : ∀ n, 0 < a n) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 1 ≤ T ∧ ∀ ℓ, T ≤ ℓ → (alpha (c := c) hpos - ε) * ℓ ≤ beta a c ℓ := by
  have h := (tendsto_beta (c := c) hpos).eventually (eventually_gt_nhds (by linarith :
    alpha (c := c) hpos - ε < alpha (c := c) hpos))
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop 1))
  refine ⟨max T 1, le_max_right _ _, fun ℓ hℓ => ?_⟩
  obtain ⟨h1, h2⟩ := hT ℓ (le_of_max_le_left hℓ)
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast h2
  rw [lt_div_iff₀ hl] at h1
  exact h1.le

/-- `β(r) ≥ (α - ε) r - T` for every `r`. -/
lemma beta_lower_all (hpos : ∀ n, 0 < a n) {ε : ℝ} (hε : 0 < ε) {T : ℕ}
    (hT : ∀ ℓ, T ≤ ℓ → (alpha (c := c) hpos - ε) * ℓ ≤ beta a c ℓ) (r : ℕ) :
    (alpha (c := c) hpos - ε) * r - T ≤ beta a c r := by
  rcases le_total T r with h | h
  · have := hT r h; have : (0 : ℝ) ≤ T := Nat.cast_nonneg _; linarith
  · have h1 := alpha_le_one (c := c) hpos
    have hr : (r : ℝ) ≤ T := by exact_mod_cast h
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have : (alpha (c := c) hpos - ε) * r ≤ r := by nlinarith
    have : (0 : ℝ) ≤ beta a c r := Nat.cast_nonneg _
    linarith

/-- **Part 2, upper bound.** Long intervals carry at most `(α + ε)` times their length. -/
lemma upper_bound (hpos : ∀ n, 0 < a n) {N₀ : ℕ} (hover : ∀ k, N₀ ≤ k → a k ≤ S a k + c)
    {η : ℝ} (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℝ, ∀ n, N₀ ≤ n → M₀ ≤ (S a n + c : ℕ) → ∀ v t : ℕ, η * (S a n + c : ℕ) ≤ t →
      v + t ≤ S a n + c → (cnt a n v t : ℝ) ≤ (alpha (c := c) hpos + ε) * t := by
  obtain ⟨T, hT1, hT⟩ := beta_lower (c := c) hpos (show 0 < ε * η / 4 by positivity)
  refine ⟨4 * T / (ε * η) + 1, fun n hn hM v t ht hvt => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨Lm, hLm⟩ : ∃ Lm, Lm = S a n + c := ⟨_, rfl⟩
  rw [← hLm] at hM ht hvt
  have hLm1 : 1 ≤ Lm := by
    have : (1 : ℝ) ≤ (Lm : ℝ) := le_trans (by
      have : (0 : ℝ) ≤ 4 * T / (ε * η) := by positivity
      linarith) hM
    exact_mod_cast this
  obtain ⟨n', v', hJ, hβ⟩ := beta_spec (c := c) hpos (2 * Lm)
  have hnn' : n ≤ n' := by
    by_contra h
    have := S_mono a (le_of_lt (not_le.1 h))
    omega
  -- a shift in `[v', v' + Lm)`
  have hcov := cover_of_overshoot a n Lm n' hnn' (fun k hk1 hk2 => by
    have := hover k (hn.trans hk1); rw [S_add_Ico a hk1] at this; omega) (v' + Lm - 1) (by
    have := S_add_Ico a hnn'; omega)
  obtain ⟨z, hz, hz1, hz2⟩ := hcov
  -- decompose the interval `J = [v', v' + 2 Lm)`
  set r₁ := z + v - v'
  set r₂ := 2 * Lm - r₁ - t
  have hsplit : 2 * Lm = r₁ + (t + r₂) := by omega
  have hdec : cnt a n' v' (2 * Lm) =
      cnt a n' v' r₁ + (cnt a n' (z + v) t + cnt a n' (z + v + t) r₂) := by
    rw [hsplit, cnt_add, cnt_add]
    congr 2 <;> congr 1 <;> omega
  have hb1 : beta a c r₁ ≤ cnt a n' v' r₁ := beta_le (by omega)
  have hb2 : beta a c r₂ ≤ cnt a n' (z + v + t) r₂ := beta_le (by omega)
  have hcopy := cnt_translate a hnn' hz v t
  have hup := beta_le_alpha (c := c) hpos (show 2 * Lm ≠ 0 by omega)
  have l1 := beta_lower_all (c := c) hpos (show 0 < ε * η / 4 by positivity) hT r₁
  have l2 := beta_lower_all (c := c) hpos (show 0 < ε * η / 4 by positivity) hT r₂
  have hr : (r₁ : ℝ) + r₂ = 2 * Lm - t := by
    have : r₁ + r₂ + t = 2 * Lm := by omega
    have : (r₁ : ℝ) + r₂ + t = 2 * Lm := by exact_mod_cast this
    linarith
  have hsum : (beta a c (2 * Lm) : ℝ) ≥ beta a c r₁ + cnt a n v t + beta a c r₂ := by
    rw [← hβ, hdec]
    have : (beta a c r₁ : ℝ) ≤ cnt a n' v' r₁ := by exact_mod_cast hb1
    have : (beta a c r₂ : ℝ) ≤ cnt a n' (z + v + t) r₂ := by exact_mod_cast hb2
    have : (cnt a n v t : ℝ) ≤ cnt a n' (z + v) t := by exact_mod_cast hcopy
    push_cast
    linarith
  have hα := alpha_nonneg (c := c) hpos
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  -- the real inequality
  have h3 : (alpha (c := c) hpos - ε * η / 4) * r₁ + (alpha (c := c) hpos - ε * η / 4) * r₂ =
      (alpha (c := c) hpos - ε * η / 4) * (2 * Lm - t) := by rw [← mul_add, hr]
  have h4 : ε * (η * Lm) ≤ ε * t := mul_le_mul_of_nonneg_left ht hε.le
  have h5 : 0 ≤ ε * η / 4 * t := by positivity
  have key : ε * η * Lm / 2 < 2 * T := by
    push_cast at hup
    nlinarith
  have : (Lm : ℝ) < 4 * T / (ε * η) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  linarith

end Beta

/-- **The finite-prefix lemma** (`prefix-density.md`, parts 1–3). -/
theorem prefixLemma : PrefixLemmaStatement := by
  intro a c ⟨hpos, hmono, htend⟩ hc hover
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hover
  set α := alpha (c := c) hpos
  -- part 1
  have part1 : ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ n v t : ℕ, T ≤ t → v + t ≤ S a n + c →
      (α - ε) * t ≤ (cnt a n v t : ℝ) := by
    intro ε hε
    obtain ⟨T, -, hT⟩ := beta_lower (c := c) hpos hε
    exact ⟨T, fun n v t ht hvt => (hT t ht).trans (by exact_mod_cast beta_le hvt)⟩
  -- part 2
  have part2 : ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n v t : ℕ, N ≤ n →
      η * (S a n + c) ≤ t → v + t ≤ S a n + c → |(cnt a n v t : ℝ) / t - α| ≤ ε := by
    intro η hη ε hε
    obtain ⟨T, hT⟩ := part1 ε hε
    obtain ⟨M₀, hM₀⟩ := upper_bound (c := c) hpos hN₀ hη hε
    refine ⟨N₀ + ⌈M₀⌉₊ + ⌈(T : ℝ) / η⌉₊ + 1, fun n v t hn ht hvt => ?_⟩
    have hSn := n_le_S hpos n
    have hLn : (n : ℝ) ≤ (S a n + c : ℕ) := by exact_mod_cast (by omega : n ≤ S a n + c)
    have hM : M₀ ≤ (S a n + c : ℕ) := by
      have := Nat.le_ceil M₀
      have : ((N₀ + ⌈M₀⌉₊ + ⌈(T : ℝ) / η⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at this
      have : (0 : ℝ) ≤ ⌈(T : ℝ) / η⌉₊ := Nat.cast_nonneg _
      linarith
    have hTt : T ≤ t := by
      have h1 := Nat.le_ceil ((T : ℝ) / η)
      have : ((N₀ + ⌈M₀⌉₊ + ⌈(T : ℝ) / η⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at this
      have : (0 : ℝ) ≤ ⌈M₀⌉₊ := Nat.cast_nonneg _
      have hTη : (T : ℝ) / η ≤ (S a n + c : ℕ) := by linarith
      rw [div_le_iff₀ hη] at hTη
      have : (T : ℝ) ≤ t := by push_cast at ht hTη ⊢; linarith
      exact_mod_cast this
    have htpos : (0 : ℝ) < t := by
      have : (1 : ℝ) ≤ n := by
        have : 1 ≤ n := by omega
        exact_mod_cast this
      push_cast at hLn ht
      nlinarith
    have hlow := hT n v t hTt hvt
    have hupp := hM₀ n (by omega) hM v t (by push_cast; exact ht) hvt
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ htpos]; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ htpos]; linarith
  refine ⟨α, alpha_nonneg hpos, alpha_le_one hpos, part1, part2, ?_⟩
  -- part 3
  rintro ⟨K, hK⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hK
  have hfind : ∀ x : ℕ, ∃ n, x ≤ a n := fun x => (htend.eventually (eventually_ge_atTop x)).exists
  classical
  let nx : ℕ → ℕ := fun x => Nat.find (hfind x)
  have hnx1 : ∀ x i, i < nx x → a i < x := fun x i h => by
    have := Nat.find_min (hfind x) h; omega
  have hnx2 : ∀ x i, nx x ≤ i → x ≤ a i := fun x i h => (Nat.find_spec (hfind x)).trans (hmono h)
  have hset : ∀ x, allSums a ∩ Set.Iio x = ↑((prefixSums a (nx x)).filter fun m => 0 ≤ m ∧ m < 0 + x) := by
    intro x
    ext m
    simp only [Set.mem_inter_iff, Set.mem_Iio, coe_filter, Set.mem_ofPred_eq, zero_add,
      Nat.zero_le, true_and]
    constructor
    · rintro ⟨⟨I, rfl⟩, hm⟩
      refine ⟨mem_idxSums.2 ⟨I, fun i hi => ?_, rfl⟩, hm⟩
      have := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hi
      rw [mem_range]
      by_contra h
      have := hnx2 x i (not_lt.1 h)
      omega
    · rintro ⟨hmP, hm⟩
      exact ⟨idxSums_subset_allSums a _ hmP, hm⟩
  constructor
  · -- natural density
    rw [HasNatDensity, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := part2 (1 / (2 * (K + 1))) (by positivity) (ε / 2) (by positivity)
    -- `nx x` is large for large `x`
    refine ⟨a (N + N₀ + N₁ + 1) + 1 + c, fun x hx => ?_⟩
    have hnxN : N + N₀ + N₁ + 1 < nx x := by
      by_contra h
      have := hnx2 x (N + N₀ + N₁ + 1) (not_lt.1 h)
      omega
    set n := nx x
    have hxL : x ≤ S a n + c := (hnx2 x n le_rfl).trans (hN₀ n (by omega))
    have hSK : S a n ≤ K * a (n - 1) := by
      have := hN₁ (n - 1) (by omega)
      rwa [show n - 1 + 1 = n by omega] at this
    have han : a (n - 1) < x := hnx1 x (n - 1) (by omega)
    have hηx : 1 / (2 * (K + 1 : ℝ)) * (S a n + c : ℕ) ≤ x := by
      have h1 : S a n + c ≤ (K + 1) * x := by
        have : K * a (n - 1) ≤ K * x := Nat.mul_le_mul_left K han.le
        nlinarith
      have h1' : ((S a n + c : ℕ) : ℝ) ≤ (K + 1) * x := by exact_mod_cast h1
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ x := Nat.cast_nonneg _
      nlinarith
    have h := hN n 0 x (by omega) (by push_cast at hηx ⊢; linarith) (by omega)
    rw [Real.dist_eq, hset x, Set.ncard_coe_finset]
    exact lt_of_le_of_lt h (by linarith)
  · -- lower Banach density
    intro ε hε
    obtain ⟨T, hT⟩ := part1 ε hε
    refine ⟨T, fun u hu v => ?_⟩
    have h := hT (v + u) v u hu (by have := n_le_S hpos (v + u); omega)
    refine h.trans ?_
    have hsub : (↑((prefixSums a (v + u)).filter fun m => v ≤ m ∧ m < v + u) : Set ℕ) ⊆
        allSums a ∩ Set.Ico v (v + u) := by
      intro m hm
      simp only [coe_filter, Set.mem_ofPred_eq] at hm
      exact ⟨idxSums_subset_allSums a _ hm.1, hm.2.1, hm.2.2⟩
    have := Set.ncard_le_ncard hsub ((Set.finite_Ico v (v + u)).inter_of_right _)
    rw [Set.ncard_coe_finset] at this
    exact_mod_cast this

end Erdos124Powers
