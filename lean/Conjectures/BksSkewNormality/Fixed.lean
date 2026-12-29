import Conjectures.BksSkewNormality.Sinc

/-!
# Skew diagrams with a fixed number of cells outside a longest line

If exactly `m` cells lie outside a longest line and the diagram is large, the random shape has
exactly `m` cells outside its longest line with high probability, and the characteristic function of
the standardized major index is close to the `m`-th power of a `sinc` factor.
-/

open scoped Classical
open Finset Filter Topology

namespace BksSkewNormality

open Straight

/-! ## The content sum -/

theorem content_tr (s : Diagram) : content (BksSkewNormality.tr s) = -content s := by
  rw [content, content, sum_tr, ← sum_neg_distrib]
  exact sum_congr rfl fun p _ => by simp

/-- The content sum of a straight shape with `b` cells below the first row. -/
theorem straight.content_row {ν : Diagram} (hν : straight ν) {b : ℕ}
    (hb : rowSize ν 0 + b = ν.card) :
    |content ν - rowSize ν 0 * (rowSize ν 0 - 1) / 2| ≤ (b : ℝ) ^ 2 := by
  set L := rowSize ν 0 with hL
  have hrow : (ν.filter fun p => p.1 = 0) = (range L).image fun j => (0, j) := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_image, mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, rfl⟩; exact ⟨j, hν.mem_iff.1 h1, rfl, rfl⟩
    · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨hν.mem_iff.2 hj, rfl⟩
  have hc : (ν.filter fun p => ¬ p.1 = 0).card = b := by
    have h1 := card_filter_add_card_filter_not (s := ν) fun p => p.1 = 0
    have h2 : (ν.filter fun p => p.1 = 0).card = L := rfl
    omega
  have h0 : ∑ j ∈ range L, (((j : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) = L * ((L : ℝ) - 1) / 2 := by
    generalize L = L
    induction L with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [content, ← sum_filter_add_sum_filter_not ν fun p => p.1 = 0, hrow,
    sum_image fun _ _ _ _ h => (Prod.mk.inj h).2, h0, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (b : ℝ) fun p hp => ?_).trans (by rw [hc, nsmul_eq_mul, sq])
  obtain ⟨h1, h2⟩ := mem_filter.1 hp
  -- the cells of a hook from the first column to `p`, below the first row
  have h3 : p.2 + 1 ≤ b := by
    rw [← hc]
    calc p.2 + 1 = ((range (p.2 + 1)).image fun j => (p.1, j)).card := by
          rw [card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2, card_range]
      _ ≤ _ := card_le_card fun q hq => by
          obtain ⟨j, hj, rfl⟩ := mem_image.1 hq
          exact mem_filter.2 ⟨hν p h1 _ ⟨le_rfl, by have := mem_range.1 hj; dsimp only; omega⟩, h2⟩
  have h4 : p.1 ≤ b := by
    rw [← hc]
    calc p.1 = ((range p.1).image fun i => (i + 1, p.2)).card := by
          rw [card_image_of_injective _ fun _ _ h => by have := (Prod.mk.inj h).1; omega, card_range]
      _ ≤ _ := card_le_card fun q hq => by
          obtain ⟨i, hi, rfl⟩ := mem_image.1 hq
          exact mem_filter.2 ⟨hν p h1 _ ⟨by have := mem_range.1 hi; dsimp only; omega, le_rfl⟩, by simp⟩
  have h3' : (p.2 : ℝ) + 1 ≤ b := by exact_mod_cast h3
  have h4' : (p.1 : ℝ) ≤ b := by exact_mod_cast h4
  rw [abs_le]
  constructor <;> linarith [(Nat.cast_nonneg p.1 : (0 : ℝ) ≤ p.1), (Nat.cast_nonneg p.2 : (0 : ℝ) ≤ p.2)]

theorem Ex_sq_sub (s : Diagram) (g : Filling s → ℝ) (c : ℝ) :
    (Ex s fun f => (g f - Ex s g) ^ 2) ≤ Ex s fun f => (g f - c) ^ 2 := by
  have h : (fun f => (g f - c) ^ 2) = fun f => (g f - Ex s g) ^ 2 +
      (2 * (Ex s g - c) * g f + ((Ex s g - c) ^ 2 - 2 * (Ex s g - c) * Ex s g)) := by
    funext f; ring
  rw [h, Ex_add, Ex_add, Ex_const_mul, Ex_const]
  nlinarith [sq_nonneg (Ex s g - c)]

/-! ## The random shape -/

theorem fixed_row {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ s : Diagram, skew s →
    aft s = m → N ≤ s.card → ∀ i₀, aft s = s.card - rowSize s i₀ →
      (((tabs s).filter fun f => aft (V f) ≠ m).card : ℝ) ≤ ε * nx s ∧
        Ex s (fun f => (avg (V f) - avg s) ^ 2) ≤ ε * (s.card : ℝ) ^ 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set κ : ℝ := min (1 / (2 * (m : ℝ))) (min ε (ε / (8 * (m : ℝ) ^ 2))) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (lt_min hε (by positivity))
  have hκm : κ * m < 1 := by
    calc κ * m ≤ 1 / (2 * (m : ℝ)) * m := by gcongr; exact min_le_left _ _
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have hκ1 : κ ≤ 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  refine ⟨max (4 * m) (max ⌈576 * m / κ ^ 2⌉₊ ⌈(m : ℝ) ^ 4 / ε⌉₊), fun s hs ham hN i₀ hi => ?_⟩
  set n := s.card with hn
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hle : rowSize s i₀ ≤ n := card_le_card (filter_subset _ _)
  have hrow : rowSize s i₀ + m = n := by omega
  have hYa : (s.filter fun p => p.1 ≠ i₀).card = m := by
    have : rowSize s i₀ + (s.filter fun p => p.1 ≠ i₀).card = n := by
      rw [rowSize, card_filter_add_card_filter_not]
    omega
  have hN1 : 576 * m / κ ^ 2 ≤ n := (Nat.le_ceil _).trans (by
    exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hN)
  have hN2 : (m : ℝ) ^ 4 / ε ≤ n := (Nat.le_ceil _).trans (by
    exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hN)
  have hd := dominant hκ0 hκ1 hs i₀ hm hYa (by
    rw [div_le_iff₀ (by positivity)] at hN1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]; linarith)
  have hb : ∀ f, ∃ b : ℕ, rowSize (V f) 0 + b = n ∧ b ≤ m := fun f => by
    have h1 := (rowSize_le_rowTop s i₀).trans (rowTop_le f 1)
    rw [topSum_one] at h1
    have h2 : rowSize (V f) 0 ≤ (V f).card := card_le_card (filter_subset _ _)
    rw [V_card] at h2
    exact ⟨n - rowSize (V f) 0, by omega, by omega⟩
  -- typical tableaux
  have hgood : ∀ f : Filling s, ¬ ((rowSize s i₀ : ℝ) + κ * m < rowSize (V f) 0) → rowSize (V f) 0 + m = n := by
    intro f hf
    obtain ⟨b, h1, h2⟩ := hb f
    rw [not_lt] at hf
    have h3 : (rowSize (V f) 0 : ℝ) < rowSize s i₀ + 1 := by linarith
    have h4 : rowSize (V f) 0 < rowSize s i₀ + 1 := by exact_mod_cast h3
    omega
  have haft : ∀ f : Filling s, rowSize (V f) 0 + m = n → aft (V f) = m := by
    intro f hf
    have h1 := (V_straight f).longest_le (by rwa [V_card])
    have h2 := rowSize_le_longest (V f) 0
    have h3 : rowSize (BksSkewNormality.tr (V f)) 0 ≤ m + 1 := by
      have h4 := ((V_straight f).small (by rwa [V_card]))
      obtain ⟨p, hp⟩ : (V f).Nonempty := card_pos.1 (by rwa [V_card])
      rw [rowSize_tr]
      have h5 : (((V f).filter fun q => q.2 = 0).filter fun q => ¬ q.1 = 0).card ≤ m := by
        have h6 := card_filter_add_card_filter_not (s := V f) fun q => q.1 = 0
        have h7 : ((V f).filter fun q => q.1 = 0).card = rowSize (V f) 0 := rfl
        rw [V_card] at h6
        have h8 : (((V f).filter fun q => q.2 = 0).filter fun q => ¬ q.1 = 0).card ≤
            ((V f).filter fun q => ¬ q.1 = 0).card := card_le_card fun q hq => by
          obtain ⟨h9, h10⟩ := mem_filter.1 hq
          exact mem_filter.2 ⟨(mem_filter.1 h9).1, h10⟩
        omega
      have h6 := card_filter_add_card_filter_not (s := (V f).filter fun q => q.2 = 0) fun q => q.1 = 0
      have h7 : (((V f).filter fun q => q.2 = 0).filter fun q => q.1 = 0).card ≤ 1 :=
        card_le_one.2 fun x hx y hy => by
          have h8 := mem_filter.1 hx; have h9 := mem_filter.1 hy
          exact Prod.ext (h8.2.trans h9.2.symm)
            ((mem_filter.1 h8.1).2.trans (mem_filter.1 h9.1).2.symm)
      rw [colSize]; omega
    rw [aft, V_card]
    rcases le_max_iff.1 h1 with h | h <;> omega
  constructor
  · refine le_trans ?_ (hd.trans (by gcongr; exact (min_le_right _ _).trans (min_le_left _ _)))
    refine Nat.cast_le.2 (card_le_card fun f hf => ?_)
    obtain ⟨h1, h2⟩ := mem_filter.1 hf
    refine mem_filter.2 ⟨h1, ?_⟩
    by_contra h
    exact h2 (haft f (hgood f h))
  · set c : ℝ := rowSize s i₀ * (rowSize s i₀ - 1) / 2 with hc
    have hLn : (rowSize s i₀ : ℝ) = n - m := by rw [← hrow]; push_cast; ring
    have hmn : (4 * m : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hN
    have hsplit := Ex_split s (g := fun f => (content (V f) - c) ^ 2) (α := (m : ℝ) ^ 4)
      (β := (2 * m * n) ^ 2) (p := κ) _ (by positivity) (fun f hf hB => ?_) (fun f hf => ?_)
      (by positivity) hd
    · rw [var_mean_eq hs hn0]
      have h1 := Ex_sq_sub s (fun f => content (V f)) c
      have h2 : κ * (2 * m * n) ^ 2 ≤ ε * (n : ℝ) ^ 2 := by
        have : κ ≤ ε / (8 * (m : ℝ) ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
        calc _ ≤ ε / (8 * (m : ℝ) ^ 2) * (2 * m * n) ^ 2 := by gcongr
          _ = ε * (n : ℝ) ^ 2 / 2 := by field_simp; ring
          _ ≤ _ := by have : 0 < ε * (n : ℝ) ^ 2 := by positivity
                      linarith
      have h3 : (m : ℝ) ^ 4 ≤ ε * (n : ℝ) ^ 2 := by
        rw [div_le_iff₀ hε] at hN2
        have h5 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
        have h6 : (n : ℝ) * ε ≤ (n * n) * ε := by gcongr; nlinarith
        linarith
      have h4 : 0 < ε * (n : ℝ) ^ 2 := by positivity
      linarith
    · have h1 := hgood f hB
      have h2 := (V_straight f).content_row (b := m) (by rw [V_card]; exact h1)
      have h3 : rowSize (V f) 0 = rowSize s i₀ := by omega
      rw [h3, ← hc] at h2
      calc _ = |content (V f) - c| ^ 2 := (sq_abs _).symm
        _ ≤ ((m : ℝ) ^ 2) ^ 2 := by gcongr
        _ = _ := by ring
    · obtain ⟨b, h1, h2⟩ := hb f
      have h3 := (V_straight f).content_row (b := b) (by rw [V_card]; exact h1)
      have h4 : (rowSize (V f) 0 : ℝ) = n - b := by rw [← h1]; push_cast; ring
      have h5 : (b : ℝ) ≤ m := by exact_mod_cast h2
      have h6 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
      rw [h4] at h3
      have h7 : |content (V f) - c| ≤ 2 * m * n := by
        rw [hc, hLn]
        have h8 : (b : ℝ) ^ 2 ≤ m * n / 4 := by nlinarith
        have h9 : 0 ≤ (m - b : ℝ) * (2 * n - m - b - 1) := by
          refine mul_nonneg (by linarith) ?_
          have : (1 : ℝ) ≤ m := by exact_mod_cast hm
          linarith
        have h10 : (m - b : ℝ) * (2 * n - m - b - 1) ≤ m * (2 * n) := by
          have : (1 : ℝ) ≤ m := by exact_mod_cast hm
          exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        have h11 : 0 < (m : ℝ) * n := by positivity
        rw [abs_le] at h3 ⊢
        constructor <;> nlinarith [h3.1, h3.2]
      calc _ = |content (V f) - c| ^ 2 := (sq_abs _).symm
        _ ≤ _ := by gcongr

/-- With high probability the random shape also has `m` cells outside a longest line, and the
variance of the conditional mean is negligible. -/
theorem fixed_line {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ s : Diagram, skew s →
    aft s = m → N ≤ s.card →
      (((tabs s).filter fun f => aft (V f) ≠ m).card : ℝ) ≤ ε * nx s ∧
        Ex s (fun f => (avg (V f) - avg s) ^ 2) ≤ ε * (s.card : ℝ) ^ 2 := by
  obtain ⟨N, H⟩ := fixed_row hm hε
  refine ⟨max 1 N, fun s hs ham hN => ?_⟩
  have h0 : 0 < s.card := by omega
  rcases longest_cases h0 with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact H s hs ham (by omega) i (by rw [aft, hi])
  · obtain ⟨h1, h2⟩ := H (BksSkewNormality.tr s) hs.tr (by rwa [aft_tr]) (by rw [card_tr]; omega) i
      (by rw [aft, longest_tr, hi])
    constructor
    · rw [nx, card_tabs_tr] at h1
      refine le_trans (le_of_eq ?_) h1
      have := sum_V_tr hs fun ν => if aft ν ≠ m then 1 else 0
      rw [← card_filter, ← card_filter] at this
      simp only [aft_tr] at this
      rw [this]
    · rw [var_mean_eq hs.tr (by rwa [card_tr]), card_tr] at h2
      rw [var_mean_eq hs h0]
      have e : ∀ g : ℝ → ℝ, Ex (BksSkewNormality.tr s) (fun f => g (content (V f))) =
          Ex s fun f => g (-content (V f)) := fun g => by
        rw [Ex, Ex, card_tabs_tr, sum_V_tr hs fun ν => g (content ν)]
        simp only [content_tr]
      have e1 := e fun x => x
      have e2 : Ex s (fun f => -content (V f)) = -Ex s fun f => content (V f) := by
        have := Ex_const_mul s (-1) fun f => content (V f)
        simpa using this
      rw [e fun x => (x - Ex (BksSkewNormality.tr s) fun f => content (V f)) ^ 2, e1, e2] at h2
      refine le_trans (le_of_eq ?_) h2
      congr 1
      refine Ex_congr s fun f _ => ?_
      ring

/-- The variance on the quadratic scale. -/
theorem sd_ratio {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ s : Diagram, skew s →
    aft s = m → N ≤ s.card → |sd s ^ 2 / (s.card : ℝ) ^ 2 - m / 12| ≤ ε := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨δ, N₁, hδ, H₁⟩ := conc_line (η := min 1 (ε / m)) (lt_min one_pos (by positivity))
    (min_le_left _ _)
  obtain ⟨N₂, H₂⟩ := fixed_line hm (half_pos hε)
  refine ⟨max (max N₁ N₂) (max 1 ⌈m / δ⌉₊), fun s hs ham hN => ?_⟩
  have h0 : 0 < s.card := by omega
  have hn : (0 : ℝ) < s.card := by exact_mod_cast h0
  have h1 := H₁ s hs (by omega) (by omega) (by
    have : m / δ ≤ s.card := (Nat.le_ceil _).trans (by
      exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hN)
    rw [div_le_iff₀ hδ] at this; rw [ham]; linarith)
  have h2 := (H₂ s hs ham (by omega)).2
  rw [ham] at h1
  have h3 : Ex s (fun f => |D12 (V f) - m * (s.card : ℝ) ^ 2|) ≤ ε * (s.card : ℝ) ^ 2 := by
    refine h1.trans ?_
    calc _ ≤ ε / m * (m * (s.card : ℝ) ^ 2) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  have h4 := sd_mix hs
  have h5 : 0 ≤ Ex s fun f => (avg (V f) - avg s) ^ 2 := Ex_nonneg s fun _ _ => by positivity
  have hv : ∀ f : Filling s, 12 * sd (V f) ^ 2 = D12 (V f) := fun f =>
    ((V_straight f).small (by rwa [V_card])).2.1
  have h6 : 12 * (Ex s fun f => sd (V f) ^ 2) - m * (s.card : ℝ) ^ 2 =
      Ex s fun f => D12 (V f) - m * (s.card : ℝ) ^ 2 := by
    rw [← Ex_const_mul]
    simp only [hv, sub_eq_add_neg]
    rw [Ex_add, Ex_const]
  have h7 := Ex_mono s (g := fun f => D12 (V f) - m * (s.card : ℝ) ^ 2)
    (g' := fun f => |D12 (V f) - m * (s.card : ℝ) ^ 2|) fun f _ => le_abs_self _
  have h8 := Ex_mono s (g := fun f => (-1) * |D12 (V f) - m * (s.card : ℝ) ^ 2|)
    (g' := fun f => D12 (V f) - m * (s.card : ℝ) ^ 2)
      fun f _ => by linarith [neg_abs_le (D12 (V f) - m * (s.card : ℝ) ^ 2)]
  rw [Ex_const_mul] at h8
  have h9 : 0 < ε * (s.card : ℝ) ^ 2 := by positivity
  have e : sd s ^ 2 / (s.card : ℝ) ^ 2 - m / 12 =
      (12 * sd s ^ 2 - m * (s.card : ℝ) ^ 2) / (12 * (s.card : ℝ) ^ 2) := by field_simp
  rw [e, abs_div, abs_of_pos (show 0 < 12 * (s.card : ℝ) ^ 2 by positivity),
    div_le_iff₀ (by positivity), abs_le]
  constructor <;> nlinarith

/-! ## The limit of the characteristic functions -/

theorem Ph_tendsto_sinc {m : ℕ} (hm : 0 < m) {s : ℕ → Diagram} (hs : ∀ k, skew (s k))
    (ha : ∀ᶠ k in atTop, aft (s k) = m) (hc : Tendsto (fun k => (s k).card) atTop atTop) (t : ℝ) :
    Tendsto (fun k => Ph (s k) ((t / sd (s k) : ℝ) : ℂ)) atTop
      (𝓝 ((Real.sinc (t / √(m / 12) / 2) ^ m : ℝ) : ℂ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set τ := t / √(m / 12) / 2 with hτ
  have hr : Tendsto (fun k => sd (s k) ^ 2 / ((s k).card : ℝ) ^ 2) atTop (𝓝 (m / 12)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := sd_ratio hm (half_pos hε)
    filter_upwards [ha, hc.eventually_ge_atTop N] with k h1 h2
    rw [Real.dist_eq]
    exact (hN (s k) (hs k) h1 h2).trans_lt (half_lt_self hε)
  have hcR : Tendsto (fun k => ((s k).card : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hc
  have hz : Tendsto (fun k => (s k).card * (t / sd (s k)) / 2) atTop (𝓝 τ) := by
    have h1 : Tendsto (fun k => t / √(sd (s k) ^ 2 / ((s k).card : ℝ) ^ 2) / 2) atTop (𝓝 τ) :=
      ((tendsto_const_nhds.div ((Real.continuous_sqrt.tendsto _).comp hr)
        (by positivity)).div_const 2)
    refine h1.congr fun k => ?_
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq (show 0 ≤ sd (s k) from Real.sqrt_nonneg _),
      Real.sqrt_sq (Nat.cast_nonneg _), div_div_eq_mul_div]
    ring
  have hz0 : Tendsto (fun k => m * |t / sd (s k)|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => (2 * m) * (|(s k).card * (t / sd (s k)) / 2| * ((s k).card : ℝ)⁻¹))
        atTop (𝓝 ((2 * m) * (|τ| * 0))) :=
      (hz.abs.mul (tendsto_inv_atTop_zero.comp hcR)).const_mul _
    rw [mul_zero, mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hcR.eventually_gt_atTop 0] with k hk
    rw [abs_div, abs_mul, abs_of_pos hk, abs_two]; field_simp
  rw [Metric.tendsto_nhds]
  intro ε hε
  set c : ℂ := ((Real.sinc τ ^ m : ℝ) : ℂ) with hcc
  have hc1 : ‖c‖ ≤ 1 := by
    rw [hcc, Complex.norm_real, Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
  set ω := ε / 8 with hω
  have hω0 : 0 < ω := by positivity
  obtain ⟨δ, hδ, H⟩ := Ph_near_sinc m τ hω0
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * (|τ| + 1) := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  obtain ⟨N, hN⟩ := fixed_line hm (ε := min ω (ω ^ 2 / C ^ 2)) (lt_min hω0 (by positivity))
  filter_upwards [ha, hc.eventually_ge_atTop (max 1 N),
    (Metric.tendsto_nhds.1 hz) (min δ 1) (lt_min hδ one_pos),
    hz0.eventually (gt_mem_nhds hδ)] with k h1 h2 h3 h4
  obtain ⟨h5, h6⟩ := hN (s k) (hs k) h1 ((le_max_right _ _).trans h2)
  have h0 : 0 < (s k).card := by omega
  have hn : (0 : ℝ) < (s k).card := by exact_mod_cast h0
  set z := t / sd (s k)
  rw [Real.dist_eq] at h3
  rw [dist_eq_norm]
  refine (Ph_sub_le (hs k) z hc1).trans_lt ?_
  have i1 : Ex (s k) (fun f => ‖Ph (V f) z - c‖) ≤ ω + ω * 2 := by
    refine Ex_split (s k) (g := fun f => ‖Ph (V f) z - c‖) (α := ω) (β := 2) (p := ω)
      (fun f => aft (V f) ≠ m) hω0.le (fun f _ hB => ?_) (fun f _ => ?_) zero_le_two ?_
    · exact H (V f) (V_straight f) (by rwa [V_card]) (not_not.1 hB) z
        (by rw [V_card]; exact h3.le.trans (min_le_left _ _)) h4.le
    · refine (norm_sub_le _ _).trans ?_
      linarith [norm_Ph_le (V f) z]
    · refine le_trans (le_of_eq ?_) (h5.trans (by gcongr; exact min_le_left _ _))
      congr!
  have hzC : (s k).card * |z| ≤ C := by
    have h7 : |(s k).card * z / 2| ≤ |τ| + 1 := by
      have h8 := abs_add_le ((s k).card * z / 2 - τ) τ
      rw [sub_add_cancel] at h8
      linarith [h3.le.trans (min_le_right _ _)]
    rw [abs_div, abs_mul, abs_of_pos hn, abs_two] at h7
    linarith
  have i2 : Ex (s k) (fun f => |avg (V f) - avg (s k)| * |z|) ≤ ω := by
    calc _ ≤ Ex (s k) fun f => (z ^ 2 / (2 * ω)) * (avg (V f) - avg (s k)) ^ 2 + ω / 2 :=
          Ex_mono _ fun f _ => by
            set x := |avg (V f) - avg (s k)| * |z| with hx
            have h7 : z ^ 2 / (2 * ω) * (avg (V f) - avg (s k)) ^ 2 = x ^ 2 / (2 * ω) := by
              rw [hx, mul_pow, sq_abs, sq_abs]; ring
            rw [h7, ← sub_nonneg]
            have : x ^ 2 / (2 * ω) + ω / 2 - x = (x - ω) ^ 2 / (2 * ω) := by field_simp; ring
            rw [this]; positivity
      _ ≤ _ := by
          rw [Ex_add, Ex_const, Ex_const_mul]
          have h7 : z ^ 2 / (2 * ω) * Ex (s k) (fun f => (avg (V f) - avg (s k)) ^ 2) ≤
              z ^ 2 / (2 * ω) * (ω ^ 2 / C ^ 2 * ((s k).card : ℝ) ^ 2) := by
            gcongr; exact h6.trans (by gcongr; exact min_le_right _ _)
          have h8 : z ^ 2 / (2 * ω) * (ω ^ 2 / C ^ 2 * ((s k).card : ℝ) ^ 2) =
              ω / 2 * (((s k).card * |z|) ^ 2 / C ^ 2) := by
            rw [mul_pow, sq_abs]; field_simp
          have h9 : ((s k).card * |z|) ^ 2 / C ^ 2 ≤ 1 := by
            rw [div_le_one (by positivity)]; gcongr
          have h10 : ω / 2 * (((s k).card * |z|) ^ 2 / C ^ 2) ≤ ω / 2 * 1 := by gcongr
          linarith
  have : ω * 8 = ε := by rw [hω]; ring
  linarith

end BksSkewNormality
