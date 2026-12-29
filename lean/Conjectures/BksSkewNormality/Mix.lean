import Conjectures.BksSkewNormality.Shape
import Conjectures.BksSkewNormality.Dominant

/-!
# Concentration of the conditional variance

Given the random shape the major index has the law of a straight shape.  The conditional variance
is concentrated near the variance, and the variance of the conditional mean is negligible, uniformly
as the number of cells outside a longest line grows.
-/

open scoped Classical
open Finset

namespace BksSkewNormality

open Straight

variable {s : Diagram}

/-! ## Averages -/

theorem avg_eq (s : Diagram) : avg s = Ex s fun f => (major f : ℝ) := rfl

theorem sd_sq (s : Diagram) : sd s ^ 2 = Ex s fun f => ((major f : ℝ) - avg s) ^ 2 := by
  rw [sd, Real.sq_sqrt (by positivity), Ex]

/-- Averages of a function of the random shape and the major index. -/
theorem Ex_major (hs : skew s) (G : Diagram → ℕ → ℝ) :
    Ex s (fun f => G (V f) (major f)) = Ex s fun f => Ex (V f) fun q => G (V f) (major q) := by
  have := Ex_V hs fun ν d => G ν (wsum 1 d)
  simp only [major_eq]
  exact this

theorem Ex_nonneg (s : Diagram) {g : Filling s → ℝ} (h : ∀ f ∈ tabs s, 0 ≤ g f) : 0 ≤ Ex s g :=
  div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)

theorem Ex_congr (s : Diagram) {g g' : Filling s → ℝ} (h : ∀ f ∈ tabs s, g f = g' f) :
    Ex s g = Ex s g' := by rw [Ex, Ex, sum_congr rfl h]

/-- The mean of the conditional means. -/
theorem avg_mix (hs : skew s) : avg s = Ex s fun f => avg (V f) :=
  Ex_major hs fun _ x => (x : ℝ)

/-- The decomposition of the variance. -/
theorem sd_mix (hs : skew s) :
    sd s ^ 2 = Ex s (fun f => sd (V f) ^ 2) + Ex s fun f => (avg (V f) - avg s) ^ 2 := by
  rw [sd_sq, Ex_major hs fun _ x => ((x : ℝ) - avg s) ^ 2, ← Ex_add]
  refine Ex_congr s fun f _ => ?_
  have h1 : (fun q : Filling (V f) => ((major q : ℝ) - avg s) ^ 2) = fun q =>
      ((major q : ℝ) - avg (V f)) ^ 2 + (2 * (avg (V f) - avg s) * major q +
        ((avg (V f) - avg s) ^ 2 - 2 * (avg (V f) - avg s) * avg (V f))) := by
    funext q; ring
  rw [h1, Ex_add, Ex_add, Ex_const_mul, Ex_const, ← avg_eq, ← sd_sq]; ring

/-- The conditional mean is an affine function of the content sum. -/
theorem avg_V (f : Filling s) (h0 : 0 < s.card) :
    avg (V f) = (s.card * (s.card - 1) / 2 - content (V f)) / 2 := by
  have := ((V_straight f).small (by rwa [V_card])).2.2.1
  rwa [V_card] at this

theorem var_mean_eq (hs : skew s) (h0 : 0 < s.card) :
    (Ex s fun f => (avg (V f) - avg s) ^ 2) =
      (1 / 4) * Ex s fun f => (content (V f) - Ex s fun f => content (V f)) ^ 2 := by
  have h1 : avg s = (s.card * (s.card - 1) / 2 - Ex s fun f => content (V f)) / 2 := by
    rw [avg_mix hs]
    have h2 : (fun f : Filling s => avg (V f)) =
        fun f => (-(1 / 2)) * content (V f) + (s.card * (s.card - 1) / 2) / 2 := by
      funext f; rw [avg_V f h0]; ring
    rw [h2, Ex_add, Ex_const_mul, Ex_const]; ring
  rw [← Ex_const_mul]
  refine Ex_congr s fun f _ => ?_
  rw [avg_V f h0, h1]; ring

theorem var_mean_le (hs : skew s) (h0 : 0 < s.card) :
    (Ex s fun f => (avg (V f) - avg s) ^ 2) ≤ (s.card : ℝ) ^ 2 / 4 := by
  obtain ⟨h1, h2⟩ := variance_content hs
  rw [var_mean_eq hs h0]
  have : (0 : ℝ) < s.card := by exact_mod_cast h0
  nlinarith

/-- An average with a small exceptional set. -/
theorem Ex_split (s : Diagram) {g : Filling s → ℝ} {α β p : ℝ} (B : Filling s → Prop)
    [DecidablePred B]
    (hα : 0 ≤ α) (h1 : ∀ f ∈ tabs s, ¬ B f → g f ≤ α) (h2 : ∀ f ∈ tabs s, g f ≤ β) (hβ : 0 ≤ β)
    (h3 : (((tabs s).filter B).card : ℝ) ≤ p * nx s) : Ex s g ≤ α + p * β := by
  have h0 : (0 : ℝ) < nx s := by exact_mod_cast nx_pos s
  rw [Ex, ← nx, div_le_iff₀ h0, ← sum_filter_add_sum_filter_not _ B]
  have e1 : ∑ f ∈ (tabs s).filter B, g f ≤ ((tabs s).filter B).card * β := by
    rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun f hf => h2 f (mem_filter.1 hf).1
  have e2 : ∑ f ∈ (tabs s).filter (fun f => ¬ B f), g f ≤ nx s * α := by
    refine (sum_le_card_nsmul _ _ α fun f hf => h1 f (mem_filter.1 hf).1 (mem_filter.1 hf).2).trans ?_
    rw [nsmul_eq_mul]
    have : (((tabs s).filter fun f => ¬ B f).card : ℝ) ≤ nx s := by
      exact_mod_cast card_le_card (filter_subset _ _)
    gcongr
  have e3 : ((tabs s).filter B).card * β ≤ p * nx s * β := by gcongr
  nlinarith

/-! ## Longest lines -/

theorem rowSize_le_longest (s : Diagram) (i : ℕ) : rowSize s i ≤ longest s := by
  rcases (s.filter fun q => q.1 = i).eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rw [rowSize, h]; exact Nat.zero_le _
  · obtain ⟨h1, rfl⟩ := mem_filter.1 hp
    exact (le_max_left _ _).trans (le_sup (f := fun p : ℕ × ℕ =>
      max (s.filter fun q => q.1 = p.1).card (s.filter fun q => q.2 = p.2).card) h1)

theorem longest_tr (s : Diagram) : longest (BksSkewNormality.tr s) = longest s := by
  have key : ∀ s : Diagram, longest (BksSkewNormality.tr s) ≤ longest s := fun s => by
    refine Finset.sup_le fun p hp => max_le ?_ ?_
    · change rowSize (BksSkewNormality.tr s) p.1 ≤ _
      rw [rowSize_tr]
      rw [mem_tr'] at hp
      exact (le_max_right _ _).trans (le_sup (f := fun p : ℕ × ℕ =>
        max (s.filter fun q => q.1 = p.1).card (s.filter fun q => q.2 = p.2).card) hp)
    · change colSize (BksSkewNormality.tr s) p.2 ≤ _
      rw [← rowSize_tr, tr_tr]; exact rowSize_le_longest s _
  refine le_antisymm (key s) ?_
  have := key (BksSkewNormality.tr s)
  rwa [tr_tr] at this

theorem aft_tr (s : Diagram) : aft (BksSkewNormality.tr s) = aft s := by
  rw [aft, aft, longest_tr, card_tr]

theorem longest_cases (h0 : 0 < s.card) :
    (∃ i, longest s = rowSize s i) ∨ ∃ i, longest s = rowSize (BksSkewNormality.tr s) i := by
  obtain ⟨p, _, hp⟩ := exists_mem_eq_sup s (card_pos.1 h0) fun p : ℕ × ℕ =>
    max (s.filter fun q => q.1 = p.1).card (s.filter fun q => q.2 = p.2).card
  rcases max_choice (s.filter fun q => q.1 = p.1).card (s.filter fun q => q.2 = p.2).card with h | h
  · exact Or.inl ⟨p.1, hp.trans h⟩
  · exact Or.inr ⟨p.2, by rw [rowSize_tr]; exact hp.trans h⟩

theorem rowTop_one_le (s : Diagram) : rowTop s 1 ≤ longest s := by
  obtain ⟨A, h1, h2⟩ := exists_rowTop s 1
  rw [h2]
  rcases Finset.card_le_one_iff_subset_singleton.1 h1 with ⟨i, hi⟩
  refine (sum_le_sum_of_subset hi).trans ?_
  rw [sum_singleton]; exact rowSize_le_longest s i

theorem rowSize_le_rowTop (s : Diagram) (i : ℕ) : rowSize s i ≤ rowTop s 1 := by
  have := le_rowTop s (A := {i}) (k := 1) (by simp)
  rwa [sum_singleton] at this

theorem straight.rowSize_anti {ν : Diagram} (hν : straight ν) (i : ℕ) : rowSize ν i ≤ rowSize ν 0 :=
  hν.prof.al (Nat.zero_le i)

theorem straight.longest_le {ν : Diagram} (hν : straight ν) (h0 : 0 < ν.card) :
    longest ν ≤ max (rowSize ν 0) (rowSize (BksSkewNormality.tr ν) 0) := by
  rcases longest_cases h0 with ⟨i, h⟩ | ⟨i, h⟩ <;> rw [h]
  · exact (hν.rowSize_anti i).trans (le_max_left _ _)
  · exact (hν.tr.rowSize_anti i).trans (le_max_right _ _)

theorem longest_le_V (hs : skew s) (h0 : 0 < s.card) {f : Filling s} (hf : f ∈ tabs s) :
    longest s ≤ longest (V f) := by
  rcases longest_cases h0 with ⟨i, h⟩ | ⟨i, h⟩ <;> rw [h]
  · refine (rowSize_le_rowTop s i).trans ((rowTop_le f 1).trans ?_)
    rw [topSum_one]; exact rowSize_le_longest _ _
  · refine (rowSize_le_rowTop _ i).trans ((colTop_le hs 1 hf).trans ?_)
    rw [topSum_one, ← longest_tr (V f)]; exact rowSize_le_longest _ _

theorem aft_V_le (hs : skew s) (h0 : 0 < s.card) {f : Filling s} (hf : f ∈ tabs s) :
    aft (V f) ≤ aft s := by
  have := longest_le_V hs h0 hf
  rw [aft, aft, V_card]; omega

theorem straight.hk_tr {ν : Diagram} (hν : straight ν) {p : ℕ × ℕ} (hp : p ∈ ν) :
    hk (BksSkewNormality.tr ν) p.swap = hk ν p := by
  obtain ⟨i, j⟩ := p
  rw [hν.hk_eq hp, Prod.swap_prod_mk, hν.tr.hk_eq (mem_tr.2 hp), tr_tr]; omega

theorem D12_tr {ν : Diagram} (hν : straight ν) : D12 (BksSkewNormality.tr ν) = D12 ν := by
  rw [D12, D12, card_tr, sum_tr]
  congr 1
  exact sum_congr rfl fun p hp => by rw [hν.hk_tr hp]

theorem D12_nonneg {ν : Diagram} (hν : straight ν) (h0 : 0 < ν.card) : 0 ≤ D12 ν := by
  rw [← (hν.small h0).2.1]; positivity

/-! ## A dominant line -/

/-- The variance of the random shape when one row dominates. -/
theorem conc_row {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) : ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧ ∀ s : Diagram,
    skew s → N ≤ s.card → ∀ i₀, aft s = s.card - rowSize s i₀ → 0 < aft s →
      (aft s : ℝ) ≤ δ * s.card →
        Ex s (fun f => |D12 (V f) - aft s * (s.card : ℝ) ^ 2|) ≤ η * (aft s * (s.card : ℝ) ^ 2) := by
  refine ⟨min (η / 24) ((η / 8) ^ 2 / 576), max 1 ⌈16 / η⌉₊, lt_min (by positivity) (by positivity),
    fun s hs hN i₀ hai ha0 had => ?_⟩
  set a := aft s
  set n := s.card with hn
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha0
  have hle : rowSize s i₀ ≤ n := card_le_card (filter_subset _ _)
  have hYa : (s.filter fun p => p.1 ≠ i₀).card = a := by
    have : rowSize s i₀ + (s.filter fun p => p.1 ≠ i₀).card = n := by
      rw [rowSize, card_filter_add_card_filter_not]
    omega
  have hd := dominant (ε := η / 8) (by positivity) (by linarith) hs i₀ ha0 hYa
    (had.trans (by gcongr; exact min_le_right _ _))
  have hηn : 16 ≤ η * n := by
    have h1 : 16 / η ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
    rw [div_le_iff₀ hη] at h1; linarith
  have hrow : (rowSize s i₀ : ℝ) = n - a := by
    have : rowSize s i₀ + a = n := by omega
    rw [← this]; push_cast; ring
  have hb : ∀ f ∈ tabs s, ∃ b : ℕ, rowSize (V f) 0 + b = (V f).card ∧ b ≤ a := fun f _ => by
    have h1 := (rowSize_le_rowTop s i₀).trans (rowTop_le f 1)
    rw [topSum_one] at h1
    have h2 : rowSize (V f) 0 ≤ (V f).card := card_le_card (filter_subset _ _)
    have h3 := V_card f
    exact ⟨(V f).card - rowSize (V f) 0, by omega, by omega⟩
  have hsplit := Ex_split s (g := fun f => |D12 (V f) - a * (n : ℝ) ^ 2|)
    (α := η * 6 / 8 * (a * (n : ℝ) ^ 2)) (β := a * (n : ℝ) ^ 2) (p := η / 8) _ (by positivity)
    (fun f hf hB => ?_) (fun f hf => ?_) (by positivity) hd
  · refine hsplit.trans ?_
    have : 0 < a * (n : ℝ) ^ 2 := by positivity
    nlinarith
  · obtain ⟨b, h1, h2⟩ := hb f hf
    obtain ⟨h3, h4⟩ := (V_straight f).D12_row h1
    rw [V_card] at h1 h3 h4
    have h5 : (rowSize (V f) 0 : ℝ) = n - b := by rw [hn, ← h1]; push_cast; ring
    have h6 : (b : ℝ) ≤ a := by exact_mod_cast h2
    rw [not_lt, hrow, h5] at hB
    have h7 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    have h8 : (b : ℝ) * n ^ 2 ≤ a * n ^ 2 := by gcongr
    have h9 : (a : ℝ) * n ^ 2 - b * n ^ 2 ≤ η / 8 * a * n ^ 2 := by
      rw [← sub_mul]; gcongr; linarith
    have h10 : (n : ℝ) * (b : ℝ) ^ 2 ≤ η / 24 * (a * n ^ 2) := by
      have : (a : ℝ) ≤ η / 24 * n := had.trans (by gcongr; exact min_le_left _ _)
      calc _ ≤ (n : ℝ) * (a : ℝ) ^ 2 := by gcongr
        _ = n * a * a := by ring
        _ ≤ n * a * (η / 24 * n) := by gcongr
        _ = _ := by ring
    have h11 : (n : ℝ) * b ≤ η / 16 * (a * n ^ 2) := by
      calc _ ≤ (n : ℝ) * a := by gcongr
        _ ≤ (n * a) * (η * n / 16) := by
            nth_rw 1 [← mul_one ((n : ℝ) * a)]; gcongr; linarith
        _ = _ := by ring
    have h12 : 0 < a * (n : ℝ) ^ 2 := by positivity
    rw [abs_le]; constructor <;> nlinarith
  · obtain ⟨b, h1, h2⟩ := hb f hf
    obtain ⟨h3, -⟩ := (V_straight f).D12_row h1
    have h4 := D12_nonneg (V_straight f) (by rwa [V_card])
    rw [V_card] at h3
    have h6 : (b : ℝ) ≤ a := by exact_mod_cast h2
    have h8 : (b : ℝ) * n ^ 2 ≤ a * n ^ 2 := by gcongr
    rw [abs_le]; constructor <;> linarith

/-- The variance of the random shape when one line dominates. -/
theorem conc_line {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) : ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧ ∀ s : Diagram,
    skew s → N ≤ s.card → 0 < aft s → (aft s : ℝ) ≤ δ * s.card →
      Ex s (fun f => |D12 (V f) - aft s * (s.card : ℝ) ^ 2|) ≤ η * (aft s * (s.card : ℝ) ^ 2) := by
  obtain ⟨δ, N, hδ, H⟩ := conc_row hη hη1
  refine ⟨δ, max 1 N, hδ, fun s hs hN ha0 had => ?_⟩
  rcases longest_cases (s := s) (by omega) with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact H s hs (by omega) i (by rw [aft, hi]) ha0 had
  · have h1 := H (BksSkewNormality.tr s) hs.tr (by rw [card_tr]; omega) i
      (by rw [aft, longest_tr, hi]) (by rwa [aft_tr]) (by rwa [aft_tr, card_tr])
    rw [aft_tr, card_tr] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [Ex, Ex, card_tabs_tr, sum_V_tr hs fun ν => |D12 ν - aft s * (s.card : ℝ) ^ 2|]
    congr 1
    exact sum_congr rfl fun f _ => by rw [D12_tr (V_straight f)]

/-! ## No dominant line -/

theorem conc_bulk {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) : ∃ N : ℕ, ∀ s : Diagram, skew s →
    N ≤ s.card → δ * s.card ≤ aft s → ∃ S : ℝ, aft s * (s.card : ℝ) ^ 2 / 24 ≤ S ∧
      Ex s (fun f => |D12 (V f) - S|) ≤ η * S := by
  -- the number of lines
  obtain ⟨K, hK⟩ := exists_nat_gt (192 / (η * δ))
  set ε := min (δ / 2) (min (η * δ / (96 * (6 * K + 2))) (1 / (4 * (K + 1)))) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hN : ∃ N, ∀ k ≤ K, ∀ s : Diagram, skew s → N ≤ s.card →
      (((tabs s).filter fun f => (rowTop s k : ℝ) + ε * s.card ≤ topSum (V f) k).card : ℝ) ≤
        ε * (tabs s).card ∧
      (((tabs s).filter fun f => (rowTop (BksSkewNormality.tr s) k : ℝ) + ε * s.card ≤
        topSum (BksSkewNormality.tr (V f)) k).card : ℝ) ≤ ε * (tabs s).card := by
    choose N₁ h₁ using fun k => lines_rows k hε0
    choose N₂ h₂ using fun k => lines_cols k hε0
    refine ⟨(range (K + 1)).sup fun k => max (N₁ k) (N₂ k), fun k hk s hs hn => ?_⟩
    have := (le_sup (f := fun k => max (N₁ k) (N₂ k)) (mem_range.2 (Nat.lt_succ_of_le hk))).trans hn
    exact ⟨h₁ k s hs ((le_max_left _ _).trans this), h₂ k s hs ((le_max_right _ _).trans this)⟩
  obtain ⟨N, hN⟩ := hN
  refine ⟨max (max N 16) ⌈672 / (η * δ)⌉₊, fun s hs hn ha => ?_⟩
  set n := s.card with hnn
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  let B : Filling s → Prop := fun f => ∃ k ∈ range (K + 1),
    (rowTop s k : ℝ) + ε * n ≤ topSum (V f) k ∨
      (rowTop (BksSkewNormality.tr s) k : ℝ) + ε * n ≤ topSum (BksSkewNormality.tr (V f)) k
  have hB : (((tabs s).filter B).card : ℝ) ≤ (2 * (K + 1) * ε) * nx s := by
    have h1 : ((tabs s).filter B).card ≤ ∑ k ∈ range (K + 1),
        (((tabs s).filter fun f => (rowTop s k : ℝ) + ε * n ≤ topSum (V f) k).card +
          ((tabs s).filter fun f => (rowTop (BksSkewNormality.tr s) k : ℝ) + ε * n ≤
            topSum (BksSkewNormality.tr (V f)) k).card) := by
      refine (card_le_card fun f hf => ?_).trans (card_biUnion_le.trans
        (sum_le_sum fun k _ => card_union_le _ _))
      obtain ⟨h1, k, h2, h3⟩ := mem_filter.1 hf
      refine mem_biUnion.2 ⟨k, h2, ?_⟩
      rcases h3 with h3 | h3
      · exact mem_union_left _ (mem_filter.2 ⟨h1, h3⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨h1, h3⟩)
    refine (Nat.cast_le.2 h1).trans ?_
    push_cast
    refine (sum_le_card_nsmul _ _ (2 * ε * nx s) fun k hk => ?_).trans (le_of_eq ?_)
    · obtain ⟨h2, h3⟩ := hN k (by have := mem_range.1 hk; omega) s hs (by omega)
      rw [nx]; linarith
    · rw [card_range, nsmul_eq_mul]; push_cast; ring
  have hp : 2 * (K + 1) * ε ≤ 1 / 2 := by
    have : ε ≤ 1 / (4 * (K + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc _ ≤ 2 * ((K : ℝ) + 1) * (1 / (4 * (K + 1))) := by gcongr
      _ = 1 / 2 := by field_simp; norm_num
  -- a typical tableau
  obtain ⟨f₀, hf₀, hB₀⟩ : ∃ f ∈ tabs s, ¬ B f := by
    by_contra hc
    push Not at hc
    rw [filter_true_of_mem hc, ← nx] at hB
    have : (0 : ℝ) < nx s := by exact_mod_cast nx_pos s
    nlinarith
  have good : ∀ f ∈ tabs s, ¬ B f → ∀ k ≤ K,
      ((rowTop s k : ℝ) ≤ topSum (V f) k ∧ (topSum (V f) k : ℝ) ≤ rowTop s k + ε * n) ∧
      ((rowTop (BksSkewNormality.tr s) k : ℝ) ≤ topSum (BksSkewNormality.tr (V f)) k ∧
        (topSum (BksSkewNormality.tr (V f)) k : ℝ) ≤ rowTop (BksSkewNormality.tr s) k + ε * n) := by
    intro f hf hBf k hk
    have h1 : ¬ _ := fun h => hBf ⟨k, mem_range.2 (Nat.lt_succ_of_le hk), Or.inl h⟩
    have h2 : ¬ _ := fun h => hBf ⟨k, mem_range.2 (Nat.lt_succ_of_le hk), Or.inr h⟩
    exact ⟨⟨by exact_mod_cast rowTop_le f k, (not_le.1 h1).le⟩,
      by exact_mod_cast colTop_le hs k hf, (not_le.1 h2).le⟩
  have hcard : ∀ f : Filling s, 0 < (V f).card := fun f => by rwa [V_card]
  have hK1 : 1 ≤ K := by
    have : (0 : ℝ) < K := lt_trans (by positivity) hK
    exact_mod_cast this
  have haft : (aft s : ℝ) / 2 ≤ aft (V f₀) := by
    have h1 := (V_straight f₀).longest_le (hcard f₀)
    obtain ⟨⟨-, h2⟩, -, h3⟩ := good f₀ hf₀ hB₀ 1 hK1
    rw [topSum_one] at h2 h3
    have h4 : (rowTop s 1 : ℝ) ≤ longest s := by exact_mod_cast rowTop_one_le s
    have h5 : (rowTop (BksSkewNormality.tr s) 1 : ℝ) ≤ longest s := by
      rw [← longest_tr s]; exact_mod_cast rowTop_one_le _
    have h6 : (longest (V f₀) : ℝ) ≤ longest s + ε * n := by
      have : (longest (V f₀) : ℝ) ≤ max (rowSize (V f₀) 0 : ℝ)
          (rowSize (BksSkewNormality.tr (V f₀)) 0) := by exact_mod_cast h1
      refine this.trans (max_le ?_ ?_) <;> linarith
    have h7 : (n : ℝ) - longest (V f₀) ≤ aft (V f₀) := by
      rw [aft, V_card, sub_le_iff_le_add]; exact_mod_cast (show n ≤ n - longest (V f₀) + longest (V f₀) by omega)
    have h8 : (aft s : ℝ) = n - longest s := by
      have : longest s ≤ n := by
        rcases longest_cases hn0 with ⟨i, h⟩ | ⟨i, h⟩ <;> rw [h]
        · exact card_le_card (filter_subset _ _)
        · rw [hnn, ← card_tr]; exact card_le_card (filter_subset _ _)
      rw [aft, Nat.cast_sub this]
    have h9 : ε * n ≤ δ / 2 * n := by gcongr; exact min_le_left _ _
    linarith
  have hS := ((V_straight f₀).small (hcard f₀)).2.2.2.2 (by rw [V_card]; omega)
  rw [V_card, ← hnn] at hS
  have hS' : aft s * (n : ℝ) ^ 2 / 24 ≤ D12 (V f₀) := by
    have : (aft s : ℝ) / 2 * n ^ 2 ≤ aft (V f₀) * n ^ 2 := by gcongr
    linarith
  refine ⟨D12 (V f₀), hS', ?_⟩
  have hSd : δ * (n : ℝ) ^ 3 / 24 ≤ D12 (V f₀) := by
    have : δ * n * (n : ℝ) ^ 2 ≤ aft s * n ^ 2 := by gcongr
    nlinarith
  have hup : ∀ f, 0 ≤ D12 (V f) ∧ D12 (V f) ≤ (n : ℝ) ^ 3 := fun f => by
    refine ⟨D12_nonneg (V_straight f) (hcard f), ?_⟩
    have h1 := ((V_straight f).small (hcard f)).2.2.2.1
    rw [V_card, ← hnn] at h1
    have h2 : (aft (V f) : ℝ) ≤ n := by
      have : aft (V f) ≤ n := by rw [aft, V_card]; omega
      exact_mod_cast this
    calc _ ≤ _ := h1
      _ ≤ (n : ℝ) * n ^ 2 := by gcongr
      _ = _ := by ring
  have hsplit := Ex_split s (g := fun f => |D12 (V f) - D12 (V f₀)|)
    (α := (4 * K * ε + 2 / (K + 1) ^ 2) * (n : ℝ) ^ 3 + 7 * (n : ℝ) ^ 2) (β := (n : ℝ) ^ 3) B
    (by positivity) (fun f hf hBf => ?_) (fun f _ => ?_) (by positivity) hB
  · refine hsplit.trans ?_
    have e1 : (6 * K + 2) * ε ≤ η * δ / 96 := by
      have : ε ≤ η * δ / (96 * (6 * K + 2)) := (min_le_right _ _).trans (min_le_left _ _)
      calc _ ≤ (6 * (K : ℝ) + 2) * (η * δ / (96 * (6 * K + 2))) := by gcongr
        _ = _ := by field_simp
    have e2 : 2 / ((K : ℝ) + 1) ^ 2 ≤ η * δ / 96 := by
      rw [div_lt_iff₀ (by positivity)] at hK
      rw [div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      have h1 : (K : ℝ) * (η * δ) ≤ (K + 1) ^ 2 * (η * δ) := by gcongr; nlinarith
      linarith
    have e3 : 7 * (n : ℝ) ^ 2 ≤ η * δ / 96 * n ^ 3 := by
      have h1 : 672 / (η * δ) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
      rw [div_le_iff₀ (by positivity)] at h1
      calc 7 * (n : ℝ) ^ 2 = 672 / 96 * n ^ 2 := by norm_num
        _ ≤ (n * (η * δ)) / 96 * n ^ 2 := by gcongr
        _ = _ := by ring
    have e4 : η * (δ * (n : ℝ) ^ 3 / 24) ≤ η * D12 (V f₀) := by gcongr
    have e5 : 0 < (n : ℝ) ^ 3 := by positivity
    have e6 := mul_le_mul_of_nonneg_right (add_le_add e1 e2) e5.le
    nlinarith
  · have h1 := D12_sub (V_straight f) (V_straight f₀) (by rw [V_card, V_card]) (K := K) (ε := ε)
      (fun k hk => ?_) fun k hk => ?_
    · rwa [V_card] at h1
    all_goals
      rw [V_card, ← hnn]
      have h1 := good f hf hBf k hk
      have h2 := good f₀ hf₀ hB₀ k hk
      rw [abs_le]; constructor <;> linarith [h1.1.1, h1.1.2, h1.2.1, h1.2.2, h2.1.1, h2.1.2, h2.2.1, h2.2.2]
  · obtain ⟨h1, h2⟩ := hup f
    obtain ⟨h3, h4⟩ := hup f₀
    rw [abs_le]; constructor <;> linarith

/-! ## The concentration statement -/

/-- The conditional variance is concentrated near the variance and the conditional mean near the
mean, uniformly as the number of cells outside a longest line grows. -/
theorem concentration {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) : ∃ A : ℕ, ∀ s : Diagram, skew s →
    A ≤ aft s → aft s * (s.card : ℝ) ^ 2 / 576 ≤ sd s ^ 2 ∧
      Ex s (fun f => |sd (V f) ^ 2 - sd s ^ 2|) ≤ η * sd s ^ 2 ∧
        Ex s (fun f => (avg (V f) - avg s) ^ 2) ≤ η * sd s ^ 2 := by
  obtain ⟨δ, N₁, hδ, H₁⟩ := conc_line (η := η / 8) (by positivity) (by linarith)
  obtain ⟨N₂, H₂⟩ := conc_bulk (η := η / 8) (δ := δ) (by positivity) hδ
  refine ⟨max (max N₁ N₂) (max 1 ⌈576 / η⌉₊), fun s hs hA => ?_⟩
  set a := aft s
  set n := s.card with hn
  have han : a ≤ n := Nat.sub_le _ _
  have ha0 : 0 < a := by omega
  have hn0 : 0 < n := by omega
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  obtain ⟨S, hS1, hS2⟩ : ∃ S : ℝ, a * (n : ℝ) ^ 2 / 24 ≤ S ∧
      Ex s (fun f => |D12 (V f) - S|) ≤ η / 8 * S := by
    rcases le_total (a : ℝ) (δ * n) with h | h
    · refine ⟨a * (n : ℝ) ^ 2, ?_, H₁ s hs (by omega) ha0 h⟩
      have : 0 < a * (n : ℝ) ^ 2 := by positivity
      linarith
    · exact H₂ s hs (by omega) h
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS1
  have hm := var_mean_le hs hn0
  have hm' : (Ex s fun f => (avg (V f) - avg s) ^ 2) ≤ η / 96 * S := by
    refine hm.trans ?_
    have h1 : 576 / η ≤ a := (Nat.le_ceil _).trans (by
      exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hA)
    rw [div_le_iff₀ hη] at h1
    calc (n : ℝ) ^ 2 / 4 = η / 96 * (576 / η * n ^ 2 / 24) := by field_simp; norm_num
      _ ≤ η / 96 * (a * n ^ 2 / 24) := by
          have : 576 / η ≤ a := by rwa [div_le_iff₀ hη]
          gcongr
      _ ≤ _ := by gcongr
  have hm0 : 0 ≤ Ex s fun f => (avg (V f) - avg s) ^ 2 := Ex_nonneg s fun _ _ => by positivity
  have hv : ∀ f : Filling s, 12 * sd (V f) ^ 2 = D12 (V f) := fun f =>
    ((V_straight f).small (by rwa [V_card])).2.1
  -- the variance
  have hσ : |12 * sd s ^ 2 - S| ≤ η / 4 * S := by
    have h1 := sd_mix hs
    have h2 : 12 * (Ex s fun f => sd (V f) ^ 2) - S = Ex s fun f => D12 (V f) - S := by
      rw [← Ex_const_mul]
      simp only [hv, sub_eq_add_neg]
      rw [Ex_add, Ex_const]
    have h3 : |Ex s fun f => D12 (V f) - S| ≤ η / 8 * S := by
      refine le_trans ?_ hS2
      have h4 := Ex_mono s (g := fun f => D12 (V f) - S) (g' := fun f => |D12 (V f) - S|)
        fun f _ => le_abs_self _
      have h5 := Ex_mono s (g := fun f => (-1) * |D12 (V f) - S|) (g' := fun f => D12 (V f) - S)
        fun f _ => by linarith [neg_abs_le (D12 (V f) - S)]
      rw [Ex_const_mul] at h5
      rw [abs_le]; constructor <;> linarith
    rw [← h2] at h3
    rw [h1]; rw [abs_le] at *; constructor <;> linarith [h3.1, h3.2]
  have hσ' := abs_le.1 hσ
  have hSσ : S ≤ 24 * sd s ^ 2 := by nlinarith
  refine ⟨by linarith, ?_, by nlinarith⟩
  have h1 : Ex s (fun f => 12 * |sd (V f) ^ 2 - sd s ^ 2|) ≤
      Ex s fun f => |D12 (V f) - S| + η / 4 * S := Ex_mono s fun f _ => by
    have h2 : 12 * (sd (V f) ^ 2 - sd s ^ 2) = (D12 (V f) - S) - (12 * sd s ^ 2 - S) := by
      rw [← hv]; ring
    calc _ = |12 * (sd (V f) ^ 2 - sd s ^ 2)| := by rw [abs_mul]; norm_num
      _ ≤ |D12 (V f) - S| + |12 * sd s ^ 2 - S| := by rw [h2]; exact abs_sub _ _
      _ ≤ _ := by gcongr
  rw [Ex_const_mul, Ex_add, Ex_const] at h1
  nlinarith

end BksSkewNormality
