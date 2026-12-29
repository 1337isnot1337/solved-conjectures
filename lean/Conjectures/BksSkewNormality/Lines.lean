import Conjectures.BksSkewNormality.LinesCount
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Long rows and columns in the random shape

For each `k` the `k` longest rows of a large skew diagram and the first `k` rows of its random
shape have the same total size up to `o(n)`, in probability and uniformly over all diagrams with
`n` cells.  The same holds for columns.
-/

open scoped Classical
open Finset Filter

namespace BksSkewNormality

/-! ## The choice of the scale -/

theorem scale_sum (n r : ℕ) (J : ℕ) : ∀ d a, J = a + d →
    ∑ j ∈ (Ico a J).filter (fun j => n / 2 ^ j < r), n / 2 ^ j ≤ 2 * r := by
  have half : ∀ a, n / 2 ^ (a + 1) ≤ n / 2 ^ a / 2 := fun a => by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  have geo : ∀ d a, J = a + d → ∑ j ∈ Ico a J, n / 2 ^ j ≤ 2 * (n / 2 ^ a) := by
    intro d
    induction d with
    | zero => rintro a rfl; simp
    | succ d ih =>
      intro a h
      rw [sum_eq_sum_Ico_succ_bot (by omega)]
      have := ih (a + 1) (by omega); have := half a; omega
  intro d
  induction d with
  | zero => rintro a rfl; simp
  | succ d ih =>
    intro a h
    by_cases h1 : n / 2 ^ a < r
    · refine (sum_le_sum_of_subset (filter_subset _ _)).trans ((geo (d + 1) a h).trans ?_); omega
    · have : (Ico a J).filter (fun j => n / 2 ^ j < r) =
          (Ico (a + 1) J).filter fun j => n / 2 ^ j < r := by
        ext j; simp only [mem_filter, mem_Ico]
        constructor
        · rintro ⟨⟨h2, h3⟩, h4⟩
          have : j ≠ a := by rintro rfl; exact h1 h4
          exact ⟨⟨by omega, h3⟩, h4⟩
        · rintro ⟨⟨h2, h3⟩, h4⟩; exact ⟨⟨by omega, h3⟩, h4⟩
      rw [this]; exact ih (a + 1) (by omega)

/-- Among finitely many scales one makes the separation of the long rows cheap. -/
theorem scale {η β : ℝ} (hη : 0 < η) (hβ : 0 < β) : ∃ Rm N : ℕ, ∀ n, N ≤ n → ∀ (S : Finset ℕ)
    (r : ℕ → ℕ), ∑ i ∈ S, r i ≤ n → ∃ b : ℕ, 1 ≤ b ∧ (b : ℝ) ≤ β * n ∧ (n : ℝ) ≤ Rm * b ∧
      2 * b * (S.filter fun i => b < r i).card * Real.log (Real.exp 1 * n / b) ≤ η * n := by
  obtain ⟨j₀, hj₀⟩ := exists_nat_gt (1 / β)
  have hdiv := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨J, hJ⟩ := (hdiv.eventually_gt_atTop
    (4 / η + ∑ j ∈ range (j₀ + 1), 1 / ((j : ℝ) + 1))).exists
  -- the sum over the scales
  have hJ1 : j₀ + 1 ≤ J := by
    by_contra hc
    have h1 : ∑ j ∈ range J, 1 / ((j : ℝ) + 1) ≤ ∑ j ∈ range (j₀ + 1), 1 / ((j : ℝ) + 1) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity
    have : 0 < 4 / η := by positivity
    linarith
  have hsum : 4 / η < ∑ j ∈ Ico j₀ (J - 1), 1 / ((j : ℝ) + 2) := by
    have h1 : ∑ j ∈ range J, 1 / ((j : ℝ) + 1) = ∑ j ∈ range (j₀ + 1), 1 / ((j : ℝ) + 1) +
        ∑ j ∈ Ico (j₀ + 1) J, 1 / ((j : ℝ) + 1) := (sum_range_add_sum_Ico _ hJ1).symm
    have h2 : ∑ j ∈ Ico (j₀ + 1) J, 1 / ((j : ℝ) + 1) = ∑ j ∈ Ico j₀ (J - 1), 1 / ((j : ℝ) + 2) := by
      rw [show J = J - 1 + 1 by omega, ← sum_Ico_add' (fun j : ℕ => 1 / ((j : ℝ) + 1))]
      refine sum_congr (by simp) fun j _ => ?_
      push_cast; ring_nf
    rw [h1, h2] at hJ; linarith
  refine ⟨2 ^ (J + 1), 2 ^ J, fun n hn S r hr => ?_⟩
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hb : ∀ j ∈ Ico j₀ (J - 1), 1 ≤ n / 2 ^ j ∧ ((n / 2 ^ j : ℕ) : ℝ) ≤ β * n ∧
      n ≤ 2 ^ (j + 1) * (n / 2 ^ j) := by
    intro j hj
    obtain ⟨h1, h2⟩ := mem_Ico.1 hj
    have h3 : 2 ^ j ≤ n := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hn
    have h4 : 1 ≤ n / 2 ^ j := (Nat.one_le_div_iff (by positivity)).2 h3
    refine ⟨h4, ?_, ?_⟩
    · refine Nat.cast_div_le.trans ?_
      push_cast
      rw [div_le_iff₀ (by positivity)]
      have h5 : (1 : ℝ) ≤ β * 2 ^ j := by
        rw [div_lt_iff₀ hβ] at hj₀
        have h6 : (j₀ : ℝ) ≤ 2 ^ j := by
          exact_mod_cast h1.trans (Nat.lt_two_pow_self).le
        nlinarith
      nlinarith
    · have h5 := Nat.lt_div_mul_add (a := n) (show 0 < 2 ^ j by positivity)
      rw [pow_succ]; nlinarith
  by_contra hcon
  push Not at hcon
  have key : ∀ j ∈ Ico j₀ (J - 1), η * n / 2 * (1 / ((j : ℝ) + 2)) ≤
      ((n / 2 ^ j : ℕ) : ℝ) * (S.filter fun i => n / 2 ^ j < r i).card := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hb j hj
    have h1' : (0 : ℝ) < (n / 2 ^ j : ℕ) := by exact_mod_cast h1
    have h4 := hcon _ h1 h2 (by
      push_cast
      have h5 : (n : ℝ) ≤ 2 ^ (j + 1) * (n / 2 ^ j : ℕ) := by exact_mod_cast h3
      refine h5.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_) h1'.le)
      have := (mem_Ico.1 hj).2; omega)
    have h5 : Real.log (Real.exp 1 * n / (n / 2 ^ j : ℕ)) ≤ j + 2 := by
      have h6 : Real.exp 1 * n / (n / 2 ^ j : ℕ) ≤ Real.exp 1 * 2 ^ (j + 1) := by
        rw [div_le_iff₀ h1', mul_assoc]
        gcongr; exact_mod_cast h3
      refine (Real.log_le_log (by positivity) h6).trans ?_
      rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast; nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have h7 : 2 * ((n / 2 ^ j : ℕ) : ℝ) * (S.filter fun i => n / 2 ^ j < r i).card *
        Real.log (Real.exp 1 * n / (n / 2 ^ j : ℕ)) ≤
        2 * ((n / 2 ^ j : ℕ) : ℝ) * (S.filter fun i => n / 2 ^ j < r i).card * (j + 2) := by gcongr
    linarith
  have h1 := sum_le_sum key
  rw [← mul_sum] at h1
  have h2 : ∑ j ∈ Ico j₀ (J - 1), n / 2 ^ j * (S.filter fun i => n / 2 ^ j < r i).card ≤ 2 * n := by
    calc _ = ∑ j ∈ Ico j₀ (J - 1), ∑ i ∈ S, if n / 2 ^ j < r i then n / 2 ^ j else 0 := by
          refine sum_congr rfl fun j _ => ?_
          rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
      _ = ∑ i ∈ S, ∑ j ∈ (Ico j₀ (J - 1)).filter (fun j => n / 2 ^ j < r i), n / 2 ^ j := by
          rw [sum_comm]; exact sum_congr rfl fun i _ => (sum_filter _ _).symm
      _ ≤ ∑ i ∈ S, 2 * r i := sum_le_sum fun i _ => by
          rcases le_or_gt j₀ (J - 1) with h | h
          · exact scale_sum n (r i) (J - 1) (J - 1 - j₀) j₀ (by omega)
          · rw [Ico_eq_empty (by omega)]; simp
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ hr
  have h3 : ∑ j ∈ Ico j₀ (J - 1), ((n / 2 ^ j : ℕ) : ℝ) * (S.filter fun i => n / 2 ^ j < r i).card ≤
      2 * n := by exact_mod_cast h2
  have h4 := mul_lt_mul_of_pos_left hsum (show 0 < η * n / 2 by positivity)
  have h5 : η * n / 2 * (4 / η) = 2 * n := by field_simp; ring
  linarith

/-! ## The estimate at one scale -/

theorem lines_core {s : Diagram} (hs : skew s) {b k u : ℕ} {ε : ℝ} (hb : 1 ≤ b) (hbn : b ≤ s.card)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hu1 : 1 ≤ u) (hu : (k : ℝ) * (u - 1) ≤ ε / 2 * s.card) :
    (((tabs s).filter fun f => (rowTop s k : ℝ) + ε * s.card ≤ topSum (V f) k).card : ℝ) ≤
      nx s * (((Real.exp 1 * s.card / b) ^ (2 * b * (sel s b).card) *
        ((s.card : ℝ) + 1) ^ (2 * ((sel s b).card + 1)) *
          (((sel s b).card + s.card : ℝ) ^ (sel s b).card) ^ (sel s b).card) *
        ((Real.exp 1 ^ 2 * s.card * (2 * b : ℕ) / u ^ 2) ^ u +
          ((s.card : ℝ) + 1) ^ (2 * ((sel s b).card * k)) * Real.exp (-((ε / 2) ^ 2 / 4) * s.card))) := by
  obtain ⟨h1, h2, h3, v, h4, h5⟩ := separate hs b
  set X := sel s b
  set Y := s.filter fun p => p.1 ∉ X with hY
  have hn : Y.card + ∑ i ∈ X, rowSize s i = s.card := by
    rw [sum_rowSize, add_comm, card_filter_add_card_filter_not]
  have hYs : Y.card ≤ s.card := card_le_card (filter_subset _ _)
  have h6 := cost (X := X) (r := rowSize s) (u := v) hb hbn hn h1 h4
  have h7 := bad_count hs X (k := k) (u := u) hε hε1 hu (by omega)
  set P := pw s.card Y.card X (rowSize s) with hP
  have hn0 : (0 : ℝ) < s.card := by exact_mod_cast (show 0 < s.card by omega)
  have hP0 : 0 < P := by
    refine mul_pos ?_ (prod_pos fun i hi => ?_)
    · rcases Nat.eq_zero_or_pos Y.card with h | h
      · rw [h]; simp
      · positivity
    · have : (0 : ℝ) < rowSize s i := by exact_mod_cast (show 0 < rowSize s i by have := h1 i hi; omega)
      positivity
  -- the restriction
  have h8 : (((LX Y).filter fun L => u ≤ rowSize (shp (rows L)) 0).card : ℝ) ≤
      (Real.exp 1 ^ 2 * s.card * (2 * b : ℕ) / u ^ 2) ^ u * nx Y := by
    have e : ((LX Y).filter fun L => u ≤ rowSize (shp (rows L)) 0).card =
        ((tabs Y).filter fun f => u ≤ rowSize (V f) 0).card := by
      rw [card_filter, card_filter, sum_LX]
    rw [e]
    by_cases huY : u ≤ Y.card
    · refine (first_row h2 huY h3).trans ?_
      gcongr
      refine (choose_bound hu1 (2 * b)).trans ?_
      gcongr
    · rw [filter_eq_empty_iff.2 fun f _ => ?_]
      · simp only [card_empty, Nat.cast_zero]; positivity
      · have : rowSize (V f) 0 ≤ (V f).card := card_le_card (filter_subset _ _)
        rw [V_card] at this; omega
  -- the cost
  have h9 : (nx Y : ℝ) ≤ nx s * (P * ((Real.exp 1 * s.card / b) ^ (2 * b * X.card) *
      ((s.card : ℝ) + 1) ^ (2 * (X.card + 1)) * (((X.card + s.card : ℝ) ^ X.card) ^ X.card))) := by
    have e1 : ((Y.card + ∑ i ∈ X, v i).factorial : ℝ) * nx Y ≤ nx s * (Y.card.factorial *
        ∏ i ∈ X, ((v i).factorial * ((X.card : ℝ) + s.card) ^ X.card)) := by exact_mod_cast h5
    rw [prod_mul_distrib, prod_const] at e1
    have e2 : (0 : ℝ) < (Y.card + ∑ i ∈ X, v i).factorial := by positivity
    refine le_of_mul_le_mul_left (e1.trans ?_) e2
    calc _ = nx s * (((X.card : ℝ) + s.card) ^ X.card) ^ X.card *
          (Y.card.factorial * ∏ i ∈ X, ((v i).factorial : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by ring
  set Q := (Real.exp 1 ^ 2 * s.card * (2 * b : ℕ) / u ^ 2) ^ u +
    ((s.card : ℝ) + 1) ^ (2 * (X.card * k)) * Real.exp (-((ε / 2) ^ 2 / 4) * s.card) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine le_of_mul_le_mul_right ?_ hP0
  calc _ ≤ _ := h7
    _ ≤ Q * nx Y := by rw [hQ, add_mul]; gcongr
    _ ≤ Q * _ := mul_le_mul_of_nonneg_left h9 hQ0
    _ = _ := by ring

theorem sel_subset (s : Diagram) (b : ℕ) :
    sel s b ⊆ (s.image Prod.fst).filter fun i => b < rowSize s i := fun i hi => by
  obtain ⟨h1, i₀, h2, _⟩ := mem_filter.1 hi
  exact mem_filter.2 ⟨h1, h2 i (by omega) (by omega)⟩

theorem sum_rows (s : Diagram) : ∑ i ∈ s.image Prod.fst, rowSize s i = s.card := by
  rw [sum_rowSize, filter_true_of_mem fun p hp => mem_image_of_mem _ hp]

theorem combine {a₁ a₂ a₃ T e₁ e₂ M : ℝ} {p q r : ℕ} (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂) (h₃ : 0 ≤ a₃)
    (H₁ : a₁ ≤ e₁) (H₂ : a₂ ≤ M ^ p) (H₃ : a₃ ≤ M ^ q) (H₄ : T ≤ 2 * (M ^ r * e₂)) (he : 0 ≤ e₂)
    (hM : 1 ≤ M) : a₁ * a₂ * a₃ * T ≤ 2 * M ^ (q + p + r) * (e₁ * e₂) := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have he1 := h₁.trans H₁
  calc _ ≤ a₁ * a₂ * a₃ * (2 * (M ^ r * e₂)) := mul_le_mul_of_nonneg_left H₄ (by positivity)
    _ ≤ e₁ * M ^ p * M ^ q * (2 * (M ^ r * e₂)) := by gcongr
    _ = _ := by rw [pow_add, pow_add]; ring

theorem final_eq (R c : ℝ) (n D : ℕ) : 2 * ((R + 1) * ((n : ℝ) + 1)) ^ D *
    (Real.exp (c / 2 * n) * Real.exp (-c * n)) =
      2 * (R + 1) ^ D * Real.exp (c / 2) *
        (((n + 1 : ℕ) : ℝ) ^ D * Real.exp (-(c / 2) * (n + 1 : ℕ))) := by
  have h : Real.exp (c / 2) * Real.exp (-(c / 2) * (n + 1 : ℕ)) =
      Real.exp (c / 2 * n) * Real.exp (-c * n) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  rw [← h, mul_pow]; push_cast; ring

theorem tail_base {n k ε : ℝ} {b u : ℕ} (hn : 0 < n) (hk : 0 < k) (hε : 0 < ε)
    (hu : ε * n / (2 * k) ≤ u) (h : (b : ℝ) ≤ ε ^ 2 / (8 * k ^ 2 * Real.exp 1 ^ 3) * n) :
    (Real.exp 1 ^ 2 * n * (2 * b : ℕ) / u ^ 2) ^ u ≤ Real.exp (-(ε * n / (2 * k))) := by
  have h0 : 0 < ε * n / (2 * k) := by positivity
  have hu0 : (0 : ℝ) < u := h0.trans_le hu
  have h1 : Real.exp 1 ^ 2 * n * (2 * b : ℕ) / u ^ 2 ≤ Real.exp (-1) := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : (ε * n / (2 * k)) ^ 2 ≤ (u : ℝ) ^ 2 := by gcongr
    calc _ ≤ Real.exp 1 ^ 2 * n * (2 * (ε ^ 2 / (8 * k ^ 2 * Real.exp 1 ^ 3) * n)) := by
          push_cast; gcongr
      _ = Real.exp (-1) * (ε * n / (2 * k)) ^ 2 := by
          rw [Real.exp_neg]
          generalize Real.exp 1 = e at *
          by_cases he : e = 0
          · simp [he]
          · field_simp; ring
      _ ≤ _ := by gcongr
  calc _ ≤ Real.exp (-1) ^ u := by gcongr
    _ = Real.exp (-u) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

set_option maxHeartbeats 800000 in
-- the estimate combines many positivity side goals
/-- The first `k` rows of the random shape exceed the `k` longest rows of the diagram by `o(n)`. -/
theorem lines_rows (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ s : Diagram, skew s → N ≤ s.card →
    (((tabs s).filter fun f => (rowTop s k : ℝ) + ε * s.card ≤ topSum (V f) k).card : ℝ) ≤
      ε * (tabs s).card := by
  wlog hε1 : ε ≤ 1 generalizing ε with H
  · obtain ⟨N, hN⟩ := H one_pos le_rfl
    refine ⟨N, fun s hs hn => le_trans ?_ ((hN s hs hn).trans ?_)⟩
    · refine Nat.cast_le.2 (card_le_card fun f hf => ?_)
      obtain ⟨h1, h2⟩ := mem_filter.1 hf
      refine mem_filter.2 ⟨h1, le_trans ?_ h2⟩
      gcongr; linarith
    · gcongr; linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, fun s _ hn => ?_⟩
    have hn' : (0 : ℝ) < s.card := by exact_mod_cast hn
    rw [filter_eq_empty_iff.2 fun f _ => ?_]
    · simp only [card_empty, Nat.cast_zero]; positivity
    · simp only [topSum, range_zero, sum_empty, Nat.cast_zero, not_le]; positivity
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set c := min (ε / (2 * k)) ((ε / 2) ^ 2 / 4) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  set β := min 1 (ε ^ 2 / (8 * k ^ 2 * Real.exp 1 ^ 3)) with hβ
  have hβ0 : 0 < β := lt_min one_pos (by positivity)
  obtain ⟨Rm, N₀, hscale⟩ := scale (half_pos hc0) hβ0
  set D := Rm * Rm + 2 * (Rm + 1) + 2 * (Rm * k) with hD
  -- the final error tends to zero
  have hlim : Tendsto (fun n : ℕ => 2 * ((Rm : ℝ) + 1) ^ D * Real.exp (c / 2) *
      (((n + 1 : ℕ) : ℝ) ^ D * Real.exp (-(c / 2) * (n + 1 : ℕ)))) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ D * Real.exp (-(c / 2) * x)) atTop (nhds 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero D (c / 2) (half_pos hc0)
    have h2 := (h1.comp (tendsto_natCast_atTop_atTop (R := ℝ))).comp (tendsto_add_atTop_nat 1)
    simpa using h2.const_mul (2 * ((Rm : ℝ) + 1) ^ D * Real.exp (c / 2))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max (max N₀ N₁) 1, fun s hs hn => ?_⟩
  obtain ⟨b, hb1, hb2, hb3, hb4⟩ := hscale s.card (by omega) (s.image Prod.fst) (rowSize s)
    (sum_rows s).le
  have hn0 : (0 : ℝ) < s.card := by exact_mod_cast (show 0 < s.card by omega)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
  have hbn : (b : ℝ) ≤ s.card := hb2.trans (by nlinarith [min_le_left 1 (ε ^ 2 / (8 * k ^ 2 * Real.exp 1 ^ 3))])
  set R := (sel s b).card with hR
  have hRle : R ≤ ((s.image Prod.fst).filter fun i => b < rowSize s i).card :=
    card_le_card (sel_subset s b)
  have hRm : R ≤ Rm := by
    have h1 : R * b ≤ s.card := by
      calc R * b ≤ ∑ i ∈ sel s b, rowSize s i := by
            rw [hR, ← smul_eq_mul, ← sum_const]
            exact sum_le_sum fun i hi => (mem_filter.1 (sel_subset s b hi)).2.le
        _ ≤ _ := by rw [sum_rowSize]; exact card_le_card (filter_subset _ _)
    have h2 : (R : ℝ) * b ≤ Rm * b := le_trans (by exact_mod_cast h1) hb3
    exact_mod_cast le_of_mul_le_mul_right h2 hb0
  set u := ⌈ε * s.card / (2 * k)⌉₊ with hu
  have hu0 : 0 < ε * s.card / (2 * k) := by positivity
  have hu1 : 1 ≤ u := Nat.ceil_pos.2 hu0
  have hu2 : ε * s.card / (2 * k) ≤ u := Nat.le_ceil _
  have hu3 : (k : ℝ) * (u - 1) ≤ ε / 2 * s.card := by
    have := Nat.ceil_lt_add_one hu0.le
    have h1 : (u : ℝ) - 1 ≤ ε * s.card / (2 * k) := by linarith
    calc _ ≤ (k : ℝ) * (ε * s.card / (2 * k)) := by gcongr
      _ = _ := by field_simp
  have core := lines_core hs hb1 (by exact_mod_cast hbn) hε.le hε1 hu1 hu3
  rw [← hR] at core
  refine core.trans ?_
  rw [mul_comm ε]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  -- the four factors
  set M : ℝ := (Rm + 1) * (s.card + 1) with hM
  have hM1 : 1 ≤ M := by
    rw [hM]; nlinarith [(Nat.cast_nonneg Rm : (0 : ℝ) ≤ Rm), hn0]
  have f1 : (Real.exp 1 * s.card / b) ^ (2 * b * R) ≤ Real.exp (c / 2 * s.card) := by
    have h0 : 0 < Real.exp 1 * s.card / b := by positivity
    rw [show (Real.exp 1 * s.card / b) ^ (2 * b * R) = Real.exp ((2 * b * R : ℕ) *
      Real.log (Real.exp 1 * s.card / b)) by rw [Real.exp_nat_mul, Real.exp_log h0]]
    refine Real.exp_le_exp.2 (le_trans ?_ hb4)
    have hl : 0 ≤ Real.log (Real.exp 1 * s.card / b) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ hb0]; nlinarith [Real.add_one_le_exp (1 : ℝ)]
    push_cast; gcongr
  have f2 : ((s.card : ℝ) + 1) ^ (2 * (R + 1)) ≤ M ^ (2 * (Rm + 1)) :=
    calc _ ≤ M ^ (2 * (R + 1)) := by
          gcongr; rw [hM]; nlinarith [(Nat.cast_nonneg Rm : (0 : ℝ) ≤ Rm), hn0]
      _ ≤ _ := pow_le_pow_right₀ hM1 (by omega)
  have f3 : (((R : ℝ) + s.card) ^ R) ^ R ≤ M ^ (Rm * Rm) := by
    rw [← pow_mul]
    calc _ ≤ M ^ (R * R) := by
          gcongr
          have : (R : ℝ) ≤ Rm := by exact_mod_cast hRm
          rw [hM]; nlinarith [(Nat.cast_nonneg Rm : (0 : ℝ) ≤ Rm), hn0]
      _ ≤ _ := pow_le_pow_right₀ hM1 (Nat.mul_le_mul hRm hRm)
  have f4 : (Real.exp 1 ^ 2 * s.card * (2 * b : ℕ) / u ^ 2) ^ u ≤ Real.exp (-c * s.card) := by
    refine (tail_base hn0 hk' hε hu2 (hb2.trans (by gcongr; exact min_le_right _ _))).trans ?_
    refine Real.exp_le_exp.2 ?_
    have h2 : c * s.card ≤ ε / (2 * k) * s.card := by gcongr; exact min_le_left _ _
    have h3 : ε / (2 * k) * s.card = ε * s.card / (2 * k) := by ring
    linarith
  have f5 : ((s.card : ℝ) + 1) ^ (2 * (R * k)) * Real.exp (-((ε / 2) ^ 2 / 4) * s.card) ≤
      M ^ (2 * (Rm * k)) * Real.exp (-c * s.card) := by
    have h1 : ((s.card : ℝ) + 1) ^ (2 * (R * k)) ≤ M ^ (2 * (Rm * k)) :=
      calc _ ≤ M ^ (2 * (R * k)) := by
            gcongr; rw [hM]; nlinarith [(Nat.cast_nonneg Rm : (0 : ℝ) ≤ Rm), hn0]
        _ ≤ _ := pow_le_pow_right₀ hM1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hRm))
    have h2 : c ≤ (ε / 2) ^ 2 / 4 := min_le_right _ _
    gcongr
  have f6 : (Real.exp 1 ^ 2 * s.card * (2 * b : ℕ) / u ^ 2) ^ u +
      ((s.card : ℝ) + 1) ^ (2 * (R * k)) * Real.exp (-((ε / 2) ^ 2 / 4) * s.card) ≤
      2 * (M ^ (2 * (Rm * k)) * Real.exp (-c * s.card)) := by
    have h1 : 1 ≤ M ^ (2 * (Rm * k)) := one_le_pow₀ hM1
    have h2 := Real.exp_pos (-c * s.card)
    nlinarith
  refine (combine (by positivity) (by positivity) (by positivity) f1 f2 f3 f6
    (Real.exp_pos _).le hM1).trans ?_
  rw [← hD, hM, final_eq]
  exact (hN₁ s.card (by omega)).le

/-- The analogous statement for columns, with the transposed random shape. -/
theorem lines_cols (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ s : Diagram, skew s → N ≤ s.card →
    (((tabs s).filter fun f => (rowTop (tr s) k : ℝ) + ε * s.card ≤ topSum (tr (V f)) k).card : ℝ) ≤
      ε * (tabs s).card := by
  obtain ⟨N, hN⟩ := lines_rows k hε
  refine ⟨N, fun s hs hn => ?_⟩
  have h1 := hN (tr s) hs.tr (by rwa [card_tr])
  rw [card_tabs_tr, card_tr] at h1
  refine le_trans (le_of_eq ?_) h1
  have := sum_V_tr hs fun ν => if (rowTop (tr s) k : ℝ) + ε * s.card ≤ topSum ν k then 1 else 0
  rw [← card_filter, ← card_filter] at this
  rw [this]

theorem colTop_le {s : Diagram} (hs : skew s) (k : ℕ) {f : Filling s} (hf : f ∈ tabs s) :
    rowTop (tr s) k ≤ topSum (tr (V f)) k := by
  have h1 := sum_V_tr hs fun ν => if rowTop (tr s) k ≤ topSum ν k then 0 else 1
  rw [sum_eq_zero fun f _ => ite_eq_left (rowTop_le f k)] at h1
  have h2 := (sum_eq_zero_iff.1 h1.symm) f hf
  by_contra hc
  rw [ite_eq_right hc] at h2; exact one_ne_zero h2

end BksSkewNormality
