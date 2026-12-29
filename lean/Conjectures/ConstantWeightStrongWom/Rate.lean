import Conjectures.ConstantWeightStrongWom.Code
import Conjectures.NemethSeberryShuBinomialMode
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The number of message bits

`messageBits n S W` is compared with `S H₂(W/S)`.  In this file `Real.binEntropy` is the entropy in
nats, and `H₂` is its quotient by `log 2`.
-/

namespace ConstantWeightStrongWom

open Real Filter Topology

/-- The binary entropy function in bits. -/
noncomputable def H₂ (p : ℝ) : ℝ := binEntropy p / log 2

lemma H₂_eq (p : ℝ) : H₂ p = -(p * logb 2 p) - (1 - p) * logb 2 (1 - p) := by
  rw [H₂, binEntropy, logb, logb, log_inv, log_inv]; ring

lemma continuous_H₂ : Continuous H₂ := binEntropy_continuous.div_const _

/-! ### Binomial coefficients -/

lemma mul_binEntropy_div {s x : ℝ} (hs : 0 < s) (h0 : 0 ≤ x) (h1 : x ≤ s) :
    s * binEntropy (x / s) = s * log s - x * log x - (s - x) * log (s - x) := by
  rw [binEntropy, one_sub_div hs.ne', log_inv, log_inv]
  rcases h0.eq_or_lt with rfl | h0
  · rw [sub_zero, div_self hs.ne']; simp
  rcases h1.eq_or_lt with rfl | h1
  · rw [sub_self, div_self hs.ne']; simp
  rw [log_div h0.ne' hs.ne', log_div (by linarith) hs.ne']
  field_simp; ring

lemma choose_log_lower {s w : ℕ} (hs : 0 < s) (hw : w ≤ s) :
    s * binEntropy (w / s) - log (s + 1) ≤ log (s.choose w) := by
  have h := NemethSeberryShu.binomial_mode_mass_lower_bound s w hw
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hC : (0 : ℝ) < s.choose w := by exact_mod_cast Nat.choose_pos hw
  have hp : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) ^ k := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
  have h1 : (s : ℝ) ^ s ≤ (s + 1) * (s.choose w * (w : ℝ) ^ w * ((s - w : ℕ) : ℝ) ^ (s - w)) := by
    exact_mod_cast h
  have h2 := log_le_log (hp s) h1
  rw [log_mul (by positivity) (mul_pos (mul_pos hC (hp w)) (hp _)).ne',
    log_mul (mul_pos hC (hp w)).ne' (hp _).ne', log_mul hC.ne' (hp w).ne', log_pow, log_pow,
    log_pow, Nat.cast_sub hw] at h2
  rw [mul_binEntropy_div hs' (by positivity) (by exact_mod_cast hw)]
  linarith

lemma choose_log_upper {s w : ℕ} (hs : 0 < s) (hw : w ≤ s) :
    log (s.choose w) ≤ s * binEntropy (w / s) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hC : (0 : ℝ) < s.choose w := by exact_mod_cast Nat.choose_pos hw
  have hp : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) ^ k := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
  have h : w ^ w * (s - w) ^ (s - w) * s.choose w ≤ s ^ s := by
    have h1 := add_pow w (s - w) s
    rw [Nat.add_sub_cancel' hw] at h1
    rw [h1]
    exact Finset.single_le_sum (f := fun m => w ^ m * (s - w) ^ (s - m) * s.choose m)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  have h1 : (w : ℝ) ^ w * ((s - w : ℕ) : ℝ) ^ (s - w) * s.choose w ≤ (s : ℝ) ^ s := by
    exact_mod_cast h
  have h2 := log_le_log (mul_pos (mul_pos (hp w) (hp _)) hC) h1
  rw [log_mul (mul_pos (hp w) (hp _)).ne' hC.ne', log_mul (hp w).ne' (hp _).ne', log_pow, log_pow,
    log_pow, Nat.cast_sub hw] at h2
  rw [mul_binEntropy_div hs' (by positivity) (by exact_mod_cast hw)]
  linarith

lemma choose_shift {u s w b : ℕ} (hw : w ≤ u) (hus : u ≤ s) (hs : s ≤ b) :
    s.choose w ≤ (b + 1) ^ (s - u) * u.choose w := by
  induction s, hus using Nat.le_induction with
  | base => simp
  | succ s hus ih =>
    have h1 : (s + 1).choose w ≤ (s + 1) * s.choose w := by
      have h2 := Nat.choose_mul_succ_eq s w
      have h3 : 1 ≤ s + 1 - w := by omega
      nlinarith [Nat.zero_le ((s + 1).choose w)]
    calc (s + 1).choose w ≤ (s + 1) * s.choose w := h1
      _ ≤ (b + 1) * ((b + 1) ^ (s - u) * u.choose w) :=
        Nat.mul_le_mul (by omega) (ih (by omega))
      _ = (b + 1) ^ (s + 1 - u) * u.choose w := by
        rw [Nat.sub_add_comm hus, pow_succ]; ring

/-! ### Continuity of the entropy at scale `1 / s` -/

lemma mul_log_sub_le {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (has : a ≤ s) (hab : |a - b| ≤ 1) :
    a * log a - b * log b ≤ 1 + log (s + 1) := by
  have hl : 0 ≤ log (s + 1) := log_nonneg (by linarith)
  obtain ⟨h1, h2⟩ := abs_le.1 hab
  rcases le_total b a with h | h
  · rcases hb.eq_or_lt with rfl | hb
    · have := mul_log_nonpos ha (by linarith : a ≤ 1)
      linarith
    have ha' : 0 < a := by linarith
    have h3 := log_le_sub_one_of_pos (div_pos ha' hb)
    rw [log_div ha'.ne' hb.ne'] at h3
    have h4 : b * (log a - log b) ≤ a - b := by
      calc b * (log a - log b) ≤ b * (a / b - 1) := mul_le_mul_of_nonneg_left h3 hb.le
        _ = a - b := by field_simp
    have h5 : (a - b) * log a ≤ (a - b) * log (s + 1) :=
      mul_le_mul_of_nonneg_left (log_le_log ha' (by linarith)) (by linarith)
    have h6 : (a - b) * log (s + 1) ≤ 1 * log (s + 1) := mul_le_mul_of_nonneg_right h2 hl
    linarith
  · have h3 : a * log a ≤ a * log b := by
      rcases ha.eq_or_lt with rfl | ha
      · simp
      · exact mul_le_mul_of_nonneg_left (log_le_log ha h) ha.le
    rcases hb.eq_or_lt with rfl | hb
    · simp at h3 ⊢; linarith
    rcases le_total 1 b with h4 | h4
    · have := mul_nonneg (sub_nonneg.2 h) (log_nonneg h4)
      linarith
    · have h5 := log_le_sub_one_of_pos (inv_pos.2 hb)
      rw [log_inv] at h5
      have h6 : b * (-log b) ≤ b * (b⁻¹ - 1) := mul_le_mul_of_nonneg_left h5 hb.le
      rw [mul_sub, mul_inv_cancel₀ hb.ne'] at h6
      have h7 : a * log b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (log_nonpos hb.le h4)
      linarith

lemma entropy_round {s w : ℕ} {q : ℝ} (hs : 0 < s) (hw : w ≤ s) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (h : |(w : ℝ) - q * s| ≤ 1) :
    s * binEntropy q - 2 * (1 + log (s + 1)) ≤ s * binEntropy (w / s) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hw' : (w : ℝ) ≤ s := by exact_mod_cast hw
  have hx0 : 0 ≤ q * s := by positivity
  have hx1 : q * s ≤ s := by nlinarith
  have e : q = q * s / s := by field_simp
  have h2 := mul_log_sub_le (Nat.cast_nonneg w) hx0 hw' h
  have h3 := mul_log_sub_le (a := s - w) (b := s - q * s) (s := s) (by linarith) (by linarith)
    (by have : (0 : ℝ) ≤ w := Nat.cast_nonneg w
        linarith) (by rw [abs_sub_comm]; convert h using 2; ring)
  rw [mul_binEntropy_div hs' (Nat.cast_nonneg w) hw']
  conv_lhs => rw [e, mul_binEntropy_div hs' hx0 hx1]
  linarith

/-! ### Rate loss in one block -/

/-- An upper bound for the loss in a single block, in nats. -/
noncomputable def loss (n S W : ℕ) : ℝ :=
  2 * (1 + log (blockLen n + 1)) + log (blockLen n + 1) + 2 * S / W * log (blockLen n + 1) +
    log (8 * blockLen n)

lemma loss_nonneg (n S W : ℕ) : 0 ≤ loss n S W := by
  have h : (1 : ℝ) ≤ blockLen n := by exact_mod_cast blockLen_pos n
  have h1 : 0 ≤ log ((blockLen n : ℝ) + 1) := log_nonneg (by linarith)
  have h2 : 0 ≤ log (8 * (blockLen n : ℝ)) := log_nonneg (by linarith)
  unfold loss; positivity

variable {n S W : ℕ}

lemma ratio_mem (hWS : W ≤ S) : 0 ≤ (W : ℝ) / S ∧ (W : ℝ) / S ≤ 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hWS) (by positivity)⟩

lemma bits_lower (hW : 0 < W) (hWS : W ≤ S) {b s w : ℕ} (hb : b ≤ blockLen n) (hs : s ≤ b)
    (h : allowed S W s w = true) :
    s * binEntropy (W / S) - loss n S W ≤ bits n S W b w * log 2 := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hS : 0 < S := by omega
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · have := loss_nonneg n S W
    have : 0 ≤ (bits n S W b w : ℝ) * log 2 := by positivity
    simp; linarith
  obtain ⟨hu, hua, hwu⟩ := leastState_spec hWS hs h
  unfold bits
  set u := leastState S W b w
  have hN : 2 ^ u ≤ n + 2 :=
    (Nat.pow_le_pow_right (by norm_num) (hu.trans (hs.trans hb))).trans (two_pow_blockLen n)
  rw [labelBits_eq hN]
  set j := Nat.log 2 (u.choose w / (4 * blockLen n))
  have hL := blockLen_pos n
  have hLr : (1 : ℝ) ≤ blockLen n := by exact_mod_cast hL
  have h1 : u.choose w < 2 ^ (j + 1) * (4 * blockLen n) :=
    (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hCu : (0 : ℝ) < u.choose w := by exact_mod_cast Nat.choose_pos hwu
  have hCs : (0 : ℝ) < s.choose w := by exact_mod_cast Nat.choose_pos (hwu.trans hu)
  have h2 : log (u.choose w) ≤ j * log 2 + log (8 * blockLen n) := by
    have : (u.choose w : ℝ) ≤ 2 ^ j * (8 * blockLen n) := by
      have : (u.choose w : ℝ) < 2 ^ (j + 1) * (4 * blockLen n) := by exact_mod_cast h1
      rw [pow_succ] at this; linarith
    have := log_le_log hCu this
    rwa [log_mul (by positivity) (by positivity), log_pow] at this
  have h3 : log (s.choose w) ≤ (s - u : ℕ) * log (blockLen n + 1) + log (u.choose w) := by
    have : (s.choose w : ℝ) ≤ ((blockLen n : ℝ) + 1) ^ (s - u) * u.choose w := by
      exact_mod_cast choose_shift hwu hu (hs.trans hb)
    have := log_le_log hCs this
    rwa [log_mul (by positivity) (by positivity), log_pow] at this
  have hlL : 0 ≤ log ((blockLen n : ℝ) + 1) := log_nonneg (by linarith)
  have hlog : log ((s : ℝ) + 1) ≤ log (blockLen n + 1) := by
    apply log_le_log (by positivity)
    have : (s : ℝ) ≤ blockLen n := by exact_mod_cast hs.trans hb
    linarith
  rw [allowed_iff] at h hua
  have h4 : ((s - u : ℕ) : ℝ) ≤ 2 * S / W := by
    rw [le_div_iff₀ hWr, Nat.cast_sub hu]
    have h5 : (W : ℝ) * s < w * S + S := by exact_mod_cast h.2
    have h6 : (w : ℝ) * S < W * u + S := by exact_mod_cast hua.1
    linarith
  have h5 := mul_le_mul_of_nonneg_right h4 hlL
  have h6 := choose_log_lower hs0 (hwu.trans hu)
  have h7 := entropy_round (q := W / S) hs0 (hwu.trans hu) (ratio_mem hWS).1 (ratio_mem hWS).2 (by
    have e : (w : ℝ) - W / S * s = (w * S - W * s) / S := by field_simp
    rw [e, abs_div, abs_of_pos hSr, div_le_one hSr, abs_le]
    have h5 : (W : ℝ) * s < w * S + S := by exact_mod_cast h.2
    have h6 : (w : ℝ) * S < W * s + S := by exact_mod_cast h.1
    constructor <;> linarith)
  unfold loss
  linarith

lemma minList_eq (big : ℕ) (l : List ℕ) : minList big l = big ∨ minList big l ∈ l := by
  unfold minList
  induction l generalizing big with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons]
    rcases ih (min big x) with h | h
    · rw [h]
      rcases le_total big x with h1 | h1
      · left; exact min_eq_left h1
      · right; rw [min_eq_right h1]; simp
    · right; simp [h]

lemma entropy_le_bits {t : ℕ} (ht : t ≤ n) : t * binEntropy ((W : ℝ) / S) ≤ n * log 2 := by
  have h1 : t * binEntropy ((W : ℝ) / S) ≤ t * log 2 :=
    mul_le_mul_of_nonneg_left binEntropy_le_log_two (by positivity)
  have h2 : (t : ℝ) ≤ n := by exact_mod_cast ht
  have : 0 < log 2 := log_pos (by norm_num)
  exact h1.trans (by gcongr)

lemma cost_lower (hW : 0 < W) (hWS : W ≤ S) {b s : ℕ} (hb : b ≤ blockLen n) (hbn : b ≤ n)
    (hs : s ≤ b) : s * binEntropy (W / S) - loss n S W ≤ cost n S W b s * log 2 := by
  unfold cost
  rcases minList_eq n (((List.range (b + 1)).filter fun w => allowed S W s w).map
    fun w => bits n S W b w) with h | h
  · rw [h]
    have := loss_nonneg n S W
    have := entropy_le_bits (S := S) (W := W) (hs.trans hbn)
    linarith
  · obtain ⟨w, hw, e⟩ := List.mem_map.1 h
    rw [← e]
    exact bits_lower hW hWS hb hs (List.mem_filter.1 hw).2

lemma row_lower (hW : 0 < W) (hWS : W ≤ S) (hSn : S ≤ n) (i : ℕ) {t : ℕ} (ht : t ≤ S) :
    t * binEntropy (W / S) - i * loss n S W ≤ (row n S W i).getD t 0 * log 2 := by
  have hl := loss_nonneg n S W
  induction i generalizing t with
  | zero =>
    rw [row, getD_map_range _ (by omega)]
    by_cases h : t = 0
    · simp [h]
    · simpa [h] using entropy_le_bits (S := S) (W := W) (ht.trans hSn)
  | succ i ih =>
    rw [row, getD_map_range _ (by omega)]
    rcases minList_eq n (((List.range (t + 1)).filter fun s => decide (s ≤ blockSize n i)).map
      fun s => (row n S W i).getD (t - s) 0 + cost n S W (blockSize n i) s) with h | h
    · rw [h]
      have := entropy_le_bits (S := S) (W := W) (ht.trans hSn)
      have : 0 ≤ ((i + 1 : ℕ) : ℝ) * loss n S W := by positivity
      linarith
    · obtain ⟨s, hs, e⟩ := List.mem_map.1 h
      rw [← e]
      rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hs
      have h1 := ih (t := t - s) (by omega)
      have h2 := cost_lower (n := n) hW hWS (blockSize_le n i)
        ((min_le_right _ _).trans (Nat.sub_le _ _)) hs.2
      rw [Nat.cast_sub (by omega)] at h1
      push_cast
      linarith

/-- Lower bound for the number of message bits, for all parameters. -/
theorem messageBits_lower (hWS : W ≤ S) (hSn : S ≤ n) :
    S * binEntropy (W / S) - numBlocks n * loss n S W ≤ messageBits n S W * log 2 := by
  have hl := loss_nonneg n S W
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have h0 : 0 ≤ (numBlocks n : ℝ) * loss n S W := by positivity
  have h1 : 0 ≤ (messageBits n S W : ℝ) * log 2 := by positivity
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · simp only [Nat.cast_zero, zero_div, binEntropy_zero, mul_zero]; linarith
  rcases hWS.eq_or_lt with rfl | hlt
  · rw [div_self (by positivity), binEntropy_one, mul_zero]; linarith
  · have h := row_lower hW hWS hSn (numBlocks n) le_rfl
    have e : messageBits n S W = (row n S W (numBlocks n)).getD S 0 := by
      simp [messageBits, hW.ne', hlt.ne]
    rwa [e]

/-- There is one message when `W = 0` or `W = S`. -/
theorem messageBits_endpoints (h : W = 0 ∨ W = S) : messageBits n S W = 0 := by
  rcases h with h | h <;> simp [messageBits, h]

/-! ### Asymptotics -/

/-- The error term, uniformly for all weights with `W ≥ δ S`. -/
theorem messageBits_asymptotic {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n S W : ℕ, 4 ≤ n → W ≤ S → S ≤ n → δ * S ≤ W →
      S * H₂ (W / S) - C * (n * logb 2 (logb 2 n) / logb 2 n) ≤ messageBits n S W := by
  refine ⟨8 * (9 + 2 / δ), by positivity, fun n S W hn hWS hSn hδW => ?_⟩
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set x := logb 2 n with hx
  have hx2 : 2 ≤ x := by
    rw [hx, le_logb_iff_rpow_le (by norm_num) hn0]; norm_num; linarith
  have hL2 : 2 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by omega)
  have hL : blockLen n = Nat.log 2 n := max_eq_right (by omega)
  have hLx : (blockLen n : ℝ) ≤ x := by
    rw [hL, hx, le_logb_iff_rpow_le (by norm_num) hn0, rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hxL : x / 2 ≤ blockLen n := by
    have : x < blockLen n + 1 := by
      rw [hL, hx, logb_lt_iff_lt_rpow (by norm_num) hn0]
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
      calc (n : ℝ) < ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) := by exact_mod_cast this
        _ = (2 : ℝ) ^ ((Nat.log 2 n : ℝ) + 1) := by
          rw [← Nat.cast_add_one, rpow_natCast]; push_cast; rfl
    linarith
  have hLr : (2 : ℝ) ≤ blockLen n := by rw [hL]; exact_mod_cast hL2
  set l := log ((blockLen n : ℝ) + 1) with hl
  have hl1 : 1 ≤ l := by
    rw [hl, le_log_iff_exp_le (by linarith)]
    have := exp_one_lt_d9
    linarith
  have hlx : l ≤ 2 * log x := by
    have : 2 * log x = log (x ^ 2) := by rw [log_pow]; norm_num
    rw [this]
    exact log_le_log (by linarith) (by nlinarith)
  have hlogx : 0 ≤ log x := log_nonneg (by linarith)
  have hloss : loss n S W ≤ (9 + 2 / δ) * l := by
    have h1 : log (8 * (blockLen n : ℝ)) ≤ 3 + l := by
      rw [log_mul (by norm_num) (by linarith)]
      have h2 : log (8 : ℝ) ≤ 3 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
        have := log_two_lt_d9
        push_cast; linarith
      have := log_le_log (by linarith : (0 : ℝ) < blockLen n)
        (by linarith : (blockLen n : ℝ) ≤ blockLen n + 1)
      linarith
    have h2 : 2 * (S : ℝ) / W ≤ 2 / δ := by
      rcases Nat.eq_zero_or_pos W with rfl | hW
      · simp; positivity
      · have : (0 : ℝ) < W := by exact_mod_cast hW
        rw [div_le_div_iff₀ this hδ]; nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ l)
    unfold loss
    rw [← hl]
    linarith
  have hblocks : (numBlocks n : ℝ) ≤ 4 * n / x := by
    have h1 : ((n / blockLen n : ℕ) : ℝ) ≤ n / blockLen n := Nat.cast_div_le
    have h2 : (1 : ℝ) ≤ n / blockLen n := by
      rw [le_div_iff₀ (by linarith), one_mul, hL]
      exact_mod_cast Nat.log_le_self _ _
    have h3 : (n : ℝ) / blockLen n ≤ n / (x / 2) := by gcongr
    have h4 : (n : ℝ) / (x / 2) = 2 * n / x := by field_simp
    have h5 : 2 * (2 * (n : ℝ) / x) = 4 * n / x := by ring
    rw [numBlocks]; push_cast; linarith
  have hmain := messageBits_lower hWS hSn
  have h1 : (numBlocks n : ℝ) * loss n S W ≤ 4 * n / x * ((9 + 2 / δ) * (2 * log x)) := by
    have := loss_nonneg n S W
    have h2 : loss n S W ≤ (9 + 2 / δ) * (2 * log x) := hloss.trans (by gcongr)
    have : (0 : ℝ) ≤ 4 * n / x := by positivity
    gcongr
  have h2 : 4 * n / x * ((9 + 2 / δ) * (2 * log x)) =
      8 * (9 + 2 / δ) * (n * logb 2 x / x) * log 2 := by
    rw [logb]; field_simp; ring
  rw [h2] at h1
  rw [H₂]
  have h3 : ((S : ℝ) * (binEntropy (W / S) / log 2) -
      8 * (9 + 2 / δ) * (n * logb 2 x / x)) * log 2 ≤ messageBits n S W * log 2 := by
    have : (S : ℝ) * (binEntropy (W / S) / log 2) * log 2 = S * binEntropy (W / S) := by
      field_simp
    rw [sub_mul, this]; linarith
  exact le_of_mul_le_mul_right h3 hl2

lemma tendsto_error : Tendsto (fun n : ℕ => logb 2 (logb 2 n) / logb 2 n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using (isLittleO_log_id_atTop).tendsto_div_nhds_zero
  have h2 : Tendsto (fun n : ℕ => logb 2 (n : ℝ)) atTop atTop :=
    (tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h3 := (h1.comp h2).div_const (log 2)
  rw [zero_div] at h3
  refine h3.congr fun n => ?_
  simp only [Function.comp, logb]; ring

lemma choose_logb_upper (hWS : W ≤ S) : logb 2 (S.choose W) ≤ S * H₂ (W / S) := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp [Nat.le_zero.1 hWS]
  rw [H₂, logb, mul_div_assoc']
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  exact div_le_div_of_nonneg_right (choose_log_upper hS hWS) hl2.le

lemma tendsto_entropy {S W : ℕ → ℕ} {σ ω : ℝ} (hω : 0 < ω) (hωσ : ω ≤ σ)
    (hS : Tendsto (fun n => (S n : ℝ) / n) atTop (𝓝 σ))
    (hW : Tendsto (fun n => (W n : ℝ) / n) atTop (𝓝 ω)) :
    Tendsto (fun n => (S n : ℝ) * H₂ (W n / S n) / n) atTop (𝓝 (σ * H₂ (ω / σ))) := by
  have h1 := hS.mul ((continuous_H₂.tendsto _).comp (hW.div hS (by linarith)))
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [Function.comp, Pi.div_apply]
  rw [div_div_div_cancel_right₀ hn']; ring

/-- The rate of the code along any sequences of weights with positive limiting densities. -/
theorem tendsto_messageBits {S W : ℕ → ℕ} {σ ω : ℝ} (hω : 0 < ω) (hωσ : ω ≤ σ)
    (hWS : ∀ᶠ n in atTop, W n ≤ S n) (hSn : ∀ᶠ n in atTop, S n ≤ n)
    (hS : Tendsto (fun n => (S n : ℝ) / n) atTop (𝓝 σ))
    (hW : Tendsto (fun n => (W n : ℝ) / n) atTop (𝓝 ω))
    (hup : ∀ᶠ n in atTop, (messageBits n (S n) (W n) : ℝ) ≤ logb 2 ((S n).choose (W n))) :
    Tendsto (fun n => (messageBits n (S n) (W n) : ℝ) / n) atTop (𝓝 (σ * H₂ (ω / σ))) := by
  have hσ : 0 < σ := by linarith
  obtain ⟨C, hC, h⟩ := messageBits_asymptotic (δ := ω / (2 * σ)) (by positivity)
  have hent := tendsto_entropy hω hωσ hS hW
  have hlow : Tendsto (fun n : ℕ => (S n : ℝ) * H₂ (W n / S n) / n -
      C * (logb 2 (logb 2 n) / logb 2 n)) atTop (𝓝 (σ * H₂ (ω / σ))) := by
    simpa using hent.sub (tendsto_error.const_mul C)
  have hratio : ∀ᶠ n in atTop, ω / (2 * σ) * S n ≤ W n := by
    have h1 : Tendsto (fun n => (W n : ℝ) / n - ω / (2 * σ) * ((S n : ℝ) / n)) atTop
        (𝓝 (ω - ω / (2 * σ) * σ)) := hW.sub (hS.const_mul _)
    have h2 : 0 < ω - ω / (2 * σ) * σ := by
      have : ω / (2 * σ) * σ = ω / 2 := by field_simp
      rw [this]; linarith
    filter_upwards [h1.eventually (lt_mem_nhds h2), eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [← mul_div_assoc, ← sub_div] at hn
    have := (div_pos_iff_of_pos_right hn').1 hn
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hent ?_ ?_
  · filter_upwards [hratio, hWS, hSn, eventually_ge_atTop 4] with n h1 h2 h3 h4
    have hn' : (0 : ℝ) < n := by positivity
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
    refine le_trans (le_of_eq ?_) (h n (S n) (W n) h4 h2 h3 h1)
    ring
  · filter_upwards [hup, hWS] with n h1 h2
    exact div_le_div_of_nonneg_right (h1.trans (choose_logb_upper h2)) (by positivity)

/-- The binomial coefficient has the same exponential rate. -/
theorem tendsto_logb_choose {S W : ℕ → ℕ} {σ ω : ℝ} (hω : 0 < ω) (hωσ : ω ≤ σ)
    (hWS : ∀ᶠ n in atTop, W n ≤ S n) (hSn : ∀ᶠ n in atTop, S n ≤ n)
    (hS : Tendsto (fun n => (S n : ℝ) / n) atTop (𝓝 σ))
    (hW : Tendsto (fun n => (W n : ℝ) / n) atTop (𝓝 ω))
    (hup : ∀ᶠ n in atTop, (messageBits n (S n) (W n) : ℝ) ≤ logb 2 ((S n).choose (W n))) :
    Tendsto (fun n => logb 2 ((S n).choose (W n)) / n) atTop (𝓝 (σ * H₂ (ω / σ))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_messageBits hω hωσ hWS hSn hS hW hup) (tendsto_entropy hω hωσ hS hW) ?_ ?_
  · filter_upwards [hup] with n h1
    exact div_le_div_of_nonneg_right h1 (by positivity)
  · filter_upwards [hWS] with n h2
    exact div_le_div_of_nonneg_right (choose_logb_upper h2) (by positivity)

end ConstantWeightStrongWom
