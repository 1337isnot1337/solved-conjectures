import Conjectures.LatinSquareSymbolCoverage.Paths
import Conjectures.LatinSquareSymbolCoverage.Union
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A Latin square in which every small rectangle misses many symbols

`exists_square_missed` is the lower bound of the prescribed-dimensions theorem, with all the
uniformity made explicit.  The square is built from `⌊(1-δ) n⌋` successive uniform perfect
matchings and then completed by Hall's theorem.
-/

namespace LatinSquareSymbolCoverage

open Finset Filter
open scoped Topology

variable {n : ℕ}

lemma self_le_choose_of_le_half {n r : ℕ} (hr : 1 ≤ r) (h : r ≤ n / 2) : n ≤ n.choose r := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma eventually_one_add_log_pow_le (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (1 + Real.log n) ^ k ≤ c * n := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2 := h.eventually (gt_mem_nhds (show (0 : ℝ) < c / 2 ^ k by positivity))
  have h3 := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [h2, h3, eventually_gt_atTop 0] with n h2 h3 h4
  have hn : (0 : ℝ) < n := by exact_mod_cast h4
  simp only [Function.comp_apply, one_mul, add_zero] at h2 h3
  rw [div_lt_iff₀ hn] at h2
  have h5 : (1 + Real.log n) ^ k ≤ (2 * Real.log n) ^ k :=
    pow_le_pow_left₀ (by linarith) (by linarith) k
  rw [mul_pow] at h5
  refine h5.trans ?_
  have := mul_le_mul_of_nonneg_left h2.le (by positivity : (0 : ℝ) ≤ 2 ^ k)
  refine this.trans (le_of_eq ?_)
  field_simp

lemma eventually_mul_exp_neg_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) * Real.exp (-n) ≤ c := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h := (h1.add h0).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [add_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hc)] with n hn
  simp only [Function.comp_apply, pow_one, pow_zero, one_mul] at hn
  linarith

/-- The number of blocks of rows. -/
def blocks (n : ℕ) : ℕ := Nat.sqrt (Nat.sqrt n)

lemma blocks_pow_le (n : ℕ) : blocks n ^ 4 ≤ n := by
  have h1 := Nat.sqrt_le' (Nat.sqrt n)
  have h2 := Nat.sqrt_le' n
  have : blocks n ^ 4 = (Nat.sqrt (Nat.sqrt n) ^ 2) ^ 2 := by rw [blocks]; ring
  rw [this]
  exact (Nat.pow_le_pow_left h1 2).trans h2

lemma lt_succ_blocks_pow (n : ℕ) : n < (blocks n + 1) ^ 4 := by
  have h1 : Nat.sqrt n < (blocks n + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have h2 : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have : (blocks n + 1) ^ 4 = ((blocks n + 1) ^ 2) ^ 2 := by ring
  rw [this]
  exact h2.trans_le (Nat.pow_le_pow_left h1 2)

lemma eventually_blocks {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, m ≤ blocks n ∧ 1 ≤ blocks n ∧ 1 + Real.log n ≤ c * blocks n := by
  have h1 := eventually_one_add_log_pow_le 4 (c := c ^ 4 / 16) (by positivity)
  filter_upwards [h1, eventually_ge_atTop ((max m 1) ^ 4), eventually_ge_atTop 1]
    with n h1 h2 h3
  have hm : max m 1 ≤ blocks n := by
    by_contra h
    push Not at h
    have := Nat.pow_le_pow_left (Nat.succ_le_of_lt h) 4
    exact absurd (lt_succ_blocks_pow n) (not_lt.2 (this.trans h2))
  have hk1 : 1 ≤ blocks n := le_trans (le_max_right _ _) hm
  refine ⟨le_trans (le_max_left _ _) hm, hk1, ?_⟩
  have h4 : (n : ℝ) ≤ 16 * (blocks n : ℝ) ^ 4 := by
    have : n ≤ (2 * blocks n) ^ 4 :=
      (lt_succ_blocks_pow n).le.trans (Nat.pow_le_pow_left (by omega) 4)
    have : n ≤ 16 * blocks n ^ 4 := by
      rw [mul_pow] at this; exact this
    exact_mod_cast this
  have h5 : (1 + Real.log n) ^ 4 ≤ (c * blocks n) ^ 4 := by
    refine h1.trans ?_
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ c ^ 4 / 16)
    linarith
  exact le_of_pow_le_pow_left₀ four_ne_zero (by positivity) h5

set_option maxHeartbeats 1000000 in
/-- **Lower bound of the prescribed-dimensions theorem.** -/
theorem exists_square_missed (δ ξ : ℝ) (hδ : 0 < δ) (hδ4 : δ < 1 / 4) (hξ : 0 < ξ)
    (hξ1 : ξ ≤ 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      (1 + (a : ℝ) * b / n) * (((a : ℝ) + b) / n) ≤ κ →
      Real.log (n.choose a) + Real.log (n.choose b)
        ≤ κ * n * Real.exp (-((a : ℝ) * b / n)) →
      Real.log (n.choose a) + Real.log (n.choose b) ≤ κ * n / (1 + (a : ℝ) * b / n) ^ 2 →
      ∃ L : Square n, IsLatin L ∧ ∀ X Y : Finset (Fin n), X.card = a → Y.card = b →
        (1 - δ) * ⌊(1 - δ) * n⌋₊ * Real.exp (-((a : ℝ) * b / n) - 3 * ξ) ≤ missed L X Y := by
  set C : ℝ := 28 / δ ^ 4 with hC
  set C' : ℝ := C + 1 / δ with hC'
  set Bc : ℝ := (3 * C + 1) * Real.exp C' with hBc
  set C3 : ℝ := 4 / δ ^ 4 with hC3
  set c2 : ℝ := δ ^ 2 * Real.exp (-(3 * ξ)) / 4 with hc2
  have hC28 : 28 ≤ C := by
    rw [hC, le_div_iff₀ (by positivity)]
    have : δ ^ 4 ≤ 1 := pow_le_one₀ hδ.le (by linarith)
    linarith
  have hC0 : 0 < C := by linarith
  have hC'0 : 0 < C' := by positivity
  have hBc0 : 0 < Bc := by positivity
  have hC30 : 0 < C3 := by positivity
  have hc20 : 0 < c2 := by positivity
  set κ : ℝ := min (ξ * δ ^ 2 / (100 * C)) (min (δ ^ 4 / 100) (min (ξ * δ / 100)
    (min (ξ ^ 2 / (8 * C3)) (min (c2 / 2) (1 / 4))))) with hκ
  have hκ0 : 0 < κ := by
    rw [hκ]; refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))))
  have k1 : κ ≤ ξ * δ ^ 2 / (100 * C) := min_le_left _ _
  have k2 : κ ≤ δ ^ 4 / 100 := (min_le_right _ _).trans (min_le_left _ _)
  have k3 : κ ≤ ξ * δ / 100 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k4 : κ ≤ ξ ^ 2 / (8 * C3) := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have k5 : κ ≤ c2 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have k6 : κ ≤ 1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  refine ⟨κ, hκ0, ?_⟩
  have ev3 := eventually_one_add_log_pow_le 3 (c := ξ ^ 2 / (24 * C3)) (by positivity)
  have ev4 := eventually_one_add_log_pow_le 1 (c := κ) hκ0
  have evlog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (1 : ℝ)
  filter_upwards [eventually_blocks (c := κ / Bc) (by positivity) 12, ev3, ev4, evlog,
    eventually_mul_exp_neg_le (c := 1 / 4) (by norm_num), eventually_ge_atTop 16]
    with n hK ev3 ev4 hlog hexp hn16
  intro a b ha hb hsmall hHe hHs
  simp only [Function.comp_apply] at hlog
  obtain ⟨hK12, hK1, hKlog⟩ := hK
  set K := blocks n with hKdef
  set lam : ℝ := (a : ℝ) * b / n with hlam
  set Hent : ℝ := Real.log (n.choose a) + Real.log (n.choose b) with hHent
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn16' : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK1
  have hK4 : K ^ 4 ≤ n := blocks_pow_le n
  have hKn : K ≤ n := (Nat.le_self_pow four_ne_zero K).trans hK4
  have hlam0 : 0 ≤ lam := by positivity
  -- sizes
  have hab : (a : ℝ) + b ≤ κ * n := by
    have h1 : ((a : ℝ) + b) / n ≤ κ :=
      (le_mul_of_one_le_left (by positivity) (by linarith)).trans hsmall
    rwa [div_le_iff₀ hn'] at h1
  have hab4 : (a : ℝ) + b ≤ n / 4 := by
    have := mul_le_mul_of_nonneg_right k6 hn'.le
    linarith
  have habN : 4 * (a + b) ≤ n := by
    have : (4 : ℝ) * ((a : ℝ) + b) ≤ n := by linarith
    exact_mod_cast this
  have han : a ≤ n := by omega
  have hbn : b ≤ n := by omega
  have hchoose : ∀ r, 1 ≤ r → r ≤ n / 2 → Real.log n ≤ Real.log (n.choose r) :=
    fun r h1 h2 => Real.log_le_log hn' (by exact_mod_cast self_le_choose_of_le_half h1 h2)
  have hH2 : 2 * Real.log n ≤ Hent := by
    have h1 := hchoose a ha (by omega)
    have h2 := hchoose b hb (by omega)
    linarith
  have hexpH : 2 * Real.log n ≤ κ * (n * Real.exp (-lam)) := by
    rw [← mul_assoc]; exact hH2.trans hHe
  have hloglam : lam ≤ Real.log n := by
    have h1 : 1 ≤ (n : ℝ) * Real.exp (-lam) := by
      have h2 : κ * (n * Real.exp (-lam)) ≤ 1 * (n * Real.exp (-lam)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h3 := Real.log_nonneg h1
    rw [Real.log_mul hn'.ne' (Real.exp_ne_zero _), Real.log_exp] at h3
    linarith
  -- the discrepancy threshold
  set ηs : ℝ := Bc / K with hηs
  set θ : ℝ := ηs + ((a : ℝ) + 1) / n with hθ
  have hηs0 : 0 < ηs := by positivity
  have hθ0 : 0 ≤ θ := by positivity
  have hθlam : θ * (1 + lam) ≤ 3 * κ := by
    have h1 : ηs * (1 + lam) ≤ κ := by
      have h2 : 1 + lam ≤ κ / Bc * K := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hηs0.le
      refine h3.trans (le_of_eq ?_)
      rw [hηs]; field_simp
    have h2 : (a : ℝ) / n * (1 + lam) ≤ κ := by
      refine le_trans ?_ hsmall
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by gcongr; exact le_add_of_nonneg_right (Nat.cast_nonneg _))
        (by linarith)
    have h3 : 1 / (n : ℝ) * (1 + lam) ≤ κ := by
      rw [pow_one] at ev4
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hn']
      linarith
    have e : θ * (1 + lam)
        = ηs * (1 + lam) + (a : ℝ) / n * (1 + lam) + 1 / (n : ℝ) * (1 + lam) := by
      rw [hθ]; ring
    linarith
  have hθle : θ ≤ 3 * κ := le_trans (le_mul_of_one_le_right hθ0 (by linarith)) hθlam
  have hbk : (b : ℝ) / n * (1 + lam) ≤ κ := by
    refine le_trans ?_ hsmall
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by gcongr; exact le_add_of_nonneg_left (Nat.cast_nonneg _))
      (by linarith)
  have hbn' : (b : ℝ) / n ≤ κ :=
    le_trans (le_mul_of_one_le_right (by positivity) (by linarith)) hbk
  have hθ14 : θ ≤ δ ^ 4 / 14 := by
    have : 0 ≤ δ ^ 4 := by positivity
    linarith
  have hCκ : C * κ ≤ ξ * δ ^ 2 / 100 := by
    have := mul_le_mul_of_nonneg_left k1 hC0.le
    refine this.trans (le_of_eq ?_)
    field_simp
  have hCθlam : C * θ * (1 + lam) ≤ 3 * (ξ * δ ^ 2 / 100) := by
    have := mul_le_mul_of_nonneg_left hθlam hC0.le
    rw [mul_assoc]
    linarith
  have hξδ : ξ * δ ^ 2 ≤ 1 := by
    have h1 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le (by linarith)
    calc ξ * δ ^ 2 ≤ 1 * 1 := mul_le_mul hξ1 h1 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hCθ1 : C * θ ≤ 1 := by
    have : C * θ ≤ C * θ * (1 + lam) := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  -- the number of steps
  set T : ℕ := ⌊(1 - δ) * n⌋₊ with hT
  have hTle : (T : ℝ) ≤ (1 - δ) * n := Nat.floor_le (mul_nonneg (by linarith) hn'.le)
  have hTge : (n : ℝ) / 2 ≤ T := by
    have h1 := Nat.lt_floor_add_one ((1 - δ) * (n : ℝ))
    rw [← hT] at h1
    have h2 : δ * n ≤ 1 / 4 * n := mul_le_mul_of_nonneg_right hδ4.le hn'.le
    linarith
  have hTn : T ≤ n := by
    have : (T : ℝ) ≤ n := hTle.trans (mul_le_of_le_one_left hn'.le (by linarith))
    exact_mod_cast this
  have hdeg : ∀ d' : ℕ, n < d' + T → δ * n + 1 ≤ d' := by
    intro d' h
    have h1 : n + 1 ≤ d' + T := h
    have h2 : (n : ℝ) + 1 ≤ d' + T := by exact_mod_cast h1
    linarith
  have hU : Regular (univ : Finset (Fin n × Fin n)) n := ⟨by simp, by simp⟩
  set d : Finset (Fin n × Fin n) → ℕ := fun H => H.card / n with hd
  have hdreg : ∀ H d', Regular H d' → d H = d' := by
    intro H d' h
    have : H.card = n * d' := by
      have h1 : H.card = edges H univ univ := by
        unfold edges
        congr 1
        ext p; simp
      rw [h1, edges_eq_sum, sum_const_nat (m := d') fun x _ => h.row x, card_univ,
        Fintype.card_fin]
    rw [hd]; dsimp only
    rw [this, Nat.mul_div_cancel_left _ hn]
  have ht0 : 0 < 1 / (2 * (K : ℝ) ^ 2) := by positivity
  set t : ℝ := 1 / (2 * (K : ℝ) ^ 2) with ht
  have htK : t * K ≤ 1 := by
    rw [ht, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    have : (K : ℝ) * 1 ≤ K * K := mul_le_mul_of_nonneg_left h1 hK'.le
    rw [sq]
    linarith [mul_pos hK' hK']
  set s' : ℝ := ξ / (2 * C3 * (1 + lam) ^ 2) with hs'
  have hs'0 : 0 < s' := by positivity
  set q : ℝ := Real.exp (-lam - 3 * ξ) with hq
  have hq0 : 0 < q := Real.exp_pos _
  set h1 : Finset (Fin n) → Finset (Fin n) → Finset (Fin n × Fin n) → Equiv.Perm (Fin n) → ℝ :=
    fun U V H σ => t * cutExcess δ K U V H σ - t ^ 2 * K * n with hh1
  set h3 : Finset (Fin n) → Finset (Fin n) → Finset (Fin n × Fin n) → Equiv.Perm (Fin n) → ℝ :=
    fun X Y H σ => s' * (smallEW ηs X Y H - smallW ηs X Y H σ) - s' ^ 2 * C3 * (1 + lam) ^ 2
    with hh3
  set h5 : Finset (Fin n) → Finset (Fin n) → Finset (Fin n × Fin n) → Equiv.Perm (Fin n) → ℝ :=
    fun X Y H σ => -δ * missInd ηs (lam + 2 * ξ) X Y H σ + (1 - Real.exp (-δ)) * q with hh5
  -- smallness of the errors
  have hbδ : (b : ℝ) / (δ * n) ≤ κ / δ := by
    rw [mul_comm δ, ← div_div]
    exact div_le_div_of_nonneg_right hbn' hδ.le
  have hκδ : κ / δ ≤ ξ / 100 := by
    rw [div_le_iff₀ hδ]; linarith
  have hb4 : 2 * ((b : ℝ) / (δ * n)) ≤ 1 / 4 := by linarith
  have herr : (C * θ + 2 * (2 * ((b : ℝ) / (δ * n)))) * (lam + 2 * ξ) ≤ ξ := by
    set β : ℝ := 2 * ((b : ℝ) / (δ * n)) with hβ'
    have hβ0 : 0 ≤ β := by positivity
    have h4 : lam + 2 * ξ ≤ 2 * (1 + lam) := by linarith
    have h5 : β * (1 + lam) ≤ 2 * (κ / δ) := by
      have e : β * (1 + lam) = 2 * ((b : ℝ) / n * (1 + lam)) / δ := by
        rw [hβ']; field_simp
      rw [e, mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) hδ.le
    have h6 : (C * θ + 2 * β) * (1 + lam) ≤ 3 * (ξ * δ ^ 2 / 100) + 4 * (ξ / 100) := by
      linarith
    have h7 : ξ * δ ^ 2 ≤ ξ := by
      have : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le (by linarith)
      exact mul_le_of_le_one_right hξ.le this
    have h8 : 0 ≤ C * θ + 2 * β := add_nonneg (mul_nonneg hC0.le hθ0) (by linarith)
    have h9 := mul_le_mul_of_nonneg_left h4 h8
    linarith
  have hCθ : C * θ * (1 + lam) ≤ ξ * δ ^ 2 := by
    have : 0 ≤ ξ * δ ^ 2 := by positivity
    linarith
  have step1 : ∀ U V H d', Regular H d' → n < d' + T →
      ∑ σ ∈ PM H, Real.exp (h1 U V H σ) ≤ (PM H).card := fun U V H d' hH hd' =>
    step_cuts hH hn hδ (by linarith [hdeg d' hd']) hK1 hKn U V ht0.le htK
  have step3 : ∀ X Y : Finset (Fin n), X.card = a → Y.card = b → ∀ H d', Regular H d' →
      n < d' + T → ∑ σ ∈ PM H, Real.exp (h3 X Y H σ) ≤ (PM H).card :=
    fun X Y hX hY H d' hH hd' =>
      step_small hH hn hδ (by linarith) (hdeg d' hd') ha hlam hθ hθ14 hθ0 hCθ1 hs'0.le X Y hX hY
  have step5 : ∀ X Y : Finset (Fin n), X.card = a → Y.card = b → ∀ H d', Regular H d' →
      n < d' + T → ∑ σ ∈ PM H, Real.exp (h5 X Y H σ) ≤ (PM H).card :=
    fun X Y hX hY H d' hH hd' =>
      step_miss hH hn hδ hξ (hdeg d' hd') hlam0 hθ hθ14 hθ0 hCθ1 hq hb4 herr X Y hX hY
  -- the union bound
  set rects : Finset (Finset (Fin n) × Finset (Fin n)) :=
    powersetCard a univ ×ˢ powersetCard b univ with hrects
  set cuts : Finset (ℕ × Finset (Fin n) × Finset (Fin n)) := range (T + 1) ×ˢ univ with hcuts
  set times : Finset (ℕ × Finset (Fin n) × Finset (Fin n)) := range (T + 1) ×ˢ rects with htimes
  set c1 : ℕ → ℝ := fun τ => t * ((n : ℝ) ^ 2 / K) - t ^ 2 * K * n * τ with hc1
  set c3 : ℕ → ℝ := fun τ => s' * (ξ * n) - s' ^ 2 * C3 * (1 + lam) ^ 2 * τ with hc3
  set c5 : ℝ := q * T * δ ^ 2 / 2 with hc5
  set F : List (Equiv.Perm (Fin n)) → ℝ := fun l =>
    (∑ i ∈ cuts, Real.exp (-c1 i.1) * Real.exp (along (h1 i.2.1 i.2.2) univ (l.take i.1)))
    + (∑ i ∈ times, Real.exp (-c3 i.1) * Real.exp (along (h3 i.2.1 i.2.2) univ (l.take i.1)))
    + (∑ i ∈ rects, Real.exp (-c5) * Real.exp (along (h5 i.1 i.2) univ (l.take T))) with hF
  have hmem : ∀ p ∈ rects, p.1.card = a ∧ p.2.card = b := by
    intro p hp
    rw [hrects, mem_product, mem_powersetCard, mem_powersetCard] at hp
    exact ⟨hp.1.2, hp.2.2⟩
  have hrc : (rects.card : ℝ) = Real.exp Hent := by
    rw [hrects, card_product, card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin,
      hHent, Real.exp_add, Real.exp_log, Real.exp_log]
    · push_cast; ring
    · exact_mod_cast Nat.choose_pos hbn
    · exact_mod_cast Nat.choose_pos han
  have E1 : ∑ i ∈ cuts, Real.exp (-c1 i.1)
      * Ex T univ (fun l => Real.exp (along (h1 i.2.1 i.2.2) univ (l.take i.1))) ≤ 1 / 4 :=
    union_cuts ht hK12 hK4 hTn hn' hexp h1 step1 hU
  have E2 : ∑ i ∈ times, Real.exp (-c3 i.1)
      * Ex T univ (fun l => Real.exp (along (h3 i.2.1 i.2.2) univ (l.take i.1))) ≤ 1 / 4 :=
    union_times rects hmem hrc hTn hn' hn16' hlog hlam0 hloglam hξ hC30 hs' k4 hHs ev3 h3 step3 hU
  have E3 : ∑ i ∈ rects, Real.exp (-c5)
      * Ex T univ (fun l => Real.exp (along (h5 i.1 i.2) univ (l.take T))) ≤ 1 / 4 :=
    union_rects rects hmem hrc hn' hn16' hc2 hq hTge k5 hHe hexpH h5 step5 hU
  have hFlt : Ex T univ F < 1 := by
    have e : Ex T univ F
        = (∑ i ∈ cuts, Real.exp (-c1 i.1)
            * Ex T univ (fun l => Real.exp (along (h1 i.2.1 i.2.2) univ (l.take i.1))))
        + (∑ i ∈ times, Real.exp (-c3 i.1)
            * Ex T univ (fun l => Real.exp (along (h3 i.2.1 i.2.2) univ (l.take i.1))))
        + (∑ i ∈ rects, Real.exp (-c5)
            * Ex T univ (fun l => Real.exp (along (h5 i.1 i.2) univ (l.take T)))) := by
      have hadd : ∀ f g : List (Equiv.Perm (Fin n)) → ℝ,
          Ex T univ (fun l => f l + g l) = Ex T univ f + Ex T univ g := by
        intro f g
        have := Ex_sum (univ : Finset Bool) T (univ : Finset (Fin n × Fin n))
          (fun c => if c then f else g)
        simpa [Fintype.sum_bool] using this
      rw [hF, hadd, hadd, Ex_sum, Ex_sum, Ex_sum]
      simp_rw [Ex_const_mul]
    rw [e]
    linarith
  obtain ⟨l, hlen, hpath, hFl⟩ := exists_path_of_Ex_lt_one hU hTn hFlt
  -- no bad event occurred
  have nonneg1 : 0 ≤ ∑ i ∈ cuts,
      Real.exp (-c1 i.1) * Real.exp (along (h1 i.2.1 i.2.2) univ (l.take i.1)) :=
    sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have nonneg3 : 0 ≤ ∑ i ∈ times,
      Real.exp (-c3 i.1) * Real.exp (along (h3 i.2.1 i.2.2) univ (l.take i.1)) :=
    sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have nonneg5 : 0 ≤ ∑ i ∈ rects,
      Real.exp (-c5) * Real.exp (along (h5 i.1 i.2) univ (l.take T)) :=
    sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have small : ∀ x y : ℝ, Real.exp (-x) * Real.exp y < 1 → y < x := by
    intro x y h
    rw [← Real.exp_add, Real.exp_lt_one_iff] at h
    linarith
  rw [hF] at hFl
  dsimp only at hFl
  have hdeg' : ∀ i < T, δ * n + 1 ≤ ((n - i : ℕ) : ℝ) := fun i hi => hdeg (n - i) (by omega)
  have good1' : ∀ τ ≤ T, ∀ U V : Finset (Fin n),
      along (cutExcess δ K U V) univ (l.take τ) ≤ (n : ℝ) ^ 2 / K := by
    intro τ hτ U V
    have hi : (τ, U, V) ∈ cuts := by
      rw [hcuts, mem_product, mem_range]; exact ⟨by omega, mem_univ _⟩
    have h2 := single_le_sum (f := fun i => Real.exp (-c1 i.1)
      * Real.exp (along (h1 i.2.1 i.2.2) univ (l.take i.1)))
      (fun _ _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hi
    have h3' := small _ _ (lt_of_le_of_lt h2 (by linarith))
    have e : along (h1 U V) univ (l.take τ)
        = t * along (cutExcess δ K U V) univ (l.take τ) - t ^ 2 * K * n * τ := by
      rw [along_take _ _ _ (by omega), along_take _ _ _ (by omega), mul_sum]
      simp only [hh1]
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      ring
    rw [e, hc1] at h3'
    dsimp only at h3'
    exact le_of_lt (lt_of_mul_lt_mul_left (by linarith) ht0.le)
  have hsmallD : ∀ τ ≤ T, disc (after univ (l.take τ)) (n - τ) ≤ ηs :=
    disc_after hpath hlen hTn hn hδ hK1 (fun i hi => by linarith [hdeg' i hi]) good1'
  -- the small cuts
  have good3 : ∀ X Y : Finset (Fin n), X.card = a → Y.card = b → ∀ τ ≤ T,
      ∑ i ∈ range τ, (smallEW ηs X Y (after univ (l.take i))
        - smallW ηs X Y (after univ (l.take i)) (l.getD i 1))
        ≤ ξ * n := by
    intro X Y hX hY τ hτ
    have hi : (τ, X, Y) ∈ times := by
      rw [htimes, mem_product, mem_range, hrects, mem_product, mem_powersetCard, mem_powersetCard]
      exact ⟨by omega, ⟨subset_univ _, hX⟩, subset_univ _, hY⟩
    have h2 := single_le_sum (f := fun i => Real.exp (-c3 i.1)
      * Real.exp (along (h3 i.2.1 i.2.2) univ (l.take i.1)))
      (fun _ _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hi
    have h3' := small _ _ (lt_of_le_of_lt h2 (by linarith))
    rw [along_take _ _ _ (by omega), hc3] at h3'
    simp only [hh3] at h3'
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at h3'
    exact le_of_lt (lt_of_mul_lt_mul_left (by linarith) hs'0.le)
  have good4 : ∀ X Y : Finset (Fin n), X.card = a → Y.card = b → ∀ τ ≤ T,
      (edges (after univ (l.take τ)) X Y : ℝ) / ((n - τ : ℕ) : ℝ) ≤ lam + 2 * ξ :=
    fun X Y hX hY => density_after hpath hlen hTn hn hδ hξ ha hlam hθ hθ14 hθ0 hCθ hdeg'
      hsmallD X Y hX hY (good3 X Y hX hY)
  -- counting missed symbols
  have good5' : ∀ X Y : Finset (Fin n), X.card = a → Y.card = b →
      (1 - δ) * T * q ≤ ((range T).filter fun i => ∀ x ∈ X, (l.getD i 1) x ∉ Y).card := by
    intro X Y hX hY
    have hi : (X, Y) ∈ rects := by
      rw [hrects, mem_product, mem_powersetCard, mem_powersetCard]
      exact ⟨⟨subset_univ _, hX⟩, subset_univ _, hY⟩
    have h2 := single_le_sum (f := fun i => Real.exp (-c5)
      * Real.exp (along (h5 i.1 i.2) univ (l.take T)))
      (fun _ _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hi
    have h3' := small _ _ (lt_of_le_of_lt h2 (by linarith))
    rw [along_take _ _ _ (by omega)] at h3'
    have e : ∑ i ∈ range T, h5 X Y (after univ (l.take i)) (l.getD i 1)
        = -δ * (((range T).filter fun i => ∀ x ∈ X, (l.getD i 1) x ∉ Y).card : ℝ)
          + T * ((1 - Real.exp (-δ)) * q) := by
      simp only [hh5]
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← sum_boole]
      congr 2
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      have hreg := regular_take hpath (τ := i) (by omega)
      have hg : GoodAt ηs (lam + 2 * ξ) X Y (after univ (l.take i)) := by
        refine ⟨?_, ?_⟩ <;> rw [degOf_eq hreg hn]
        · exact hsmallD i (by omega)
        · exact good4 X Y hX hY i (by omega)
      classical
      simp only [missInd]
      exact if_congr (imp_iff_right hg) rfl rfl
    rw [e, hc5] at h3'
    have h4 : δ - δ ^ 2 / 2 ≤ 1 - Real.exp (-δ) := by
      have := exp_neg_le_quadratic hδ.le
      linarith
    have h5' := mul_le_mul_of_nonneg_left h4 (mul_nonneg (Nat.cast_nonneg T) hq0.le)
    refine le_of_lt (lt_of_mul_lt_mul_left ?_ hδ.le)
    linarith
  obtain ⟨L, hL, hmiss⟩ := exists_square_of_path hpath hlen hTn hn
  refine ⟨L, hL, fun X Y hX hY => (good5' X Y hX hY).trans ?_⟩
  exact_mod_cast hmiss X Y

end LatinSquareSymbolCoverage
