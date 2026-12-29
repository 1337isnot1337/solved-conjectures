import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

/-!
# Finite inequalities behind the resampling criterion

`fiber_ineq` is an entropy inequality for two finite distributions and a projection of their
values. `phase_sum_le` bounds the corresponding normalising sum for triples of cells.
-/

open Real Finset

namespace NormalityBeyondPisot

lemma negMulLog_add_mul_log_le {r q : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) (h : 0 < r → 0 < q) :
    negMulLog r + r * log q ≤ q - r := by
  rcases hr.eq_or_lt with h0 | h0
  · rw [← h0]; simpa using hq
  · have hq' := h h0
    have h1 := Real.log_le_sub_one_of_pos (x := q / r) (by positivity)
    rw [Real.log_div hq'.ne' h0.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 h0.le
    have h3 : r * (q / r - 1) = q - r := by field_simp
    rw [h3] at h2; rw [negMulLog]; linarith

/-- **The entropy inequality on one fibre.** Here `r` and `p` are the conditional distributions
of the cells with and without the phase, and `jt` is the projection for the given phase. -/
lemma fiber_ineq {G J : Type*} [Fintype G] [Fintype J] [DecidableEq J] {r p : G × Bool → ℝ}
    (jt : G → J) {Φ : G → ℝ} {S₀ : ℝ} (hS : 0 < S₀) (hr0 : ∀ w, 0 ≤ r w) (hr1 : ∑ w, r w = 1)
    (hp0 : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1) (hrp : ∀ w, p w = 0 → r w = 0) (hΦ0 : ∀ g, 0 ≤ Φ g)
    (hΦ : ∀ g, 0 < p (g, true) → 0 < Φ g) :
    ∑ w, negMulLog (r w) + ∑ w, r w * log (p w) + 1 / 2 * ∑ g, r (g, true) * log (Φ g)
      ≤ 1 / 2 * ∑ j, negMulLog (∑ g, if jt g = j then r (g, true) else 0)
        + 1 / 2 * log S₀ * ∑ g, r (g, true) + 1 / 2
        + (∑ g, p (g, true) * (∑ g', if jt g' = jt g then p (g', true) else 0) * Φ g) / (2 * S₀) := by
  set ϖ : J → ℝ := fun j => ∑ g, if jt g = j then r (g, true) else 0 with hϖ
  set Q : J → ℝ := fun j => ∑ g, if jt g = j then p (g, true) else 0 with hQ
  have hϖ0 : ∀ j, 0 ≤ ϖ j := fun j => sum_nonneg fun g _ => by split_ifs <;> simp [hr0]
  have hQ0 : ∀ j, 0 ≤ Q j := fun j => sum_nonneg fun g _ => by split_ifs <;> simp [hp0]
  have hϖg : ∀ g, r (g, true) ≤ ϖ (jt g) := fun g => by
    have := single_le_sum (f := fun g' => if jt g' = jt g then r (g', true) else 0)
      (fun g' _ => by split_ifs <;> simp [hr0]) (mem_univ g)
    simpa using this
  have hQg : ∀ g, p (g, true) ≤ Q (jt g) := fun g => by
    have := single_le_sum (f := fun g' => if jt g' = jt g then p (g', true) else 0)
      (fun g' _ => by split_ifs <;> simp [hp0]) (mem_univ g)
    simpa using this
  set a : G → ℝ := fun g => √(ϖ (jt g) * Φ g / S₀) with ha
  have ha0 : ∀ g, 0 ≤ a g := fun g => sqrt_nonneg _
  have hrpos : ∀ {w}, 0 < r w → 0 < p w := fun {w} h =>
    (hp0 w).lt_of_ne fun h' => h.ne' (hrp w h'.symm)
  -- the two kinds of values
  have h1 : ∀ g, negMulLog (r (g, true)) + r (g, true) * log (p (g, true))
      + 1 / 2 * (r (g, true) * log (Φ g)) + 1 / 2 * (r (g, true) * log (ϖ (jt g)))
      - 1 / 2 * log S₀ * r (g, true) ≤ p (g, true) * a g - r (g, true) := fun g => by
    rcases (hr0 (g, true)).eq_or_lt with h0 | h0
    · rw [← h0]; simpa using mul_nonneg (hp0 _) (ha0 g)
    · have hp := hrpos h0
      have hϖ' := h0.trans_le (hϖg g)
      have hΦ' := hΦ g hp
      have hapos : 0 < a g := sqrt_pos.2 (by positivity)
      have := negMulLog_add_mul_log_le h0.le (mul_pos hp hapos).le fun _ => mul_pos hp hapos
      rw [Real.log_mul hp.ne' hapos.ne', ha, Real.log_sqrt (by positivity),
        Real.log_div (by positivity) hS.ne', Real.log_mul hϖ'.ne' hΦ'.ne'] at this
      linarith
  have h2 : ∀ g, negMulLog (r (g, false)) + r (g, false) * log (p (g, false))
      ≤ p (g, false) - r (g, false) := fun g => negMulLog_add_mul_log_le (hr0 _) (hp0 _) hrpos
  have h3 : ∀ g, p (g, true) * a g ≤ 1 / 2 * (p (g, true) * (ϖ (jt g) / Q (jt g)))
      + p (g, true) * Q (jt g) * Φ g / (2 * S₀) := fun g => by
    rcases (hp0 (g, true)).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have hq := h0.trans_le (hQg g)
      have : a g ≤ 1 / 2 * (ϖ (jt g) / Q (jt g) + Q (jt g) * Φ g / S₀) := by
        rw [ha]; refine Real.sqrt_le_iff.2 ⟨?_, ?_⟩
        · have := hϖ0 (jt g); have := hΦ0 g; positivity
        · have e : ϖ (jt g) * Φ g / S₀ = (ϖ (jt g) / Q (jt g)) * (Q (jt g) * Φ g / S₀) := by
            field_simp
          rw [e]; nlinarith [sq_nonneg (ϖ (jt g) / Q (jt g) - Q (jt g) * Φ g / S₀)]
      calc _ ≤ p (g, true) * (1 / 2 * (ϖ (jt g) / Q (jt g) + Q (jt g) * Φ g / S₀)) :=
            mul_le_mul_of_nonneg_left this h0.le
        _ = _ := by field_simp
  have sϖ : ∑ j, ϖ j = ∑ g, r (g, true) := by
    rw [hϖ, sum_comm]; exact sum_congr rfl fun g _ => by simp
  have h4 : ∑ g, p (g, true) * (ϖ (jt g) / Q (jt g)) ≤ ∑ g, r (g, true) := by
    rw [← sϖ]
    calc ∑ g, p (g, true) * (ϖ (jt g) / Q (jt g))
        = ∑ j, ∑ g, if jt g = j then p (g, true) * (ϖ (jt g) / Q (jt g)) else 0 := by
          rw [sum_comm]; exact sum_congr rfl fun g _ => by simp
      _ = ∑ j, Q j * (ϖ j / Q j) := sum_congr rfl fun j _ => by
          rw [hQ, sum_mul]
          refine sum_congr rfl fun g _ => ?_
          split_ifs with h
          · rw [h]
          · simp
      _ ≤ _ := sum_le_sum fun j _ => by
          rcases eq_or_ne (Q j) 0 with h | h
          · rw [h]; simpa using hϖ0 j
          · rw [mul_div_cancel₀ _ h]
  have h5 : ∑ j, negMulLog (ϖ j) = -∑ g, r (g, true) * log (ϖ (jt g)) := by
    rw [← sum_neg_distrib]
    calc ∑ j, negMulLog (ϖ j) = ∑ j, ∑ g, if jt g = j then -(r (g, true) * log (ϖ (jt g))) else 0 :=
          sum_congr rfl fun j _ => by
            rw [negMulLog, neg_mul]
            nth_rw 1 [hϖ]
            rw [sum_mul, ← sum_neg_distrib]
            refine sum_congr rfl fun g _ => ?_
            split_ifs with h
            · rw [h]
            · simp
      _ = _ := by rw [sum_comm]; exact sum_congr rfl fun g _ => by simp
  have split : ∀ f : G × Bool → ℝ, ∑ w, f w = ∑ g, f (g, true) + ∑ g, f (g, false) := fun f => by
    rw [Fintype.sum_prod_type, ← sum_add_distrib]
    exact sum_congr rfl fun g _ => by rw [Fintype.sum_bool]
  have k1 := sum_le_sum fun g (_ : g ∈ univ) => h1 g
  have k2 := sum_le_sum fun g (_ : g ∈ univ) => h2 g
  have k3 := sum_le_sum fun g (_ : g ∈ univ) => h3 g
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div] at k1 k2 k3
  rw [split] at hr1 hp1
  have hpt : 0 ≤ ∑ g, p (g, true) := sum_nonneg fun g _ => hp0 _
  have hrf : 0 ≤ ∑ g, r (g, false) := sum_nonneg fun g _ => hr0 _
  rw [split fun w => negMulLog (r w), split fun w => r w * log (p w), h5]
  linarith

section phase

variable {N : ℕ}

/-- The two differences between triples of cells. -/
def du (g g' : Fin (N + 1) × Fin (N + 1) × Fin (N + 1)) : ℤ := (g.1 : ℤ) - g'.1

/-- The difference of the differences of the last two entries. -/
def dv (g g' : Fin (N + 1) × Fin (N + 1) × Fin (N + 1)) : ℤ :=
  ((g.2.2 : ℤ) - g.2.1) - ((g'.2.2 : ℤ) - g'.2.1)

/-- The number of integers at distance at most `R`. -/
lemma sum_near_le {ν : Fin (N + 1) → ℝ} (h0 : ∀ u, 0 ≤ ν u) (h1 : ∑ u, ν u ≤ 1) (R : ℕ) :
    ∑ u : Fin (N + 1), ∑ u' : Fin (N + 1), (if |(u : ℤ) - u'| ≤ R then ν u' else 0) ≤ 2 * R + 1 := by
  rw [sum_comm]
  have : ∀ u' : Fin (N + 1), ∑ u : Fin (N + 1), (if |(u : ℤ) - u'| ≤ R then ν u' else 0)
      ≤ (2 * R + 1) * ν u' := fun u' => by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (h0 u')
    have hc : ((univ : Finset (Fin (N + 1))).filter fun u : Fin (N + 1) => |(u : ℤ) - u'| ≤ R).card
        ≤ (Finset.Icc ((u' : ℤ) - R) (u' + R)).card := by
      refine card_le_card_of_injOn (fun u : Fin (N + 1) => (u : ℤ)) (fun u hu => ?_) (fun a _ b _ h => ?_)
      · have := abs_le.1 (mem_filter.1 hu).2
        simp only [coe_Icc, Set.mem_Icc]; omega
      · exact Fin.ext (by simpa using h)
    rw [Int.card_Icc] at hc
    have : (((u' : ℤ) + R + 1 - (u' - R)).toNat) = 2 * R + 1 := by omega
    rw [this] at hc; exact_mod_cast hc
  calc _ ≤ ∑ u', (2 * R + 1) * ν u' := sum_le_sum fun u' _ => this u'
    _ = (2 * R + 1) * ∑ u', ν u' := by rw [mul_sum]
    _ ≤ (2 * R + 1) * 1 := by gcongr
    _ = _ := mul_one _

/-- **The phase sum.** `m` bounds the probability of a common projection. The factor `B` is the
gain on cells of large mass. -/
lemma phase_sum_le {n : ℕ} {p : Fin (2 ^ n + 1) × Fin (2 ^ n + 1) × Fin (2 ^ n + 1) → ℝ}
    {ν : Fin (2 ^ n + 1) → ℝ} {m : (Fin (2 ^ n + 1) × Fin (2 ^ n + 1) × Fin (2 ^ n + 1)) →
      (Fin (2 ^ n + 1) × Fin (2 ^ n + 1) × Fin (2 ^ n + 1)) → ℝ} {C K σ δ γ : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hσ : 0 < σ) (hγ : γ ≤ δ / 2) (hγσ : γ ≤ σ * δ / 2)
    (hp0 : ∀ g, 0 ≤ p g) (hν0 : ∀ u, 0 ≤ ν u) (hν1 : ∑ u, ν u ≤ 1)
    (hpν : ∀ u, ∑ x, p (u, x) ≤ ν u)
    (hm : ∀ g g', m g g' ≤ C / (1 + max (|du g g'| : ℤ) (|dv g g'| : ℤ) : ℤ))
    (hreg : ∀ g, ∀ k ≤ n + 1, ∑ g', (if |du g g'| ≤ (2 ^ k : ℕ) ∧ |dv g g'| ≤ (2 ^ k : ℕ) then p g' else 0)
      ≤ K * (2 : ℝ) ^ (σ * ((k : ℝ) - n)) * ∑ u' : Fin (2 ^ n + 1), if |(g.1 : ℤ) - u'| ≤ (2 ^ k : ℕ) then ν u' else 0) :
    ∑ g, p g * (∑ g', p g' * m g g') * ((ν g.1)⁻¹ *
        if (2 : ℝ) ^ (-((1 - δ) * n)) ≤ ν g.1 then (2 : ℝ) ^ (γ * n) else 1)
      ≤ C * (8 + 6 * (K * (2 : ℝ) ^ σ) + 6 * K) * (n + 2) := by
  classical
  set B : Fin (2 ^ n + 1) → ℝ := fun u =>
    if (2 : ℝ) ^ (-((1 - δ) * n)) ≤ ν u then (2 : ℝ) ^ (γ * n) else 1 with hB
  set A : ℕ → Fin (2 ^ n + 1) → ℝ := fun k u =>
    ∑ u' : Fin (2 ^ n + 1), if |(u : ℤ) - u'| ≤ (2 ^ k : ℕ) then ν u' else 0 with hA
  set b : ℕ → Fin (2 ^ n + 1) → ℝ := fun k u =>
    min 1 (K * (2 : ℝ) ^ (σ * ((k : ℝ) - n)) * A k u) with hb
  have hB0 : ∀ u, 0 ≤ B u := fun u => by dsimp only [B]; split_ifs <;> positivity
  have hA0 : ∀ k u, 0 ≤ A k u := fun k u =>
    sum_nonneg fun u' _ => by split_ifs <;> simp [hν0]
  have hb0 : ∀ k u, 0 ≤ b k u := fun k u => le_min zero_le_one (by have := hA0 k u; positivity)
  have hA1 : ∀ k, ∑ u, A k u ≤ 3 * 2 ^ k := fun k => by
    refine (sum_near_le hν0 hν1 (2 ^ k)).trans ?_
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    push_cast; linarith
  have hp1 : ∑ g, p g ≤ 1 := by
    rw [Fintype.sum_prod_type]; exact (sum_le_sum fun u _ => hpν u).trans hν1
  have hdist : ∀ g g' : Fin (2 ^ n + 1) × Fin (2 ^ n + 1) × Fin (2 ^ n + 1), max (|du g g'|) (|dv g g'|) ≤ (2 ^ (n + 1) : ℕ) := fun g g' => by
    have h1 := g.1.2; have h2 := g.2.1.2; have h3 := g.2.2.2
    have h4 := g'.1.2; have h5 := g'.2.1.2; have h6 := g'.2.2.2
    rw [pow_succ]
    refine max_le (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) <;> simp only [du, dv] <;> omega
  -- the scales
  have hT : ∀ g, ∑ g', p g' * m g g' ≤ ∑ k ∈ range (n + 2), 2 * C / 2 ^ k * b k g.1 := fun g => by
    have h1 : ∀ g', p g' * m g g' ≤ ∑ k ∈ range (n + 2), 2 * C / 2 ^ k *
        (if |du g g'| ≤ (2 ^ k : ℕ) ∧ |dv g g'| ≤ (2 ^ k : ℕ) then p g' else 0) := fun g' => by
      obtain ⟨r, hr⟩ : ∃ r : ℕ, max (|du g g'|) (|dv g g'|) = r :=
        Int.eq_ofNat_of_zero_le (le_max_of_le_left (abs_nonneg _))
      have hrn : r ≤ 2 ^ (n + 1) := by have := hdist g g'; rw [hr] at this; exact_mod_cast this
      have hk : Nat.clog 2 r ≤ n + 1 := Nat.clog_le_of_le_pow hrn
      have hrk : r ≤ 2 ^ Nat.clog 2 r := Nat.le_pow_clog one_lt_two r
      have hkr : 2 ^ Nat.clog 2 r ≤ 2 * (1 + r) := by
        rcases Nat.lt_or_ge 1 r with h | h
        · have h' := Nat.pow_pred_clog_lt_self one_lt_two h
          have h0 : 0 < Nat.clog 2 r := Nat.clog_pos one_lt_two h
          have : 2 ^ Nat.clog 2 r = 2 * 2 ^ (Nat.clog 2 r - 1) := by
            rw [← pow_succ']; congr 1; omega
          rw [this]; simp only [Nat.pred_eq_sub_one] at h'; omega
        · rw [Nat.clog_of_right_le_one h]; omega
      have hnear : |du g g'| ≤ (2 ^ Nat.clog 2 r : ℕ) ∧ |dv g g'| ≤ (2 ^ Nat.clog 2 r : ℕ) := by
        have : (max (|du g g'|) (|dv g g'|)) ≤ (2 ^ Nat.clog 2 r : ℕ) := by
          rw [hr]; exact_mod_cast hrk
        exact max_le_iff.1 this
      have hm' : m g g' ≤ 2 * C / 2 ^ Nat.clog 2 r := by
        refine (hm g g').trans ?_
        rw [hr, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (2 : ℝ) ^ Nat.clog 2 r ≤ 2 * (1 + r) := by exact_mod_cast hkr
        push_cast
        calc C * 2 ^ Nat.clog 2 r ≤ C * (2 * (1 + r)) := mul_le_mul_of_nonneg_left this hC
          _ = _ := by ring
      refine le_trans ?_ (single_le_sum (f := fun k => 2 * C / 2 ^ k *
        (if |du g g'| ≤ (2 ^ k : ℕ) ∧ |dv g g'| ≤ (2 ^ k : ℕ) then p g' else 0)) (fun k _ => by
          split_ifs
          · have := hp0 g'; positivity
          · simp) (mem_range.2 (Nat.lt_succ_of_le hk)))
      rw [ite_eq_left hnear, mul_comm]
      exact mul_le_mul_of_nonneg_right hm' (hp0 g')
    refine (sum_le_sum fun g' _ => h1 g').trans ?_
    rw [sum_comm]
    refine sum_le_sum fun k hk => ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left (le_min ?_ (hreg g k (Nat.lt_succ_iff.1 (mem_range.1 hk))))
      (by positivity)
    refine (sum_le_sum fun g' _ => ?_).trans hp1
    split_ifs <;> simp [hp0]
  have hS : ∀ k ∈ range (n + 2), ∑ u, b k u * B u ≤ 2 ^ k * (4 + 3 * (K * (2 : ℝ) ^ σ) + 3 * K) := by
    intro k hk
    have hkn : (k : ℝ) - n ≤ 1 := by
      have : k ≤ n + 1 := Nat.lt_succ_iff.1 (mem_range.1 hk)
      have : (k : ℝ) ≤ n + 1 := by exact_mod_cast this
      linarith
    have e1 : ∑ u, b k u ≤ 3 * (K * (2 : ℝ) ^ σ) * 2 ^ k := by
      calc ∑ u, b k u ≤ ∑ u, K * (2 : ℝ) ^ σ * A k u := sum_le_sum fun u _ => by
            refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_right ?_ (hA0 k u))
            refine mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hK
            nlinarith
        _ = K * (2 : ℝ) ^ σ * ∑ u, A k u := by rw [mul_sum]
        _ ≤ K * (2 : ℝ) ^ σ * (3 * 2 ^ k) := mul_le_mul_of_nonneg_left (hA1 k) (by positivity)
        _ = _ := by ring
    set F := (univ : Finset (Fin (2 ^ n + 1))).filter
      fun u => (2 : ℝ) ^ (-((1 - δ) * n)) ≤ ν u with hF
    have e2 : ∑ u, b k u * B u ≤ ∑ u, b k u + (2 : ℝ) ^ (γ * n) * ∑ u ∈ F, b k u := by
      rw [hF, sum_filter, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun u _ => ?_
      dsimp only [B]
      have := hb0 k u
      split_ifs
      · linarith
      · simp
    have e3 : (2 : ℝ) ^ (γ * n) * ∑ u ∈ F, b k u ≤ (1 + 3 * K) * 2 ^ k := by
      have hk0 : (0 : ℝ) < 2 ^ k := by positivity
      rcases le_or_gt (k : ℝ) (n - δ * n / 2) with h | h
      · have : ∑ u ∈ F, b k u ≤ (2 : ℝ) ^ (-(γ * n)) * (K * (3 * 2 ^ k)) := by
          calc ∑ u ∈ F, b k u ≤ ∑ u, b k u :=
                sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ => hb0 k u
            _ ≤ ∑ u, (2 : ℝ) ^ (-(γ * n)) * K * A k u := sum_le_sum fun u _ => by
                refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_right ?_ (hA0 k u))
                rw [mul_comm]
                refine mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hK
                have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                nlinarith [mul_le_mul_of_nonneg_right hγσ hn, mul_le_mul_of_nonneg_left
                  (show (k : ℝ) - n ≤ -(δ * n / 2) by linarith) hσ.le]
            _ = (2 : ℝ) ^ (-(γ * n)) * K * ∑ u, A k u := by rw [mul_sum]
            _ ≤ (2 : ℝ) ^ (-(γ * n)) * K * (3 * 2 ^ k) :=
                mul_le_mul_of_nonneg_left (hA1 k) (by positivity)
            _ = _ := by ring
        calc _ ≤ (2 : ℝ) ^ (γ * n) * ((2 : ℝ) ^ (-(γ * n)) * (K * (3 * 2 ^ k))) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = K * (3 * 2 ^ k) := by
              rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; simp
          _ ≤ _ := by nlinarith
      · have hc : ∑ u ∈ F, b k u ≤ (2 : ℝ) ^ ((1 - δ) * n) := by
          have h1 : (F.card : ℝ) * (2 : ℝ) ^ (-((1 - δ) * n)) ≤ 1 := by
            rw [← nsmul_eq_mul]
            exact (card_nsmul_le_sum F ν _ fun u hu => (mem_filter.1 hu).2).trans
              ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ => hν0 u).trans hν1)
          calc ∑ u ∈ F, b k u ≤ ∑ _u ∈ F, (1 : ℝ) := sum_le_sum fun u _ => min_le_left _ _
            _ = F.card := by simp
            _ = F.card * (2 : ℝ) ^ (-((1 - δ) * n)) * (2 : ℝ) ^ ((1 - δ) * n) := by
                rw [mul_assoc, ← Real.rpow_add (by norm_num)]; simp
            _ ≤ 1 * (2 : ℝ) ^ ((1 - δ) * n) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = _ := one_mul _
        calc _ ≤ (2 : ℝ) ^ (γ * n) * (2 : ℝ) ^ ((1 - δ) * n) :=
              mul_le_mul_of_nonneg_left hc (by positivity)
          _ = (2 : ℝ) ^ (γ * n + (1 - δ) * n) := by rw [← Real.rpow_add (by norm_num)]
          _ ≤ (2 : ℝ) ^ (k : ℝ) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              nlinarith [mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg (α := ℝ) n)]
          _ = 2 ^ k := Real.rpow_natCast _ _
          _ ≤ _ := by nlinarith
    have hk0 : (0 : ℝ) < 2 ^ k := by positivity
    calc _ ≤ 3 * (K * (2 : ℝ) ^ σ) * 2 ^ k + (1 + 3 * K) * 2 ^ k := e2.trans (add_le_add e1 e3)
      _ ≤ _ := by nlinarith
  calc _ ≤ ∑ g, p g * (∑ k ∈ range (n + 2), 2 * C / 2 ^ k * b k g.1) * ((ν g.1)⁻¹ * B g.1) :=
        sum_le_sum fun g _ => mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hT g) (hp0 g))
          (mul_nonneg (inv_nonneg.2 (hν0 _)) (hB0 _))
    _ = ∑ u, (∑ x, p (u, x)) * (ν u)⁻¹ * ((∑ k ∈ range (n + 2), 2 * C / 2 ^ k * b k u) * B u) := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun u _ => ?_
        rw [sum_mul, sum_mul]
        exact sum_congr rfl fun x _ => by ring
    _ ≤ ∑ u, (∑ k ∈ range (n + 2), 2 * C / 2 ^ k * b k u) * B u := sum_le_sum fun u _ => by
        have h1 : (∑ x, p (u, x)) * (ν u)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv]; exact div_le_one_of_le₀ (hpν u) (hν0 u)
        have h2 : 0 ≤ (∑ k ∈ range (n + 2), 2 * C / 2 ^ k * b k u) * B u :=
          mul_nonneg (sum_nonneg fun k _ => mul_nonneg (by positivity) (hb0 k u)) (hB0 u)
        exact (mul_le_mul_of_nonneg_right h1 h2).trans_eq (one_mul _)
    _ = ∑ k ∈ range (n + 2), 2 * C / 2 ^ k * ∑ u, b k u * B u := by
        simp only [sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun u _ => by ring
    _ ≤ ∑ _k ∈ range (n + 2), 2 * C * (4 + 3 * (K * (2 : ℝ) ^ σ) + 3 * K) :=
        sum_le_sum fun k hk => by
          refine (mul_le_mul_of_nonneg_left (hS k hk) (by positivity)).trans_eq ?_
          field_simp
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

end phase

end NormalityBeyondPisot
