import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

/-!
# Orderings of a prescribed collection of digits

The number of orderings of a block with counts `m` is at least `k! / ∏ mᵢ!`, and hence at least
`exp (k H(p) - b log k - C)` when the counts are close to `k p`.
-/

namespace BugeaudDigitFrequencies

open Finset

/-- The blocks of length `k` with `m i` occurrences of the digit `i`. -/
def blocks {b k : ℕ} (m : Fin b → ℕ) : Finset (Fin k → Fin b) :=
  {w | ∀ i, #{r | w r = i} = m i}

theorem mem_blocks {b k : ℕ} {m : Fin b → ℕ} {w : Fin k → Fin b} :
    w ∈ blocks m ↔ ∀ i, #{r | w r = i} = m i := by simp [blocks]

theorem factorial_le_card_blocks {b k : ℕ} (m : Fin b → ℕ) (hm : ∑ i, m i = k) :
    k.factorial ≤ #(blocks (k := k) m) * ∏ i, (m i).factorial := by
  classical
  have e : Fin k ≃ (Σ i : Fin b, Fin (m i)) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma, hm])
  set w0 : Fin k → Fin b := fun r => (e r).1 with hw0
  have hw0m : ∀ i, #{r | w0 r = i} = m i := by
    intro i
    rw [← Fintype.card_subtype, Fintype.card_congr
      ((e.subtypeEquiv (q := fun s => s.1 = i) fun r => Iff.rfl).trans (Equiv.sigmaSubtype i))]
    simp
  have hperm : ∀ (σ : Equiv.Perm (Fin k)) (w : Fin k → Fin b) (i : Fin b),
      #{r | (w ∘ σ) r = i} = #{r | w r = i} := by
    intro σ w i
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (σ.subtypeEquiv fun r => Iff.rfl)
  have hfib := card_le_mul_card_image_of_maps_to (s := (univ : Finset (Equiv.Perm (Fin k))))
    (t := blocks (k := k) m) (f := fun σ : Equiv.Perm (Fin k) => w0 ∘ σ)
    (fun σ _ => mem_blocks.2 fun i => (hperm σ w0 i).trans (hw0m i))
    (∏ i, (m i).factorial) (by
      intro w hw
      rw [mem_blocks] at hw
      rcases (univ.filter fun σ : Equiv.Perm (Fin k) => w0 ∘ σ = w).eq_empty_or_nonempty with h | h
      · rw [h]; simp
      · obtain ⟨σ₀, h0⟩ := h
        rw [mem_filter] at h0
        have hs := DomMulAct.stabilizer_card w
        simp only [Fintype.card_subtype, hw] at hs
        rw [← hs]
        refine card_le_card_of_injOn (fun σ : Equiv.Perm (Fin k) => σ₀⁻¹ * σ) ?_ fun σ _ τ _ h => mul_left_cancel h
        intro σ hσ
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
        funext r
        exact (congrFun h0.2 _).symm.trans (by simpa using congrFun hσ r))
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at hfib
  rwa [mul_comm]

theorem log_factorial_ge (n : ℕ) : n * Real.log n - n ≤ Real.log n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n + 1) / n by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at h
      have h2 := mul_le_mul_of_nonneg_left h hn'.le
      have h3 : (n : ℝ) * ((n + 1) / n - 1) = 1 := by field_simp; ring
      rw [h3] at h2
      push_cast
      linarith

theorem log_factorial_le (n : ℕ) : Real.log n.factorial ≤ (n + 1) * Real.log n - n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / (n + 1) by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at h
      have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ n + 1)
      have h3 : ((n : ℝ) + 1) * (n / (n + 1) - 1) = -1 := by field_simp; ring
      rw [h3] at h2
      push_cast
      linarith

/-- The number of orderings of a block whose counts are within `b` of `k p`. -/
theorem card_blocks_lower {b : ℕ} (p : Fin b → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ m : Fin b → ℕ, ∑ i, m i = k →
      (∀ i, |(m i : ℝ) - k * p i| ≤ b) → (∀ i, p i = 0 → m i = 0) →
      Real.exp (k * ∑ i, Real.negMulLog (p i) - b * Real.log k - C) ≤ #(blocks (k := k) m) := by
  refine ⟨b + ∑ i, b * (|Real.log (p i)| + 1 / p i), fun k hk m hm hclose hzero => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hfac := factorial_le_card_blocks m hm
  have hcard : 0 < #(blocks (k := k) m) := by
    rcases Nat.eq_zero_or_pos #(blocks (k := k) m) with h | h
    · rw [h, zero_mul] at hfac; have := k.factorial_pos; omega
    · exact h
  have hcard' : (0 : ℝ) < #(blocks (k := k) m) := by exact_mod_cast hcard
  rw [← Real.le_log_iff_exp_le hcard']
  have h1 : Real.log k.factorial ≤
      Real.log #(blocks (k := k) m) + ∑ i, Real.log (m i).factorial := by
    rw [← Real.log_prod fun i _ => by positivity, ← Real.log_mul hcard'.ne'
      (prod_ne_zero_iff.2 fun i _ => by positivity)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hfac)
  have hmk : ∀ i, m i ≤ k := fun i => hm ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have h2 : ∀ i, Real.log (m i).factorial ≤ m i * Real.log (m i) - m i + Real.log k + 1 := by
    intro i
    have := log_factorial_le (m i)
    have h3 : Real.log (m i) ≤ Real.log k := by
      rcases Nat.eq_zero_or_pos (m i) with h | h
      · rw [h]; simpa using Real.log_natCast_nonneg k
      · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hmk i)
    linarith
  have h3 : ∀ i, k * Real.negMulLog (p i) - b * (|Real.log (p i)| + 1 / p i) ≤
      m i * Real.log k - m i * Real.log (m i) := by
    intro i
    rcases (hp i).eq_or_lt with h | h
    · rw [← h, hzero i h.symm]; simp
    · have hc := abs_le.1 (hclose i)
      have hmi : (0 : ℝ) ≤ m i := by positivity
      have hmk' : (m i : ℝ) ≤ k := by exact_mod_cast hmk i
      have hb0 : (0 : ℝ) ≤ b := by positivity
      have a1 : -(b * |Real.log (p i)|) ≤ (m i - k * p i) * (-Real.log (p i)) := by
        have := neg_abs_le ((m i - k * p i) * (-Real.log (p i)))
        rw [abs_mul, abs_neg] at this
        have h5 := mul_le_mul_of_nonneg_right (hclose i) (abs_nonneg (Real.log (p i)))
        linarith
      have a2 : m i * Real.log (m i) ≤
          m i * Real.log k + m i * Real.log (p i) + b * (1 / p i) := by
        rcases hmi.eq_or_lt with h0 | h0
        · rw [← h0]; simp; positivity
        · have := Real.log_le_sub_one_of_pos (show 0 < (m i : ℝ) / (k * p i) by positivity)
          rw [Real.log_div (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity)] at this
          have h6 := mul_le_mul_of_nonneg_left this hmi
          have h7 : (m i : ℝ) * (m i / (k * p i) - 1) ≤ b * (1 / p i) := by
            have : (m i : ℝ) * (m i / (k * p i) - 1) = (m i / k) * (m i - k * p i) * (1 / p i) := by
              field_simp
            rw [this]
            have h8 : (m i : ℝ) / k ≤ 1 := by rw [div_le_one hk0]; exact hmk'
            have h9 : (m i : ℝ) / k * (m i - k * p i) ≤ b := by
              calc (m i : ℝ) / k * (m i - k * p i) ≤ m i / k * b :=
                    mul_le_mul_of_nonneg_left hc.2 (by positivity)
                _ ≤ 1 * b := mul_le_mul_of_nonneg_right h8 hb0
                _ = b := one_mul _
            exact mul_le_mul_of_nonneg_right h9 (by positivity)
          linarith
      rw [Real.negMulLog]
      linarith
  have h4 := sum_le_sum fun i (_ : i ∈ univ) => h2 i
  have h5 := sum_le_sum fun i (_ : i ∈ univ) => h3 i
  have hsum : ∑ i, (m i : ℝ) = k := by exact_mod_cast hm
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hsum] at h4
  simp only [sum_sub_distrib, ← mul_sum, ← sum_mul, hsum] at h5
  have h6 := log_factorial_ge k
  rw [← mul_sum]
  linarith

/-! ## Deleting children near a rational number -/

/-- Integers in an interval of length less than `B` that are close to centres which are equal
or more than `B` apart. There are at most four of them. -/
theorem card_near_centres {B : ℝ} (hB : 1 ≤ B) {L : ℝ} (T : Finset ℕ)
    (hT : ∀ t ∈ T, L ≤ t ∧ (t : ℝ) + 1 ≤ L + B) (z : ℕ → ℝ)
    (hz : ∀ t ∈ T, (t : ℝ) - 1 / 4 < z t ∧ z t < t + 5 / 4)
    (hsep : ∀ t ∈ T, ∀ u ∈ T, z t = z u ∨ B < |z t - z u|) : #T ≤ 4 := by
  by_contra hcard
  push Not at hcard
  let φ := T.orderEmbOfCardLe hcard
  have hφ : ∀ i, φ i ∈ T := fun i => orderEmbOfCardLe_mem T hcard i
  have lt : ∀ i j : Fin 5, i < j → φ i < φ j := fun i j h => φ.strictMono h
  have gap : ∀ i j : Fin 5, φ i + 2 ≤ φ j → B < z (φ j) - z (φ i) := by
    intro i j hij
    have h1 := hz _ (hφ i)
    have h2 := hz _ (hφ j)
    have h3 : (φ i : ℝ) + 2 ≤ φ j := by exact_mod_cast hij
    have h4 : 0 < z (φ j) - z (φ i) := by linarith
    rcases hsep _ (hφ j) _ (hφ i) with h | h
    · linarith
    · rwa [abs_of_pos h4] at h
  have l1 := lt 0 1 (by decide)
  have l2 := lt 1 2 (by decide)
  have l3 := lt 2 3 (by decide)
  have l4 := lt 3 4 (by decide)
  have g1 := gap 0 2 (by omega)
  have g2 := gap 2 4 (by omega)
  have h1 := hz _ (hφ 0)
  have h2 := hz _ (hφ 4)
  have h3 := hT _ (hφ 0)
  have h4 := hT _ (hφ 4)
  linarith

end BugeaudDigitFrequencies
