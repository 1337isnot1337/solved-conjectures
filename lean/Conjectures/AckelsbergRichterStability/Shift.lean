import Conjectures.AckelsbergRichterStability.Lengths
import Conjectures.AckelsbergRichterStability.Energy
import Mathlib.Order.Interval.Finset.Nat

/-!
# A shift with small Fourier error

`shift_choice` is the first section of `COMPARISON.md`. For two bounded functions and a base scale
`τ` there is one length `H` comparable to `τ` such that at most starts `n ≤ N` a multiple `Q` of
`D` in `[H, (1 + η) H]` shifts both functions with small Fourier error on `[n - H, n)`.
-/

namespace AckelsbergRichterStability

open Finset

theorem card_filter_blocks (p : ℕ → Prop) [DecidablePred p] (n R : ℕ) :
    #((range (n * R)).filter p)
      = ∑ b ∈ range n, #((range R).filter fun i => p (b * R + i)) := by
  simp_rw [card_filter]
  exact sum_range_blocks _ _ _

/-- Few coarse blocks fail at a suitable member of the list of lengths. -/
theorem exists_good_index {M J J₀ : ℕ} (hJ : 0 < J) (fail : ℕ → ℕ → Prop)
    [∀ b k, Decidable (fail b k)] (h : ∀ b < M, #((range J).filter (fail b)) ≤ J₀) :
    ∃ k < J, J * #((range M).filter fun b => fail b k) ≤ M * J₀ := by
  by_contra! hcon
  have h1 : ∑ k ∈ range J, #((range M).filter fun b => fail b k)
      = ∑ b ∈ range M, #((range J).filter (fail b)) := by
    simp_rw [card_filter]; exact sum_comm
  have h2 : ∑ b ∈ range M, #((range J).filter (fail b)) ≤ M * J₀ := by
    simpa using sum_le_card_nsmul (range M) _ _ fun b hb => h b (mem_range.1 hb)
  have h3 : ∑ k ∈ range J, (M * J₀) < ∑ k ∈ range J, J * #((range M).filter fun b => fail b k) :=
    sum_lt_sum_of_nonempty ⟨0, mem_range.2 hJ⟩ fun k hk => hcon k (mem_range.1 hk)
  rw [sum_const, card_range, smul_eq_mul, ← mul_sum, h1] at h3
  exact absurd (Nat.lt_of_mul_lt_mul_left h3) (not_lt.2 h2)

/-- Markov's inequality for window sums. -/
theorem card_heavy_windows {g : ℕ → ℝ} (hg : ∀ x, 0 ≤ g x) {n W : ℕ}
    (h0 : ∀ x, n ≤ x → g x = 0) {c : ℝ} :
    #((range n).filter fun m => c < ∑ x ∈ Ico m (m + W), g x) * c ≤ W * ∑ x ∈ range n, g x := by
  have h1 : ∑ m ∈ range n, ∑ x ∈ Ico m (m + W), g x ≤ W * ∑ x ∈ range n, g x := by
    simp_rw [sum_Ico_block]
    rw [sum_comm]
    have : ∀ i ∈ range W, ∑ m ∈ range n, g (m + i) ≤ ∑ x ∈ range n, g x := by
      intro i _
      calc ∑ m ∈ range n, g (m + i) = ∑ x ∈ Ico i (i + n), g x := by
            rw [sum_Ico_block]; exact sum_congr rfl fun m _ => by rw [add_comm]
        _ = ∑ x ∈ (Ico i (i + n)).filter (· < n), g x := by
            rw [sum_filter]
            refine sum_congr rfl fun x _ => ?_
            split_ifs with h
            · rfl
            · exact h0 x (not_lt.1 h)
        _ ≤ ∑ x ∈ range n, g x := sum_le_sum_of_subset_of_nonneg
            (fun x hx => mem_range.2 (mem_filter.1 hx).2) fun _ _ _ => hg _
    simpa using sum_le_card_nsmul _ _ _ this
  refine le_trans ?_ h1
  calc #((range n).filter fun m => c < ∑ x ∈ Ico m (m + W), g x) * c
      ≤ ∑ m ∈ (range n).filter (fun m => c < ∑ x ∈ Ico m (m + W), g x),
          ∑ x ∈ Ico m (m + W), g x := by
        have := card_nsmul_le_sum ((range n).filter fun m => c < ∑ x ∈ Ico m (m + W), g x)
          (fun m => ∑ x ∈ Ico m (m + W), g x) c fun m hm => (mem_filter.1 hm).2.le
        simpa using this
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        sum_nonneg fun _ _ => hg _

/-- The Fourier estimate at one good start. -/
theorem fourier_shift {f P r : ℕ → ℂ} {m H Q p : ℕ} {η γ E : ℝ}
    (hP : ∃ c z : Fin p → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧ (∀ i, ‖z i‖ = 1) ∧ (∀ i, ‖z i ^ Q - 1‖ ≤ γ) ∧
      ∀ x, P x = ∑ i, c i * z i ^ x)
    (hf : ∀ x, m ≤ x → x < m + 3 * H → f x = P x + r x) (hQ : Q ≤ 2 * H)
    (hr : ∀ a, m ≤ a → a + H ≤ m + 3 * H → ∀ z : ℂ, ‖z‖ = 1 →
      ‖∑ x ∈ Ico a (a + H), r x * z ^ x‖ ≤ E)
    (hE : p * γ * H + 2 * E ≤ η * H) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∑ t ∈ range H, (f (m + t + Q) - f (m + t)) * z ^ t‖ ≤ η * H := by
  obtain ⟨c, w, h1, h2, h3, h4⟩ := hP
  have e : ∀ t ∈ range H, (f (m + t + Q) - f (m + t)) * z ^ t
      = (P (m + t + Q) - P (m + t)) * z ^ t + (r (m + Q + t) * z ^ t - r (m + t) * z ^ t) := by
    intro t ht
    have := mem_range.1 ht
    rw [hf _ (by omega) (by omega), hf (m + t) (by omega) (by omega),
      show m + t + Q = m + Q + t by ring]
    ring
  rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib]
  have b1 : ‖∑ t ∈ range H, (P (m + t + Q) - P (m + t)) * z ^ t‖ ≤ p * γ * H := by
    have : ∀ t ∈ range H, ‖(P (m + t + Q) - P (m + t)) * z ^ t‖ ≤ p * γ := by
      intro t _
      rw [norm_mul, norm_pow, hz, one_pow, mul_one, h4, h4, ← sum_sub_distrib]
      have : ∀ i ∈ (univ : Finset (Fin p)),
          ‖c i * w i ^ (m + t + Q) - c i * w i ^ (m + t)‖ ≤ γ := by
        intro i _
        have : c i * w i ^ (m + t + Q) - c i * w i ^ (m + t)
            = c i * w i ^ (m + t) * (w i ^ Q - 1) := by rw [pow_add _ (m + t) Q]; ring
        rw [this, norm_mul, norm_mul, norm_pow, h2, one_pow, mul_one]
        calc ‖c i‖ * ‖w i ^ Q - 1‖ ≤ 1 * γ :=
              mul_le_mul (h1 i) (h3 i) (norm_nonneg _) zero_le_one
          _ = γ := one_mul _
      refine (norm_sum_le _ _).trans ?_
      simpa using sum_le_card_nsmul _ _ _ this
    refine (norm_sum_le _ _).trans ?_
    have := sum_le_card_nsmul _ _ _ this
    rw [card_range, nsmul_eq_mul] at this
    linarith
  have b2 : ∀ a, m ≤ a → a + H ≤ m + 3 * H → ‖∑ t ∈ range H, r (a + t) * z ^ t‖ ≤ E := by
    intro a h1 h2
    have h3 := hr a h1 h2 z hz
    rw [sum_Ico_block] at h3
    have : ∑ i ∈ range H, r (a + i) * z ^ (a + i) = z ^ a * ∑ t ∈ range H, r (a + t) * z ^ t := by
      rw [mul_sum]; exact sum_congr rfl fun t _ => by rw [pow_add]; ring
    rwa [this, norm_mul, norm_pow, hz, one_pow, one_mul] at h3
  have b3 := b2 (m + Q) (by omega) (by omega)
  have b4 := b2 m le_rfl (by omega)
  refine (norm_add_le _ _).trans ((add_le_add_right (norm_sub_le _ _) _).trans ?_)
  linarith

end AckelsbergRichterStability
