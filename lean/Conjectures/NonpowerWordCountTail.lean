import Conjectures.NonpowerWordTruncatedCount

/-! The expected errors in the truncated count are controlled by the
mass outside a fixed head and a term that vanishes with the cutoff. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

theorem weighted_head_le (x : RankSpace) (f : ℝ → ℝ)
    (hf : ∀ i, 0 ≤ f (x i)) (hf0 : f 0 = 0)
    {n : ℕ} (hz : ∀ i ≥ n, x i = 0) (k : ℕ) :
    (∑ i ∈ range k, f (x i)) ≤ ∑ i ∈ range n, f (x i) := by
  rcases le_total k n with h|h
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ => hf i
  exact (sum_subset (range_mono h) (fun i _ hi => by
    rw [hz i (not_lt.mp (mt mem_range.mpr hi)),hf0])).symm.le

theorem countError_tail {s : Parts} (hs : NonnegativeParts s) (hm : s.sum = 1) (k : ℕ) :
    2 * countError k s ≤ tailError k (orderedParts s) := by
  let f := fun a => a * countWeight k a
  obtain ⟨hn,_,hz,hp,_⟩ := ordered_data hs
  have hu := weighted_head_le (orderedParts s) f
    (fun i => mul_nonneg (hn i) (countWeight_range k (hn i)).1)
    (by simp [f]) hz k
  rw [← prefixParts_map _ s.card,← hp] at hu
  have hl : headSum k (orderedParts s) - k * cutoffSize k ≤ hit s (countWeight k) := by
    refine le_trans ?_ hu
    dsimp only [headSum]
    rw [show (k : ℝ) * cutoffSize k = ∑ _i ∈ range k, cutoffSize k by simp,← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    have h := weighted_shortfall k (hn i)
    rw [shortfall] at h
    dsimp only [f]
    linarith
  have he : k * cutoffSize k ≤ 1 / ((k : ℝ)+1) := by
    unfold cutoffSize
    field_simp
    linarith
  rw [countError,show shortfall k = (fun a => 1 - countWeight k a) from rfl,
    hit_sub,hit_const,hm,tailError]
  linarith

theorem residual_countError {m s : Parts} (h : NonnegativeParts m) (hs : NonnegativeParts s)
    (hm : (m+s).sum = 1) (k : ℕ) : 2 * countError k s ≤ tailError k (orderedParts (m+s)) := by
  have he : countError k (m+s) = countError k m + countError k s := hit_union _ _ _
  have hu := countError_tail (h.add hs) hm k
  rw [he] at hu
  linarith [countError_nonneg k h]


end
end FerayNonpower
