import FortBridge
import FortConflict
import FortCut
import FortEntropy
import FortHighRate
import FortOmissions
import FortPartition

/-!
# Large blocked sets in graphs of minimum degree five

We weight the independent sets of the conflict graph by a lower bound on
the fraction of choices left on the opposite side. Summing over the levels
up to `⌈n / 14⌉` compares the resulting count with the path coefficient.
-/

namespace Boyer

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The empty independent set contributes a positive constant term. -/
private theorem partition_pos (M : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    0 < ∑ j ∈ range (M + 1), ((G.indepSetFinset j).card : ℝ) * w ^ j := by
  refine sum_pos' (fun j _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hw _)) ?_
  refine ⟨0, mem_range.mpr (Nat.succ_pos M), ?_⟩
  rw [pow_zero, mul_one]
  exact Nat.cast_pos.mpr (card_pos.mpr
    ⟨∅, mem_indepSetFinset_iff.mpr ⟨by simp [isIndepSet_iff], rfl⟩⟩)

/-- For minimum degree five and `2n/5 ≤ k ≤ n/2`, there are at least
`choose (n-k) k` blocked sets of size `k`. -/
theorem five_high_strong {n k : ℕ} (hn : Fintype.card V = n) (hd : ∀ v, 5 ≤ G.degree v)
    (hp : 2 * n ≤ 5 * k) (hle : 2 * k ≤ n) (hnpos : 0 < n) :
    (n - k).choose k ≤ (blockedSets G k).card := by
  have hk : 0 < k := by omega
  obtain ⟨A, hab, hA, hB⟩ := exists_cut G hd
  have hn' := (card_add_card_compl A).trans hn
  by_cases ha : A.card ≤ k
  · rw [show n - k = k + (n - 2 * k) by omega]
    apply count_small_fort G (by omega) ha
    constructor
    · obtain ⟨v, hv⟩ := card_pos.mp (show 0 < Aᶜ.card by omega)
      have h := (hB v hv).trans (card_le_card inter_subset_right)
      exact card_pos.mp (by omega)
    · intro v hv
      have h := hB v (mem_compl.mpr hv)
      omega
  have hlt : 2 * k < n := by omega
  have ha' : 0 < A.card := by omega
  have hb : n ≤ 2 * Aᶜ.card := by omega
  -- The degree bound on the auxiliary graph gives the parameter D.
  let D := ((A.card : ℝ) + 6 * Aᶜ.card) / A.card
  let w := 23 * (n : ℝ) / (5 * (14 * (Aᶜ.card : ℝ) - n))
  let M := ⌈(n : ℝ) / 14⌉₊
  have hMk : M ≤ k := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 14)]
    exact_mod_cast (show n ≤ k * 14 by omega)
  obtain ⟨hD, hw, hcut, hrate⟩ :=
    high_rate ha' hab hn' (D := D) (w := w) rfl rfl
  obtain ⟨H, inst, he, hf⟩ :=
    exists_conflict G A (fun v hv => le_trans (by decide) (hA v hv)) hB
  have hedge : (A.card : ℝ) + 2 * H.edgeFinset.card ≤ (A.card : ℝ) * D := by
    dsimp only [D]
    rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr ha').ne']
    exact_mod_cast (show A.card + 2 * H.edgeFinset.card ≤ A.card + 6 * Aᶜ.card by omega)
  have hM : (A.card : ℝ) ≤ M * D :=
    (div_le_iff₀ hD).mp (hcut.trans (Nat.le_ceil _))
  have hz := log_partition H D M w hD (by rwa [Fintype.card_coe])
    (by rwa [Fintype.card_coe]) (by rwa [Fintype.card_coe]) hw
  rw [Fintype.card_coe] at hz
  -- Compare the path coefficient with the weighted sum, then count each level.
  have hlog := (path_log hk hp hb (by omega)).trans (hrate.trans hz)
  have hsum := sum_variations G A A (Subset.refl _) H hf k (range (M + 1))
    (fun m hm => by
      have hmk := (Nat.le_of_lt_succ (mem_range.mp hm)).trans hMk
      exact ⟨hmk, hmk.trans_lt (lt_of_not_ge ha)⟩)
  apply (Nat.cast_le (α := ℝ)).mp
  calc
    _ ≤ (Aᶜ.card.choose k : ℝ) *
        ∑ j ∈ range (M + 1), ((H.indepSetFinset j).card : ℝ) * w ^ j := by
      have h₁ : 0 < ((n - k).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have h₂ : 0 < (Aᶜ.card.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have h₃ := partition_pos H M hw
      rw [← Real.log_le_log_iff h₁ (mul_pos h₂ h₃), Real.log_mul h₂.ne' h₃.ne']
      exact sub_le_iff_le_add'.mp hlog
    _ ≤ (↑(∑ j ∈ range (M + 1),
        (H.indepSetFinset j).card * (Aᶜ.card - j).choose (k - j)) : ℝ) := by
      rw [mul_sum, Nat.cast_sum]
      apply sum_le_sum
      intro j hj
      rw [Nat.cast_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (omissions hk hp hlt hb (Nat.le_of_lt_succ (mem_range.mp hj)) rfl)
        (Nat.cast_nonneg _)
    _ ≤ _ := Nat.cast_le.mpr hsum

end Boyer
