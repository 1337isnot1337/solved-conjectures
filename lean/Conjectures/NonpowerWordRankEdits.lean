import Conjectures.NonpowerWordFiniteKernel

/-! Deleting and inserting parts in a ranked sequence. Positive threshold
counts certify the exact sorted result, including ties and zero padding. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {x : ℕ → ℝ} {p : ℝ → ℝ} {N : ℕ}

def rankDelete (i : ℕ) (x : ℕ → ℝ) (k : ℕ) := x (if k < i then k else k+1)

def rankInsert (a : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => max (x 0) a
  | k+1 => max (x (k+1)) (min a (x k))

def RankView (x : ℕ → ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ m : ℕ, p t = m ∧ ∀ k, t ≤ x k ↔ k < m

theorem ranked_view (W : Perm (Fin (N+1))) :
    RankView (rankedCycles N W) (profile reaches W) := by
  intro t ht
  let x := rankedCycles N W
  let m := (firstLetters W).card
  let s := (range m).filter (fun i => t ≤ x i)
  refine ⟨s.card,?_,?_⟩
  · unfold profile additiveTest localTest
    rw [mean_by_ranks W (fun a => reaches t a / a)]
    have he (i : ℕ) : x i * (reaches t (x i) / x i) = reaches t (x i) := by
      by_cases hi : x i = 0
      · simp [hi,reaches,ht.not_ge]
      exact mul_div_cancel₀ _ hi
    change (∑ i ∈ range m, x i * (reaches t (x i) / x i)) = _
    simp only [he]
    unfold reaches
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  · intro k
    have hs : Antitone x := (ranked_subPartition W).2.1
    constructor
    · intro h
      have hk : k < m := by
        by_contra! hn
        rw [ranked_zero W hn] at h
        exact ht.not_ge h
      have hsub : range (k+1) ⊆ s := by
        intro i hi
        have he := Nat.le_of_lt_succ (mem_range.mp hi)
        exact mem_filter.mpr ⟨mem_range.mpr (he.trans_lt hk),h.trans (hs he)⟩
      change k+1 ≤ s.card
      rw [← card_range (k+1)]
      exact card_le_card hsub
    · intro h
      by_contra! hn
      have hsub : s ⊆ range k := by
        intro i hi
        exact mem_range.mpr (lt_of_not_ge fun hki =>
          hn.not_ge (((mem_filter.mp hi).2).trans (hs hki)))
      exact h.not_ge ((card_le_card hsub).trans_eq (card_range k))

theorem RankView.delete (h : RankView x p) (i : ℕ) :
    RankView (rankDelete i x) (fun t => p t - reaches t (x i)) := by
  intro t ht
  obtain ⟨m,hm,hk⟩ := h t ht
  by_cases hi : t ≤ x i
  · have hl := (hk i).mp hi
    refine ⟨m-1,by simp [hm,reaches,hi,Nat.cast_sub (show 1 ≤ m by omega)],?_⟩
    intro k
    rw [rankDelete,hk]
    split <;> omega
  · have hl := mt (hk i).mpr hi
    refine ⟨m,by simp [hm,reaches,hi],?_⟩
    intro k
    rw [rankDelete,hk]
    split <;> omega

theorem RankView.insert (h : RankView x p) (a : ℝ) :
    RankView (rankInsert a x) (fun t => p t + reaches t a) := by
  intro t ht
  obtain ⟨m,hm,hk⟩ := h t ht
  by_cases ha : t ≤ a
  · refine ⟨m+1,by simp [hm,reaches,ha],?_⟩
    rintro (_|k)
    · simp [rankInsert,le_max_iff,ha]
    · rw [rankInsert,le_max_iff,le_min_iff,hk,hk,and_iff_right ha]
      omega
  · refine ⟨m,by simp [hm,reaches,ha],?_⟩
    rintro (_|k)
    · simp [rankInsert,le_max_iff,hk,ha]
    · simp [rankInsert,le_max_iff,hk,ha]

theorem RankView.read (h : RankView x p) (hn : ∀ i, 0 ≤ x i) :
    readRanks p = x := by
  funext k
  unfold readRanks
  have he (a : ℝ) (ha : 0 < a) : ((k+1 : ℕ) : ℝ) ≤ p a ↔ a ≤ x k := by
    obtain ⟨m,hm,hk⟩ := h a ha
    rw [hm,Nat.cast_le,hk]
    rfl
  apply IsGreatest.csSup_eq
  refine ⟨?_,?_⟩
  · rcases (hn k).eq_or_lt with h0 | hp
    · exact Or.inl h0.symm
    exact Or.inr ⟨hp,(he _ hp).mpr le_rfl⟩
  · rintro a (rfl | ⟨ha,hl⟩)
    · exact hn _
    exact (he _ ha).mp hl

end
end FerayNonpower
