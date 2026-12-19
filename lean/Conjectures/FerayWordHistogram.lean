import Conjectures.FerayWordSampleLaw

/-! Reading cycle sizes from the two histograms. Only positive thresholds
are needed, so zero padding and zero-size draws never count as cycles. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

/-- Use the smallest letter in each cycle, as in the posted ranked list. -/
def firstLetters (π : S n) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∀ j, π.SameCycle i j → i ≤ j

private theorem unique_first (π : S n) (j : Fin n) :
    ∃ i ∈ firstLetters π, π.SameCycle i j ∧
      ∀ a ∈ firstLetters π, π.SameCycle a j → a = i := by
  let c := Finset.univ.filter (π.SameCycle j)
  have hc : c.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩⟩
  let i := c.min' hc
  have hi : π.SameCycle j i := (Finset.mem_filter.mp (c.min'_mem hc)).2
  have hle (a : Fin n) (ha : π.SameCycle i a) : i ≤ a :=
    c.min'_le a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.trans ha⟩)
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, hi.symm, ?_⟩
  intro a h ha
  exact le_antisymm ((Finset.mem_filter.mp h).2 i (ha.trans hi))
    (hle a (hi.symm.trans ha.symm))

private theorem cycle_bin (π : S n) (i : Fin n) (t : ℕ) :
    oneCycle (cycleLength π i) t =
      ∑ j, if π.SameCycle i j then (if cycleLength π j = t then 1 else 0) else 0 := by
  have h := congrFun (cycleProfile_split π i) t
  rw [Pi.add_apply, cycleProfile, otherCycles] at h
  refine Nat.add_right_cancel (m := otherCycles π i t) ?_
  rw [otherCycles, ← h, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : π.SameCycle i j <;> simp [he]

theorem cycleProfile_firstLetters (π : S n) :
    cycleProfile π = ∑ i ∈ firstLetters π, oneCycle (cycleLength π i) := by
  funext t
  simp only [Finset.sum_apply, cycle_bin]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨i, hi, he, hu⟩ := unique_first π j
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [he]
  · intro a ha han
    simp [show ¬π.SameCycle a j from fun h => han (hu a ha h)]

/-- Number of parts at least a given fraction of the total. Each positive
bin is divided by its own size to undo the count of letters. -/
def thresholdCount (n : ℕ) (v : ℕ → ℕ) (a : ℝ) : ℕ :=
  ∑ t ∈ Finset.range (n+2), if a ≤ (t : ℝ) / (n+1) then v t / t else 0

theorem thresholdCount_eq {ι : Type*} (s : Finset ι) (g : ι → ℕ) (hg : ∀ i ∈ s, g i ≤ n+1)
    {a : ℝ} (ha : 0 < a) :
    thresholdCount n (∑ i ∈ s, oneCycle (g i)) a =
      (s.filter fun i => a ≤ (g i : ℝ) / (n+1)).card := by
  have h (t : ℕ) :
      (if a ≤ (t : ℝ) / (n+1) then (∑ i ∈ s, oneCycle (g i)) t / t else 0) =
        ∑ i ∈ s, if g i = t then (if a ≤ (g i : ℝ) / (n+1) then 1 else 0) else 0 := by
    by_cases ht : t = 0
    · subst t
      rw [ite_eq_right (by simpa using ha : ¬ a ≤ ((0 : ℕ) : ℝ) / (n+1))]
      symm
      apply Finset.sum_eq_zero
      intro i _
      by_cases he : g i = 0 <;> simp [he, ha.not_ge]
    · have he : (∑ i ∈ s, oneCycle (g i)) t = (s.filter fun i => g i = t).card * t := by
        rw [Finset.sum_apply, Finset.card_filter, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        by_cases eq : g i = t <;> simp [oneCycle, eq]
      rw [he, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero ht)]
      by_cases hat : a ≤ (t : ℝ) / (n+1)
      · rw [ite_eq_left hat, Finset.card_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases eq : g i = t <;> simp [eq, hat]
      · rw [ite_eq_right hat]
        symm
        apply Finset.sum_eq_zero
        intro i _
        by_cases eq : g i = t <;> simp [eq, hat]
  unfold thresholdCount
  simp_rw [h]
  rw [Finset.sum_comm, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  exact Finset.sum_ite_eq_of_mem _ _ (fun _ => if a ≤ (g i : ℝ) / (n+1) then 1 else 0)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (hg i hi)))

/-- Common ranked statistic for the two finite models. -/
def histogramRanks (n : ℕ) (v : ℕ → ℕ) (k : ℕ) : ℝ :=
  sSup {a : ℝ | a = 0 ∨ (0 < a ∧ k+1 ≤ thresholdCount n v a)}

theorem histogramRanks_grid (n : ℕ) (u : ℕ → ℝ) :
    histogramRanks n (cutProfile (n+1) u) = rankAt (gridWeights n u) := by
  have hb (i : ℕ) (_ : i ∈ Finset.range (n+1)) : cyclePart (n+1) u i ≤ n+1 :=
    (min_le_left _ _).trans ((remainingLetters_le _ _ _).trans (Nat.sub_le _ _))
  funext k
  unfold histogramRanks rankAt
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | ⟨ha, hc⟩)
    · exact ⟨le_rfl, Finset.range (k+1), Finset.card_range _,
        fun i _ => by unfold gridWeights; positivity⟩
    · rw [cutProfile, thresholdCount_eq _ _ hb ha] at hc
      obtain ⟨I, hi, hI⟩ := Finset.exists_subset_card_eq hc
      exact ⟨ha.le, I, hI, fun i h => (Finset.mem_filter.mp (hi h)).2⟩
  · rintro ⟨ha, I, hI, hi⟩
    rcases ha.eq_or_lt with he | hp
    · exact Or.inl he.symm
    right
    refine ⟨hp, ?_⟩
    rw [cutProfile, thresholdCount_eq _ _ hb hp, ← hI]
    apply Finset.card_le_card
    intro i h
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hi i h⟩
    by_contra! hle
    have h0 := hi i h
    rw [gridWeights, cyclePart_zero hle, Nat.cast_zero, zero_div] at h0
    exact hp.not_ge h0

end
end FerayConjugatePowerWord.Mixture
