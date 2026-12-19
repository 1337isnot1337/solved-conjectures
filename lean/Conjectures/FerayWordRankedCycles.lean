import Conjectures.FerayWordHistogram

/-! Match the mission's sorted cycle list to the threshold statistic, and
finish the conditional Poisson–Dirichlet limit for the word. -/

namespace FerayConjugatePowerWord.Mixture

open Filter MeasureTheory FerayConjugatePowerWord.Cycles
open scoped Classical Topology
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)

private theorem sorted_threshold (P : ℕ → Prop) [DecidablePred P]
    (hzero : ¬P 0) (hmono : ∀ {x y}, x ≤ y → P x → P y)
    (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) (k : ℕ) :
    k+1 ≤ (l.filter fun x => decide (P x)).length ↔ P (l[k]?.getD 0) := by
  induction l generalizing k with
  | nil => simp [hzero]
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.pairwise_cons.mp hl
    rw [List.filter_cons]
    by_cases h : P x
    · rw [ite_eq_left (decide_eq_true h), List.length_cons]
      cases k with
      | zero => simp [h]
      | succ k => rw [List.getElem?_cons_succ, Nat.succ_le_succ_iff, ih hl]
    · have hn (y : ℕ) (hy : y ∈ l) : ¬P y := fun e => h (hmono (hx y hy) e)
      have hf : l.filter (fun y => decide (P y)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by simp [hn y hy]
      rw [ite_eq_right (by simp [h]), hf]
      cases k with
      | zero => simp [h]
      | succ k =>
        rw [List.getElem?_cons_succ]
        cases he : l[k]? with
        | none => simp [hzero]
        | some y => simp [hn y (List.mem_of_getElem? he)]

private theorem mergeSort_threshold {ι : Type} [DecidableEq ι] (s : Finset ι) (g : ι → ℕ)
    (P : ℕ → Prop) [DecidablePred P] (hzero : ¬P 0) (hmono : ∀ {x y}, x ≤ y → P x → P y)
    (k : ℕ) :
    k+1 ≤ (s.filter fun i => P (g i)).card ↔
      P (((s.toList.map g).mergeSort (· ≥ ·))[k]?.getD 0) := by
  let xs := s.toList.map g
  let cmp (a b : ℕ) : Bool := decide (a ≥ b)
  have hp : (xs.mergeSort cmp).Pairwise (· ≥ ·) := by
    have ht : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
      simp only [cmp, decide_eq_true_eq]
      omega
    have hall : ∀ a b, (cmp a b || cmp b a) = true := by
      simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
      omega
    simpa only [cmp, decide_eq_true_eq] using List.pairwise_mergeSort ht hall xs
  rw [← sorted_threshold P hzero hmono _ hp k,
    ((List.mergeSort_perm xs cmp).filter (fun x => decide (P x))).length_eq]
  have hc := List.Nodup.card_eq_countP (P := fun i => P (g i)) s.nodup_toList
  rw [Finset.toList_toFinset, List.countP_eq_length_filter] at hc
  rw [hc, show xs = s.toList.map g from rfl, List.filter_map, List.length_map]
  rfl

/-- Sorting the representative cycle lengths, with the specified zero
padding, gives exactly the ranks recovered from the letter counts. -/
theorem histogramRanks_perm (n : ℕ) (π : S (n+1)) :
    histogramRanks n (cycleProfile π) = rankedCycles n π := by
  have hg (i : Fin (n+1)) (_ : i ∈ firstLetters π) : cycleLength π i ≤ n+1 := by
    unfold cycleLength
    simpa only [Fintype.card_fin] using
      Finset.card_le_univ (Finset.univ.filter (π.SameCycle i))
  funext k
  have he (a : ℝ) (ha : 0 < a) :
      k+1 ≤ thresholdCount n (cycleProfile π) a ↔ a ≤ rankedCycles n π k := by
    rw [cycleProfile_firstLetters, thresholdCount_eq _ _ hg ha]
    exact mergeSort_threshold (firstLetters π) (cycleLength π)
      (fun i => a ≤ (i : ℝ) / (n+1)) (by simpa using ha)
      (fun {x y} h hh => hh.trans (div_le_div_of_nonneg_right
        (by exact_mod_cast h) (by positivity))) k
  have hn : 0 ≤ rankedCycles n π k := by unfold rankedCycles; positivity
  apply IsGreatest.csSup_eq
  constructor
  · rcases hn.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h, (he _ h).mpr le_rfl⟩
  · rintro a (rfl | ⟨ha, hc⟩)
    · exact hn
    · exact (he a ha).mp hc

/-- The finite identity has no assumption on a limiting cycle law. -/
theorem uniformRankedTest_eq_grid (f : BoundedContinuousFunction (ℕ → ℝ) ℝ) (n : ℕ) :
    uniformRankedTest f n = gridRankedTest f n := by
  have h := cutProfile_law (n+1) (fun p => f (histogramRanks n p))
  simp only [histogramRanks_grid, profileMean, histogramRanks_perm] at h
  unfold gridRankedTest uniformRankedTest
  rw [h, Finset.sum_div]
  simp [Fintype.card_perm, div_eq_mul_inv, mul_comm]

/-- The second cycle limit for the word, conditional only on its convergence
in total variation. The target uses the posted infinite product integral. -/
theorem ranked_cycles_of_wordTV (h : Tendsto wordTV atTop (𝓝 0))
    (f : BoundedContinuousFunction (ℕ → ℝ) ℝ) :
    Tendsto (fun n : ℕ => ∑ π : S (n+1), wordMass (n+1) π * f (rankedCycles n π))
      atTop (𝓝 (∫ u, f (rankedSticks u) ∂(Measure.infinitePi (fun _ : ℕ => unitUniform)))) :=
  ranked_cycles_of_finite_coupling h f (uniformRankedTest_eq_grid f)

/-- The two remaining symmetric-group estimates suffice for both numbered
cycle conjectures. This endpoint covers the ranked list. -/
theorem ranked_cycles_of_character_growth_and_zeta (A B : ℝ)
    (hchar : ∀ᶠ n : ℕ in atTop, ∀ (i : NonlinearChar n) (g : S n),
      ‖(nonlinearRep n i).character g‖ ≤ (Module.finrank ℂ (nonlinearRep n i) : ℝ) ^
        ((Real.log (cycleCount g) + A) / Real.log n))
    (hzeta : ∀ᶠ n : ℕ in atTop,
      (∑ i : NonlinearChar n, (Module.finrank ℂ (nonlinearRep n i) : ℝ)⁻¹) ≤ B / n)
    (f : BoundedContinuousFunction (ℕ → ℝ) ℝ) :
    Tendsto (fun n : ℕ => ∑ π : S (n+1), wordMass (n+1) π * f (rankedCycles n π))
      atTop (𝓝 (∫ u, f (rankedSticks u) ∂(Measure.infinitePi (fun _ : ℕ => unitUniform)))) :=
  ranked_cycles_of_wordTV (tendsto_wordTV_of_class_mixing
    (typicalClassMixing_of_character_growth_and_zeta A B hchar hzeta)) f

end
end FerayConjugatePowerWord.Mixture
